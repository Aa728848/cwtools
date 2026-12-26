namespace CWTools.Games

open System
open System.Collections.Generic
open System.IO
open CWTools.Common
open CWTools.Localisation
open CWTools.Process.Localisation
open CWTools.Utilities.Utils

[<Sealed>]
type LocalisationManager<'T when 'T :> ComputedData>
    (
        resources: IResourceAPI<'T>,
        localisationService: _ -> ILocalisationAPICreator,
        langs: Lang array,
        lookup: Lookup,
        processLocalisation,
        localisationExtension: string
    ) as this =
    let mutable localisationAPIMap: Map<string * Lang, struct (bool * ILocalisationAPI)> =
        Map.empty

    // Most localisation keys have a single provider. Store counts only for the
    // sparse duplicate case; the tagged set itself represents count = 1.
    let duplicateLocalisationKeyCounts = Dictionary<Lang, Dictionary<string, int>>()
    let mutable localisationKeySets: Map<Lang, Set<string>> = Map.empty
    let taggedKeySets = Dictionary<Lang, LocKeySet>()
    let pathComparer = if OperatingSystem.IsWindows() then StringComparer.OrdinalIgnoreCase else StringComparer.Ordinal
    let processedReferencesBySource = Dictionary<struct (Lang * string), string array>()
    let processedSourcesByReference = Dictionary<struct (Lang * string), HashSet<string>>()
    let deltaJournal = ResizeArray<struct (int64 * LocalisationDelta)>()
    let deltaGate = obj ()
    let mutable publishedErrors = fun () -> None, None
    let mutable beforeDeltaProjection = ignore
    let mutable beforeDeltaPublish = ignore
    let mutable afterDeltaPublish = ignore
    let mutable nextDeltaRevision = 0L
    let mutable activeDeltaCursor: LocalisationDeltaCursor option = None
    let mutable completedDeltaCursor: LocalisationDeltaCursor option = None
    let takeDeltaOwner = "CWTools.LocalisationManager.TakeDelta"

    // Aggregate observability for the staged processed-localisation candidate
    // lifecycle (prepare builds, commit publishes). Legacy full reprocesses are
    // deliberately not counted here.
    let mutable prepareProcessedLocalisationCount = 0L
    let mutable commitProcessedLocalisationCount = 0L

    let validatableLocalisation () =
        this.GetLocalisationAPIs()
        |> List.choose (fun struct (validate, api) -> if validate then Some api else None)

    /// A parsed file keeps the entries of every language it contains. When it has none for a
    /// configured language, answer from this stand-in so the unreachable entries can be freed.
    let releaseIfEmpty (api: ILocalisationAPI) =
        if api.GetKeys.Length = 0 && Seq.isEmpty api.GetEntries then
            let results = api.Results
            let lang = api.GetLang
            let values = api.Values

            { new ILocalisationAPI with
                member _.Results = results
                member _.Values = values
                member _.GetKeys = [||]
                member _.GetDesc key = key
                member _.GetLang = lang
                member _.ValueMap = Map.empty
                member _.GetEntries = Seq.empty }
        else
            api

    let parseLocFile (locFile: FileWithContentResource) =
        if
            locFile.overwrite <> Overwrite.Overwritten
            && Path
                .GetExtension(locFile.filepath.AsSpan())
                .Equals(localisationExtension, StringComparison.OrdinalIgnoreCase)
        then
            let locService = [ locFile.filepath, locFile.filetext ] |> localisationService

            Some(
                langs
                |> Array.map (fun lang ->
                    (locFile.filepath, lang), struct (locFile.validate, releaseIfEmpty (locService.Api lang)))
            )
        else
            None

    let duplicateKeyCountMap lang =
        match duplicateLocalisationKeyCounts.TryGetValue lang with
        | true, counts -> counts
        | false, _ ->
            let counts = Dictionary<string, int>(StringComparer.Ordinal)
            duplicateLocalisationKeyCounts.Add(lang, counts)
            counts

    let addKeys lang (keys: string array) =
        let tagged =
            match taggedKeySets.TryGetValue lang with
            | true, existing -> existing
            | false, _ ->
                let created = LocKeySet(StringComparer.Ordinal)
                taggedKeySets.Add(lang, created)
                created
        let mutable added = Set.empty

        for key in keys do
            if tagged.Add key then
                added <- Set.add key added
            else
                let duplicateCounts = duplicateKeyCountMap lang
                match duplicateCounts.TryGetValue key with
                | true, count -> duplicateCounts.[key] <- count + 1
                | false, _ -> duplicateCounts.Add(key, 2)

        if not (Set.isEmpty added) then
            let current = localisationKeySets |> Map.tryFind lang |> Option.defaultValue Set.empty
            localisationKeySets <- Map.add lang (Set.union current added) localisationKeySets
    let removeKeys lang (keys: string array) =
        for key in keys do
            let mutable removeLastProvider = true
            match duplicateLocalisationKeyCounts.TryGetValue lang with
            | true, duplicateCounts ->
                match duplicateCounts.TryGetValue key with
                | true, count when count > 2 ->
                    duplicateCounts.[key] <- count - 1
                    removeLastProvider <- false
                | true, _ ->
                    duplicateCounts.Remove key |> ignore
                    if duplicateCounts.Count = 0 then duplicateLocalisationKeyCounts.Remove lang |> ignore
                    removeLastProvider <- false
                | false, _ -> ()
            | false, _ -> ()

            if removeLastProvider then
                match taggedKeySets.TryGetValue lang with
                | true, tagged when tagged.Remove key ->
                    match localisationKeySets |> Map.tryFind lang with
                    | Some current ->
                        let updated = Set.remove key current
                        localisationKeySets <-
                            if updated.IsEmpty then Map.remove lang localisationKeySets
                            else Map.add lang updated localisationKeySets
                    | None -> ()
                    if tagged.Count = 0 then taggedKeySets.Remove lang |> ignore
                | _ -> ()

    let publishLocalisationKeys () =
        this.localisationKeys <-
            localisationKeySets |> Map.toArray

        this.taggedLocalisationKeys <-
            taggedKeySets
            |> Seq.map (fun pair ->
                pair.Key, pair.Value)
            |> Seq.sortBy (fun (lang, _) -> lang.ToString())
            |> Seq.toArray

    let effectiveMapForLang
        (sourceMap: Map<string * Lang, struct (bool * ILocalisationAPI)>)
        (lang: Lang)
        =
        sourceMap
        |> Map.fold
            (fun acc (_, candidateLang) struct (validate, api) ->
                if validate && candidateLang = lang then
                    Map.fold (fun m k v -> Map.add k v m) acc api.ValueMap
                else
                    acc)
            Map.empty
    let processedMapFor lang =
        lookup.proccessedLoc
        |> List.tryPick (fun (candidateLang, entries) -> if candidateLang = lang then Some entries else None)
        |> Option.defaultValue Map.empty

    let removeProcessedSourceReferences lang sourceKey =
        let source = struct (lang, sourceKey)
        match processedReferencesBySource.TryGetValue source with
        | true, references ->
            for reference in references do
                let reverseKey = struct (lang, reference)
                match processedSourcesByReference.TryGetValue reverseKey with
                | true, sources ->
                    sources.Remove sourceKey |> ignore
                    if sources.Count = 0 then processedSourcesByReference.Remove reverseKey |> ignore
                | false, _ -> ()
            processedReferencesBySource.Remove source |> ignore
        | false, _ -> ()

    let addProcessedSourceReferences lang sourceKey (entry: LocEntry) =
        let references = entry.refs |> List.distinct |> List.toArray
        if references.Length > 0 then
            processedReferencesBySource.[struct (lang, sourceKey)] <- references
            for reference in references do
                let reverseKey = struct (lang, reference)
                let sources =
                    match processedSourcesByReference.TryGetValue reverseKey with
                    | true, existing -> existing
                    | false, _ ->
                        let created = HashSet<string>(StringComparer.Ordinal)
                        processedSourcesByReference.Add(reverseKey, created)
                        created
                sources.Add sourceKey |> ignore

    let rebuildProcessedReferenceIndex () =
        processedReferencesBySource.Clear()
        processedSourcesByReference.Clear()
        for lang, entries in lookup.proccessedLoc do
            for KeyValue(sourceKey, entry) in entries do
                addProcessedSourceReferences lang sourceKey entry

    let appendDelta (delta: LocalisationDelta) =
        lock deltaGate (fun () ->
            nextDeltaRevision <- nextDeltaRevision + 1L
            deltaJournal.Add(struct (nextDeltaRevision, delta)))

    let materialiseDelta (cursor: LocalisationDeltaCursor) =
        let keys = HashSet<string>(StringComparer.Ordinal)
        let files = HashSet<string>(pathComparer)
        let mutable semanticChanged = false
        for struct (revision, delta) in deltaJournal do
            if revision >= cursor.fromRevision && revision <= cursor.throughRevision then
                keys.UnionWith delta.changedKeys
                files.UnionWith delta.affectedLocalisationFiles
                semanticChanged <- semanticChanged || delta.semanticChanged
        { cursor = cursor
          delta =
            { changedKeys = keys |> Seq.sortWith (fun left right -> StringComparer.Ordinal.Compare(left, right)) |> Seq.toArray
              affectedLocalisationFiles = files |> Seq.sortWith (fun left right -> pathComparer.Compare(left, right)) |> Seq.toArray
              semanticChanged = semanticChanged } }

    let peekDelta owner =
        lock deltaGate (fun () ->
            match activeDeltaCursor with
            | Some cursor when StringComparer.Ordinal.Equals(cursor.owner, owner) ->
                Ok(Some(materialiseDelta cursor))
            | Some _ -> Error LocalisationDeltaCursorError.Stale
            | None when deltaJournal.Count = 0 -> Ok None
            | None ->
                let struct (fromRevision, _) = deltaJournal.[0]
                let struct (throughRevision, _) = deltaJournal.[deltaJournal.Count - 1]
                let cursor =
                    { owner = owner
                      fromRevision = fromRevision
                      throughRevision = throughRevision }
                activeDeltaCursor <- Some cursor
                Ok(Some(materialiseDelta cursor)))

    let canAckDelta cursor =
        lock deltaGate (fun () -> activeDeltaCursor = Some cursor)

    let tryCommitDelta cursor (publish: unit -> unit) =
        lock deltaGate (fun () ->
            match activeDeltaCursor with
            | Some active when active = cursor ->
                beforeDeltaProjection ()
                let prefixCount =
                    deltaJournal
                    |> Seq.takeWhile (fun struct (revision, _) -> revision <= cursor.throughRevision)
                    |> Seq.length
                // Projection is complete before the callback. All seams run synchronously under
                // the manager gate; a throw leaves the exact cursor and journal prefix active.
                beforeDeltaPublish ()
                publish ()
                afterDeltaPublish ()
                if prefixCount > 0 then deltaJournal.RemoveRange(0, prefixCount)
                activeDeltaCursor <- None
                completedDeltaCursor <- Some cursor
                LocalisationDeltaAckResult.Acknowledged
            | _ when completedDeltaCursor = Some cursor -> LocalisationDeltaAckResult.AlreadyCompleted
            | _ -> LocalisationDeltaAckResult.Stale)

    let ackDeltaExact cursor = tryCommitDelta cursor ignore

    let discardDelta cursor =
        lock deltaGate (fun () ->
            if activeDeltaCursor = Some cursor then activeDeltaCursor <- None)

    let updateAllLocalisationSources () =
        let fileResources =
            resources.GetResources()
            |> List.choose (function
                | FileWithContentResource(_, e) -> Some e
                | _ -> None)
            |> Array.ofList

        let parsed = Array.zeroCreate<((string * Lang) * struct (bool * ILocalisationAPI)) array option> fileResources.Length

        if fileResources.Length <= 4 then
            for i = 0 to fileResources.Length - 1 do
                parsed.[i] <- parseLocFile fileResources.[i]
        else
            System.Threading.Tasks.Parallel.For(
                0,
                fileResources.Length,
                fun i -> parsed.[i] <- parseLocFile fileResources.[i]
            )
            |> ignore

        localisationAPIMap <-
            seq {
                for i = 0 to parsed.Length - 1 do
                    match parsed.[i] with
                    | Some items ->
                        for j = 0 to items.Length - 1 do
                            yield items.[j]
                    | None -> ()
            }
            |> Map.ofSeq

        duplicateLocalisationKeyCounts.Clear()
        localisationKeySets <- Map.empty
        taggedKeySets.Clear()
        for struct (_, api) in localisationAPIMap.Values do
            let lang = api.GetLang
            let keys = api.GetKeys
            if keys.Length > 0 then
                let tagged =
                    match taggedKeySets.TryGetValue lang with
                    | true, existing -> existing
                    | false, _ ->
                        let created = LocKeySet(StringComparer.Ordinal)
                        taggedKeySets.Add(lang, created)
                        created
                let mutable duplicateCounts: Dictionary<string, int> | null = null
                for k = 0 to keys.Length - 1 do
                    let key = keys.[k]
                    if not (tagged.Add key) then
                        if isNull duplicateCounts then
                            duplicateCounts <- duplicateKeyCountMap lang
                        match duplicateCounts.TryGetValue key with
                        | true, count -> duplicateCounts.[key] <- count + 1
                        | false, _ -> duplicateCounts.Add(key, 2)

        let mutable keySets = Map.empty
        for kv in taggedKeySets do
            if kv.Value.Count > 0 then
                keySets <- Map.add kv.Key (Set.ofSeq kv.Value) keySets
        localisationKeySets <- keySets
        publishLocalisationKeys ()

    let updateLocalisationSourceForPath
        (sourcePath: string)
        (loc: ((string * Lang) * struct (bool * ILocalisationAPI)) array)
        =

        let oldApis =
            localisationAPIMap
            |> Map.toArray
            |> Array.choose (fun ((filepath, lang), struct (_, api)) ->
                if pathComparer.Equals(filepath, sourcePath) then Some(lang, api) else None)

        let changedByLanguage = Dictionary<Lang, HashSet<string>>()
        let addChanged lang (keys: seq<string>) =
            let changed =
                match changedByLanguage.TryGetValue lang with
                | true, existing -> existing
                | false, _ ->
                    let created = HashSet<string>(StringComparer.Ordinal)
                    changedByLanguage.Add(lang, created)
                    created
            changed.UnionWith keys

        for lang, api in oldApis do addChanged lang api.GetKeys
        for (_, lang), struct (_, api) in loc do addChanged lang api.GetKeys

        let oldEffective = Dictionary<struct (Lang * string), Entry option>()
        for KeyValue(lang, changed) in changedByLanguage do
            let effective = effectiveMapForLang localisationAPIMap lang
            for key in changed do
                oldEffective.[struct (lang, key)] <- Map.tryFind key effective
        // First remove all existing entries for this file (across all languages)
        // to prevent stale entries from accumulating when a file is re-parsed
        let cleanedMap =
            localisationAPIMap
            |> Map.filter (fun (fp, _) _ -> not (pathComparer.Equals(fp, sourcePath)))

        let newMap =
            loc
            |> Array.fold (fun map (key, value) -> Map.add key value map) cleanedMap

        for lang, api in oldApis do removeKeys lang api.GetKeys
        for (_, lang), struct (_, api) in loc do addKeys lang api.GetKeys
        localisationAPIMap <- newMap
        publishLocalisationKeys ()

        let processLoc = processLocalisation lookup
        let affectedSourceKeys = Dictionary<Lang, HashSet<string>>()
        let affectedFiles = HashSet<string>(pathComparer)
        affectedFiles.Add sourcePath |> ignore
        let changedKeys = HashSet<string>(StringComparer.Ordinal)
        let mutable semanticChanged = false

        let addAffectedSource lang key =
            let keys =
                match affectedSourceKeys.TryGetValue lang with
                | true, existing -> existing
                | false, _ ->
                    let created = HashSet<string>(StringComparer.Ordinal)
                    affectedSourceKeys.Add(lang, created)
                    created
            keys.Add key |> ignore

        for KeyValue(lang, changed) in changedByLanguage do
            let newEffectiveMap = effectiveMapForLang localisationAPIMap lang
            let oldProcessed = processedMapFor lang
            let mutable newProcessed = oldProcessed
            let additions = ResizeArray<string * Entry>()
            for key in changed do
                changedKeys.Add key |> ignore
                let oldEntry = oldEffective.[struct (lang, key)]
                let newEntry = Map.tryFind key newEffectiveMap
                if oldEntry <> newEntry then
                    semanticChanged <- true
                    addAffectedSource lang key
                    match processedSourcesByReference.TryGetValue(struct (lang, key)) with
                    | true, sources -> for source in sources do addAffectedSource lang source
                    | false, _ -> ()
                    match newEntry with
                    | Some entry -> additions.Add(key, entry)
                    | None -> newProcessed <- Map.remove key newProcessed

            if additions.Count > 0 then
                let processedAdditions =
                    additions
                    |> Seq.map (fun (key, entry) -> key, entry)
                    |> Map.ofSeq
                    |> fun entries -> processLoc (lang, entries)
                    |> snd
                newProcessed <- Map.fold (fun state key entry -> Map.add key entry state) newProcessed processedAdditions

            if not (Object.ReferenceEquals(oldProcessed, newProcessed)) then
                lookup.proccessedLoc <-
                    let mutable replaced = false
                    let updated =
                        lookup.proccessedLoc
                        |> List.map (fun (candidateLang, entries) ->
                            if candidateLang = lang then
                                replaced <- true
                                candidateLang, newProcessed
                            else
                                candidateLang, entries)
                    if replaced then updated else (lang, newProcessed) :: updated

            match affectedSourceKeys.TryGetValue lang with
            | true, sources ->
                for sourceKey in sources |> Seq.toArray do
                    removeProcessedSourceReferences lang sourceKey
                    match Map.tryFind sourceKey newProcessed with
                    | Some entry ->
                        addProcessedSourceReferences lang sourceKey entry
                        affectedFiles.Add entry.position.FileName |> ignore
                    | None ->
                        match Map.tryFind sourceKey oldProcessed with
                        | Some entry -> affectedFiles.Add entry.position.FileName |> ignore
                        | None -> ()
            | false, _ -> ()

        let delta =
            { changedKeys = changedKeys |> Seq.toArray
              affectedLocalisationFiles = affectedFiles |> Seq.toArray
              semanticChanged = semanticChanged }
        appendDelta delta

    let updateLocalisationSource (locFile: FileWithContentResource) =
        let loc = parseLocFile locFile |> Option.defaultValue [||]
        updateLocalisationSourceForPath locFile.filepath loc

    let removeLocalisationSource filepath =
        updateLocalisationSourceForPath filepath [||]

    /// Re-resolve every processed entry with the current lookup indexes
    /// (event targets, scripted loc, variables) without touching the pending
    /// delta journal. Used after a rules refresh, where the parsed sources are
    /// unchanged but the command-resolution context is not.
    let reprocessLocalisationCommands () =
        let validatableEntries =
            validatableLocalisation ()
            |> List.groupBy _.GetLang
            |> List.map (fun (k, g) ->
                k,
                g
                |> Seq.collect (fun ls -> ls.GetEntries |> Seq.map (fun x -> (x.key, x)))
                |> Map.ofSeq)

        let processLoc = processLocalisation lookup
        lookup.proccessedLoc <- validatableEntries |> List.map processLoc
        rebuildProcessedReferenceIndex ()

    let updateProcessedLocalisation () =
        reprocessLocalisationCommands ()
        lock deltaGate (fun () ->
            deltaJournal.Clear()
            activeDeltaCursor <- None
            completedDeltaCursor <- None)

    member _.localisationErrors = publishedErrors () |> fst
    member _.globalLocalisationErrors = publishedErrors () |> snd
    member internal _.SetPublishedErrorsProvider(provider: unit -> CWError list option * CWError list option) =
        publishedErrors <- provider
    member internal _.BeforeDeltaProjection
        with set hook = beforeDeltaProjection <- hook
    member internal _.BeforeDeltaPublish
        with set hook = beforeDeltaPublish <- hook
    member internal _.AfterDeltaPublish
        with set hook = afterDeltaPublish <- hook
    member val localisationKeys: (Lang * Set<string>) array = [||] with get, set
    member val taggedLocalisationKeys: (Lang * LocKeySet) array = [||] with get, set

    member this.UpdateAllLocalisation() =
        lock deltaGate (fun () ->
            updateAllLocalisationSources ()
            updateProcessedLocalisation ())

    member _.UpdateProcessedLocalisation() =
        lock deltaGate updateProcessedLocalisation
    member _.ReprocessLocalisationCommands() =
        lock deltaGate reprocessLocalisationCommands

    /// Reference identity of the parsed localisation sources. Staged rules refreshes
    /// capture this at prepare and re-check it at commit so a processed-localisation
    /// candidate resolved against unchanged sources is never published after a source
    /// edit.
    member internal _.LocalisationSourceIdentity = box localisationAPIMap

    /// Resolve processed-localisation candidates against a detached lookup without
    /// touching live lookup state or the delta journal. Used by staged rules refresh;
    /// the caller stages the result and publishes it via CommitProcessedLocalisationCommands.
    member _.PrepareProcessedLocalisationCommands(detachedLookup: Lookup) =
        lock deltaGate (fun () ->
            System.Threading.Interlocked.Increment(&prepareProcessedLocalisationCount) |> ignore

            let validatableEntries =
                validatableLocalisation ()
                |> List.groupBy _.GetLang
                |> List.map (fun (k, g) ->
                    k,
                    g
                    |> Seq.collect (fun ls -> ls.GetEntries |> Seq.map (fun x -> (x.key, x)))
                    |> Map.ofSeq)

            let processLoc = processLocalisation detachedLookup
            validatableEntries |> List.map processLoc)

    /// Publish a prepared processed-localisation candidate and commit the reverse
    /// reference index. The delta journal is deliberately left untouched: the parsed
    /// sources did not change, so its pending entries stay exactly as they were.
    member _.CommitProcessedLocalisationCommands(candidate: (Lang * Collections.Map<string, LocEntry>) list) =
        lock deltaGate (fun () ->
            System.Threading.Interlocked.Increment(&commitProcessedLocalisationCount) |> ignore
            lookup.proccessedLoc <- candidate
            rebuildProcessedReferenceIndex ())

    member internal _.ProcessedLocalisationCommandStats() =
        (System.Threading.Volatile.Read(&prepareProcessedLocalisationCount),
         System.Threading.Volatile.Read(&commitProcessedLocalisationCount))
    member _.UpdateLocalisationFile(locFile: FileWithContentResource) =
        lock deltaGate (fun () -> updateLocalisationSource locFile)
    member _.RemoveLocalisationFile(filepath: string) =
        lock deltaGate (fun () -> removeLocalisationSource filepath)

    member _.PeekDelta(owner: string) = peekDelta owner
    member _.CanAckDelta(cursor: LocalisationDeltaCursor) = canAckDelta cursor
    member _.AckDeltaExact(cursor: LocalisationDeltaCursor) = ackDeltaExact cursor
    /// Runs the synchronous publication callback and exact prefix acknowledgement under
    /// the manager gate. The caller must hold the game write lock while publishing.
    member _.TryCommitDelta(cursor: LocalisationDeltaCursor, publish: unit -> unit) =
        tryCommitDelta cursor publish
    member _.AckDelta(cursor: LocalisationDeltaCursor) = ackDeltaExact cursor
    member _.DiscardDelta(cursor: LocalisationDeltaCursor) = discardDelta cursor

    member _.TakeDelta() =
        match peekDelta takeDeltaOwner with
        | Ok(Some detached) ->
            match ackDeltaExact detached.cursor with
            | LocalisationDeltaAckResult.Acknowledged
            | LocalisationDeltaAckResult.AlreadyCompleted -> Some detached.delta
            | LocalisationDeltaAckResult.Stale -> None
        | Ok None
        | Error _ -> None

    member _.ProcessedLocalisationForFiles(files: Set<string>) =
        lookup.proccessedLoc
        |> List.map (fun (lang, entries) ->
            lang,
            entries
            |> Map.filter (fun _ entry -> files.Contains entry.position.FileName))
        |> List.filter (fun (_, entries) -> not entries.IsEmpty)

    member _.GetLocalisationAPIsForFiles(files: Set<string>) =
        localisationAPIMap
        |> Map.toSeq
        |> Seq.choose (fun ((filepath, _), struct (validate, api)) ->
            if files.Contains filepath then Some(struct (validate, api)) else None)
        |> Seq.toList

    member _.GetLocalisationAPIs() : (struct (bool * ILocalisationAPI)) list = localisationAPIMap.Values |> Seq.toList

    member this.GetCleanLocalisationAPIs() : ILocalisationAPI seq =
        localisationAPIMap.Values |> Seq.map structSnd

    member _.LocalisationFileNames() : string list =
        localisationAPIMap
        |> Map.toList
        |> List.map (fun ((f, l), (_, a)) -> sprintf "%A, %s, %i" l f a.GetKeys.Length)

    member this.LocalisationKeys() = this.localisationKeys

    member this.LocalisationEntries() : (Lang * struct (string * Entry) array) seq =
        this.GetCleanLocalisationAPIs()
        |> Seq.groupBy _.GetLang
        |> Seq.map (fun (k, g) ->
            k,
            g
            |> Seq.collect (fun ls -> ls.GetEntries |> Seq.map (fun x -> struct (x.key, x)))
            |> Seq.toArray)
