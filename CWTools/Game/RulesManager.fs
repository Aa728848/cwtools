namespace CWTools.Games

open System
open System.Collections.Concurrent
open System.Collections.Generic
open System.Linq
open System.Text.RegularExpressions
open CWTools.Rules
open CWTools.Common
open CWTools.Utilities.Position
open FSharp.Collections.ParallelSeq
open CWTools.Process.Localisation
open CWTools.Process.Scopes
open CWTools.Process
open CWTools.Parser
open CWTools.Utilities.Utils
open CWTools.Utilities.Utils2
open CWTools.Rules.RulesHelpers
open System.IO
open System.Collections.Frozen
open CWTools.Parser.UtilityParser
open CWTools.Rules.RulesWrapper

type RulesSettings =
    { ruleFiles: (string * string) list
      validateRules: bool
      debugRulesOnly: bool
      debugMode: bool }

type LocalisationEmbeddedSettings =
    | Legacy of (string * Scope list) list * string list * (string * Scope list * Scope) list
    | Jomini of CWTools.Parser.DataTypeParser.JominiLocDataTypes

type EmbeddedSettings =
    { triggers: DocEffect list
      effects: DocEffect list
      embeddedFiles: (string * string) list
      modifiers: ActualModifier array
      cachedResourceData: (Resource * Entity) list
      localisationCommands: LocalisationEmbeddedSettings
      eventTargetLinks: EventTargetLink list
      cachedRuleMetadata: CachedRuleMetadata option
      featureSettings: FeatureSettings }

type RuleManagerSettings<'T, 'L when 'T :> ComputedData and 'L :> Lookup> =
    { rulesSettings: RulesSettings option
      useFormulas: bool
      stellarisScopeTriggers: bool
      parseScope: string -> Scope
      allScopes: Scope list
      anyScope: Scope
      scopeGroups: Collections.Map<string, Scope list>
      changeScope: ChangeScope
      scopeContextOverride: IClause -> ScopeContext -> ScopeContext option
      defaultContext: ScopeContext
      defaultLang: Lang
      oneToOneScopesNames: string list
      loadConfigRulesHook: RootRule array -> 'L -> EmbeddedSettings -> RootRule array
      refreshConfigBeforeFirstTypesHook: 'L -> IResourceAPI<'T> -> EmbeddedSettings -> unit
      refreshConfigAfterFirstTypesHook: 'L -> IResourceAPI<'T> -> EmbeddedSettings -> unit
      refreshConfigAfterVarDefHook: 'L -> IResourceAPI<'T> -> EmbeddedSettings -> unit
      locFunctions:
          'L
              -> ((Lang * Collections.Map<string, CWTools.Localisation.Entry>
                  -> Lang * Collections.Map<string, LocEntry>) *
              (LocEntry -> ScopeContext -> CWTools.Validation.ValidationResult)) }

/// Request-local overlay validation context: every piece of state belongs to the
/// request and is discarded after validation; nothing aliases live mutable state.
type OverlayValidationContext<'T, 'L when 'T :> ComputedData and 'L :> Lookup> =
    { ruleService: RuleValidationService
      infoService: InfoService
      resources: IResourceAPI<'T>
      lookup: 'L
      localisation: LocalisationManager<'T> }

type RulesManager<'T, 'L when 'T :> ComputedData and 'L :> Lookup>
    (
        resources: IResourceAPI<'T>,
        lookup: 'L,
        settings: RuleManagerSettings<'T, 'L>,
        localisation: LocalisationManager<'T>,
        embeddedSettings: EmbeddedSettings,
        languages: Lang array,
        debugMode: bool
    ) =

    // Mutable shadow of the constructor's lookup: a staged full refresh temporarily
    // points this at a shallow clone so refreshConfig (and its hooks) mutate the clone,
    // while every external reader keeps seeing the untouched original until commit.
    let mutable lookup: 'L = lookup

    let addEmbeddedTypeDefData =
        match embeddedSettings.cachedRuleMetadata with
        | None -> id
        | Some md ->
            fun (newMap: Map<string, array<TypeDefInfo>>) ->
                Map.fold
                    (fun s k v ->
                        match Map.tryFind k s with
                        | Some v' -> Map.add k (Array.append v v') s
                        | None -> Map.add k v s)
                    newMap
                    md.typeDefs

    let addEmbeddedEnumDefData =
        match embeddedSettings.cachedRuleMetadata with
        | None -> id
        | Some md ->
            fun (newMap: Map<string, string * (string * range option) array>) ->
                let mdAdjusted =
                    md.enumDefs
                    |> Map.map (fun _ (s, sl) -> s, (sl |> Array.map (fun x -> x, None)))

                let res =
                    Map.fold
                        (fun s k (d, v) ->
                            match Map.tryFind k s with
                            | Some(d', v') -> Map.add k (d, Array.append v v') s
                            | None -> Map.add k (d, v) s)
                        newMap
                        mdAdjusted

                res
    // res |> Map.map (fun _ (s, sl) -> s, (sl |> List.map (fun x -> x, None)))

    let addEmbeddedVarDefData =
        match embeddedSettings.cachedRuleMetadata with
        | None -> id
        | Some md ->
            fun (newMap: Map<string, array<string * range>>) ->
                Map.fold
                    (fun s k v ->
                        match Map.tryFind k s with
                        | Some v' -> Map.add k (Array.append v v') s
                        | None -> Map.add k v s)
                    newMap
                    md.varDefs

    let addEmbeddedLoc (langs: Lang array) : (Lang * Set<string>) array -> (Lang * Set<string>) array =
        CachedRuleMetadata.MergeEmbeddedLoc embeddedSettings.cachedRuleMetadata langs

    let addEmbeddedFiles =
        match embeddedSettings.cachedRuleMetadata with
        | None -> id
        | Some md ->
            fun (newSet: HashSet<string>) ->
                newSet.UnionWith(md.files)
                newSet

    let mutable simpleEnums = []
    let mutable complexEnums = []
    let mutable tempTypes = []
    let mutable tempValues = Map.empty

    let mutable tempTypeMap = [ ("", PrefixOptimisedStringSet()) ] |> Map.ofList

    let mutable tempEnumMap: FrozenDictionary<string, string * PrefixOptimisedStringSet> =
        FrozenDictionary.Empty

    // One-entry cache for the expensive temporary validation service used by
    // PrepareTypeIndex. Every semantic input is represented either by reference
    // identity or by an explicit epoch; the single-entry bound prevents old
    // FrozenDictionary/service graphs from accumulating across edits.
    let preparedTypeIndexServiceCacheLock = obj ()
    let mutable preparedTypeIndexServiceCache:
        (obj * obj * int * int * int * RuleValidationService) option = None
    let mutable preparedTypeIndexServiceCacheHits = 0L
    let mutable preparedTypeIndexServiceCacheMisses = 0L

    let clearPreparedTypeIndexServiceCache () =
        lock preparedTypeIndexServiceCacheLock (fun () -> preparedTypeIndexServiceCache <- None)

    let enumMapFrom (enumDefs: Map<string, string * (string * range option) array>) =
        (enumDefs
         |> Map.toSeq
         |> PSeq.map (fun (k, (d, s)) -> KeyValuePair(k, (d, s |> Array.map fst |> createStringSet))))
            .ToFrozenDictionary()

    let refreshDynamicParameterEnumsFrom (resourceSource: IResourceAPI<'T>) =
        settings.refreshConfigBeforeFirstTypesHook lookup resourceSource embeddedSettings
        tempEnumMap <- enumMapFrom lookup.enumDefs

    let refreshDynamicParameterEnums () = refreshDynamicParameterEnumsFrom resources

    let mutable rulesDataGenerated = false
    let mutable baseConfigRules: RootRule array = [||]


    let loadBaseConfig (rulesSettings: RulesSettings) =
        clearPreparedTypeIndexServiceCache ()
        let rules, types, enums, complexenums, values, metadata =
            rulesSettings.ruleFiles
            |> List.filter (fun (fn, _) ->
                Path.GetExtension(fn.AsSpan()).Equals(".cwt", StringComparison.OrdinalIgnoreCase))
            |> RulesParser.parseConfigs
                settings.parseScope
                settings.allScopes
                settings.anyScope
                settings.scopeGroups
                settings.useFormulas
                settings.stellarisScopeTriggers
        baseConfigRules <- rules
        lookup.extendedConfigMetadata <- metadata
        // tempEffects <- updateScriptedEffects game rules
        // effects <- tempEffects
        // tempTriggers <- updateScriptedTriggers game rules
        // _triggers <- tempTriggers
        lookup.typeDefs <- types
        // let rulesWithMod = rules @ addModifiersWithScopes(game)
        let rulesPostHook = settings.loadConfigRulesHook rules lookup embeddedSettings

        if rulesSettings.debugMode then
            RulesConsistencyValidation.checkForUndefinedTypes rulesPostHook lookup.typeDefs
        // lookup.configRules <- rulesWithMod
        lookup.configRules <- rulesPostHook
        simpleEnums <- enums
        complexEnums <- complexenums
        tempTypes <- types
        tempValues <- values |> Map.ofList //|> List.map (fun (s, sl) -> s, (sl |> List.map (fun s2 -> s2, range.Zero))) |> Map.ofList
        rulesDataGenerated <- false
    // log (sprintf "Update config rules def: %i" timer.ElapsedMilliseconds); timer.Restart()

    let currentLoc () =
        addEmbeddedLoc languages localisation.localisationKeys

    let currentFilesFrom (resourceSource: IResourceAPI<'T>) =
        addEmbeddedFiles(resourceSource.GetFileNames().ToHashSet()).ToFrozenSet()

    let currentFiles () = currentFilesFrom resources

    let typeMapFromTypeDefInfo
        (previousTypeMap: Map<string, PrefixOptimisedStringSet>)
        (typeDefInfo: Map<string, TypeDefInfo array>)
        =
        typeDefInfo
        |> Map.toSeq
        |> PSeq.map (fun (k, values) ->
            let previous = previousTypeMap |> Map.tryFind k

            match previous with
            | Some set when
                set.Count = values.Length
                && values |> Array.forall (fun value -> set.Contains value.id)
                ->
                k, set
            | _ -> k, values |> Seq.map _.id |> createStringSet)
        |> Map.ofSeq

    let typeDefInfoForValidationFrom (typeDefInfo: Map<string, TypeDefInfo array>) =
        typeDefInfo
        |> Map.map (fun _ v ->
            v
            |> Array.choose (fun tdi ->
                if tdi.validate then
                    Some(struct (tdi.id, tdi.range))
                else
                    None))

    let typeDefInfoForValidationForKey (values: TypeDefInfo array) =
        values
        |> Array.choose (fun tdi ->
            if tdi.validate then
                Some(struct (tdi.id, tdi.range))
            else
                None)

    /// Equality for the parts of TypeDefInfo consumed by rule, completion, and
    /// localisation services. Ranges are navigation-only and intentionally ignored.
    let typeDefInfoSemanticallyEqual (left: TypeDefInfo) (right: TypeDefInfo) =
        left.id = right.id
        && left.validate = right.validate
        && left.explicitLocalisation = right.explicitLocalisation
        && left.subtypes = right.subtypes

    let typeDefInfoArraysSemanticallyEqual (left: TypeDefInfo array) (right: TypeDefInfo array) =
        left.Length = right.Length
        && Array.forall2 typeDefInfoSemanticallyEqual left right

    /// Dynamic-enum ranges are navigation metadata. Names, descriptions, and
    /// order are validation/completion-visible and therefore remain significant.
    let enumDefsSemanticallyEqual
        (left: Map<string, string * (string * range option) array>)
        (right: Map<string, string * (string * range option) array>)
        =
        left.Count = right.Count
        && Map.forall (fun key (leftDescription, leftValues) ->
            match Map.tryFind key right with
            | Some(rightDescription, rightValues) ->
                leftDescription = rightDescription
                && Array.length leftValues = Array.length rightValues
                && Array.forall2 (fun (leftValue, _) (rightValue, _) -> leftValue = rightValue) leftValues rightValues
            | None -> false) left

    // The structures below only change on a full refreshConfig (or an explicit rules reload),
    // so rebuilding them on every incremental scripted-type commit is wasted work inside the
    // save path. All caches key on reference identity of their immutable sources: any real
    // change produces a new instance and therefore a cache miss. A single lock guards every
    // entry so live, staged-clone, and overlay materialisation share them safely, and each
    // helper computes only from the source reference it is handed: a staged clone can only
    // ever hit against its own sources, never the live lookup's current fields.
    let serviceInputCacheLock = obj ()
    let mutable serviceInputCacheHits = 0L
    let mutable serviceInputCacheMisses = 0L

    let mutable cachedRulesWrapperSource: obj = null
    let mutable cachedRulesWrapper: RulesWrapper option = None

    let rulesWrapperFor (rules: RootRule array) =
        lock serviceInputCacheLock (fun () ->
            match cachedRulesWrapper with
            | Some wrapper when Object.ReferenceEquals(cachedRulesWrapperSource, rules) ->
                serviceInputCacheHits <- serviceInputCacheHits + 1L
                wrapper
            | _ ->
                serviceInputCacheMisses <- serviceInputCacheMisses + 1L
                let wrapper = RulesWrapper(rules)
                cachedRulesWrapperSource <- box rules
                cachedRulesWrapper <- Some wrapper
                wrapper)

    let mutable cachedFrozenTypeMapSource: obj = null

    let mutable cachedFrozenTypeMap: FrozenDictionary<string, PrefixOptimisedStringSet> =
        FrozenDictionary.Empty

    let frozenTypeMapFor (typeMapSource: Map<string, PrefixOptimisedStringSet>) =
        lock serviceInputCacheLock (fun () ->
            if Object.ReferenceEquals(cachedFrozenTypeMapSource, typeMapSource) then
                serviceInputCacheHits <- serviceInputCacheHits + 1L
                cachedFrozenTypeMap
            else
                serviceInputCacheMisses <- serviceInputCacheMisses + 1L
                let frozen = typeMapSource.ToFrozenDictionary()
                cachedFrozenTypeMapSource <- box typeMapSource
                cachedFrozenTypeMap <- frozen
                frozen)

    let mutable cachedVarMapSource: obj = null

    let mutable cachedVarMap: FrozenDictionary<string, PrefixOptimisedStringSet> =
        FrozenDictionary.Empty

    let varMapFor (varDefInfo: Map<string, array<string * range>>) =
        lock serviceInputCacheLock (fun () ->
            if Object.ReferenceEquals(cachedVarMapSource, varDefInfo) then
                serviceInputCacheHits <- serviceInputCacheHits + 1L
                cachedVarMap
            else
                serviceInputCacheMisses <- serviceInputCacheMisses + 1L
                let varMap =
                    (varDefInfo
                     |> Map.toSeq
                     |> PSeq.map (fun (k, s) -> KeyValuePair(k, s |> Seq.map fst |> createStringSet)))
                        .ToFrozenDictionary()
                cachedVarMapSource <- box varDefInfo
                cachedVarMap <- varMap
                varMap)

    let mutable cachedAliasKeyMapKey: (obj * obj * obj) voption = ValueNone

    let mutable cachedAliasKeyMap: Map<string, HashSet<CWTools.Utilities.StringToken>> =
        Map.empty

    let aliasKeyMapFor
        (rulesWrapper: RulesWrapper)
        (typeMapSource: Map<string, PrefixOptimisedStringSet>)
        (enumMapSource: FrozenDictionary<string, string * PrefixOptimisedStringSet>)
        =
        lock serviceInputCacheLock (fun () ->
            match cachedAliasKeyMapKey with
            | ValueSome(w, t, e) when
                Object.ReferenceEquals(w, rulesWrapper)
                && Object.ReferenceEquals(t, typeMapSource)
                && Object.ReferenceEquals(e, enumMapSource)
                ->
                serviceInputCacheHits <- serviceInputCacheHits + 1L
                cachedAliasKeyMap
            | _ ->
                serviceInputCacheMisses <- serviceInputCacheMisses + 1L
                let result = computeAliasKeyMap rulesWrapper (frozenTypeMapFor typeMapSource) enumMapSource
                cachedAliasKeyMapKey <- ValueSome(box rulesWrapper, box typeMapSource, box enumMapSource)
                cachedAliasKeyMap <- result
                result)

    let buildRuleValidationServiceFor
        (sourceLookup: 'L)
        (sourceTempEnumMap: FrozenDictionary<string, string * PrefixOptimisedStringSet>)
        rulesWrapper
        typeMap
        varMap
        loc
        files
        aliasKeyMap
        =
        let processLoc, validateLoc = settings.locFunctions sourceLookup

        RuleValidationService(
            rulesWrapper,
            sourceLookup.typeDefs,
            typeMap,
            sourceTempEnumMap,
            varMap,
            loc,
            files,
            sourceLookup.eventTargetLinksMap,
            sourceLookup.valueTriggerMap,
            settings.anyScope,
            settings.changeScope,
            settings.defaultContext,
            settings.defaultLang,
            processLoc,
            validateLoc,
            extendedConfigMetadata = sourceLookup.extendedConfigMetadata,
            ?aliasKeyMapOverride = aliasKeyMap,
            scopeContextOverride = settings.scopeContextOverride
        )

    let buildRuleValidationService rulesWrapper typeMap varMap loc files aliasKeyMap =
        buildRuleValidationServiceFor lookup tempEnumMap rulesWrapper typeMap varMap loc files aliasKeyMap

    let buildServicesFor
        (sourceLookup: 'L)
        (sourceTempEnumMap: FrozenDictionary<string, string * PrefixOptimisedStringSet>)
        rulesWrapper
        (typeMapSource: Map<string, PrefixOptimisedStringSet>)
        loc
        files
        =
        let typeMap = frozenTypeMapFor typeMapSource
        let varMap = varMapFor sourceLookup.varDefInfo
        let aliasKeyMap = aliasKeyMapFor rulesWrapper typeMapSource sourceTempEnumMap

        let dataTypes =
            embeddedSettings.localisationCommands
            |> function
                | Jomini dts -> dts
                | _ ->
                    { promotes = Map.empty
                      confidentFunctions = Map.empty
                      functions = Map.empty
                      dataTypes = Map.empty
                      dataTypeNames = Set.empty }

        let processLoc, validateLoc = settings.locFunctions sourceLookup
        let globalScriptVariables = sourceLookup.globalScriptedVariableNames

        let ruleValidationService =
            buildRuleValidationServiceFor
                sourceLookup
                sourceTempEnumMap
                rulesWrapper
                typeMap
                varMap
                loc
                files
                (Some aliasKeyMap)

        let infoService =
            InfoService(
                rulesWrapper,
                sourceLookup.typeDefs,
                typeMap,
                sourceTempEnumMap,
                varMap,
                loc,
                files,
                sourceLookup.eventTargetLinksMap,
                sourceLookup.valueTriggerMap,
                ruleValidationService,
                settings.changeScope,
                settings.defaultContext,
                settings.anyScope,
                settings.defaultLang,
                processLoc,
                validateLoc,
                extendedConfigMetadata = sourceLookup.extendedConfigMetadata,
                aliasKeyMapOverride = aliasKeyMap,
                scopeContextOverride = settings.scopeContextOverride
            )

        let completionService =
            CompletionService(
                rulesWrapper,
                sourceLookup.typeDefs,
                typeMap,
                sourceTempEnumMap,
                varMap,
                loc,
                files,
                sourceLookup.eventTargetLinksMap,
                sourceLookup.valueTriggerMap,
                globalScriptVariables,
                settings.changeScope,
                settings.defaultContext,
                settings.anyScope,
                settings.oneToOneScopesNames,
                settings.defaultLang,
                dataTypes,
                processLoc,
                validateLoc,
                extendedConfigMetadata = sourceLookup.extendedConfigMetadata,
                aliasKeyMapOverride = aliasKeyMap
            )

        ruleValidationService, infoService, completionService

    let buildServices rulesWrapper (typeMapSource: Map<string, PrefixOptimisedStringSet>) loc files =
        buildServicesFor lookup tempEnumMap rulesWrapper typeMapSource loc files

    /// Resolve inline [[PARAM]content] conditional blocks within a string.
    /// Handles cases where [[PARAM]content] is embedded within a larger
    /// identifier token (e.g., "prefix[[PARAM]_suffix]").
    let rec resolveInlineBracketConditionals (values: Dictionary<string, string>) (text: string) =
        if text.IndexOf("[[", StringComparison.Ordinal) < 0 then
            text
        else
            let sb = System.Text.StringBuilder(text.Length)
            let mutable i = 0

            while i < text.Length do
                if i + 1 < text.Length && text.[i] = '[' && text.[i + 1] = '[' then
                    let mutable j = i + 2
                    while j < text.Length && (text.[j] = ' ' || text.[j] = '\t') do
                        j <- j + 1
                    let negated = j < text.Length && text.[j] = '!'
                    if negated then j <- j + 1
                    while j < text.Length && (text.[j] = ' ' || text.[j] = '\t') do
                        j <- j + 1
                    let nameStart = j
                    while j < text.Length
                          && text.[j] <> ']'
                          && text.[j] <> ' '
                          && text.[j] <> '\t'
                          && text.[j] <> '\r'
                          && text.[j] <> '\n' do
                        j <- j + 1
                    let paramName = text.Substring(nameStart, j - nameStart)
                    while j < text.Length && (text.[j] = ' ' || text.[j] = '\t') do
                        j <- j + 1

                    if paramName.Length > 0
                       && (System.Char.IsLetterOrDigit(paramName.[0]) || paramName.[0] = '_')
                       && j < text.Length
                       && text.[j] = ']' then
                        let contentStart = j + 1
                        let mutable depth = 1
                        let mutable k = contentStart

                        while k < text.Length && depth > 0 do
                            if k + 1 < text.Length && text.[k] = '[' && text.[k + 1] = '[' then
                                depth <- depth + 1
                                k <- k + 2
                                while k < text.Length && text.[k] <> ']' do
                                    k <- k + 1
                                if k < text.Length then
                                    k <- k + 1
                            elif text.[k] = ']' then
                                depth <- depth - 1
                                if depth > 0 then
                                    k <- k + 1
                            else
                                k <- k + 1

                        if depth = 0 then
                            let content = text.Substring(contentStart, k - contentStart)
                            let presentAndEnabled =
                                match values.TryGetValue paramName with
                                | true, v when not (String.Equals(v.Trim(), "no", StringComparison.OrdinalIgnoreCase)) -> true
                                | _ -> false
                            let includeContent = if negated then not presentAndEnabled else presentAndEnabled
                            if includeContent then
                                sb.Append(resolveInlineBracketConditionals values content) |> ignore
                            i <- k + 1
                        else
                            sb.Append(text.[i]) |> ignore
                            i <- i + 1
                    else
                        sb.Append(text.[i]) |> ignore
                        i <- i + 1
                else
                    sb.Append(text.[i]) |> ignore
                    i <- i + 1

            sb.ToString()

    let emptyParamDict = Dictionary<string, string>(0, StringComparer.Ordinal)

    let createScriptedParameterReplacer (parameters: (string * string) seq) =
        let isEmptyList =
            match parameters with
            | :? ((string * string) list) as l -> List.isEmpty l
            | _ -> false

        let values =
            if isEmptyList then
                emptyParamDict
            else
                let d = Dictionary<string, string>(StringComparer.Ordinal)
                for (key, value) in parameters do
                    let name = normalizeParameterKey key
                    if not (String.IsNullOrWhiteSpace name) then
                        d.[name] <- value
                if d.Count = 0 then emptyParamDict else d

        fun (text: string) ->
            if String.IsNullOrEmpty text then
                text
            else
                let hasBrackets = text.IndexOf("[[", StringComparison.Ordinal) >= 0
                let afterBrackets =
                    if hasBrackets then resolveInlineBracketConditionals values text else text

                if values.Count = 0 && afterBrackets.IndexOf('|') < 0 then
                    afterBrackets
                else
                    CWTools.Utilities.ParameterSubstitution.replace values true afterBrackets

    let replaceScriptedParameters (parameters: (string * string) seq) (text: string) =
        (createScriptedParameterReplacer parameters) text

    let replaceNodeScriptedParameters (parameters: (string * string) list) (node: Node) =
        let stringReplace = createScriptedParameterReplacer parameters

        let rec foldOverNode (node: Node) =
            let nodeKey = node.Key
            let newNodeKey = stringReplace nodeKey

            if not (obj.ReferenceEquals(newNodeKey, nodeKey)) && newNodeKey <> nodeKey then
                node.Key <- newNodeKey

            let children = node.AllArray

            for i = 0 to children.Length - 1 do
                match children.[i] with
                | LeafC l ->
                    let leafKey = l.Key
                    let newLeafKey = stringReplace leafKey

                    if not (obj.ReferenceEquals(newLeafKey, leafKey)) && newLeafKey <> leafKey then
                        l.Key <- newLeafKey

                    match l.Value with
                    | Value.String s ->
                        let raw = s.GetString()
                        let replaced = stringReplace raw

                        if not (obj.ReferenceEquals(replaced, raw)) && replaced <> raw then
                            l.Value <- String(CWTools.Utilities.StringResource.stringManager.InternIdentifierToken replaced)
                    | Value.QString s ->
                        let raw = s.GetString()
                        let replaced = stringReplace raw

                        if not (obj.ReferenceEquals(replaced, raw)) && replaced <> raw then
                            l.Value <- QString(CWTools.Utilities.StringResource.stringManager.InternIdentifierToken replaced)
                    | _ -> ()
                | LeafValueC l ->
                    match l.Value with
                    | Value.String s ->
                        let raw = s.GetString()
                        let replaced = stringReplace raw

                        if not (obj.ReferenceEquals(replaced, raw)) && replaced <> raw then
                            l.Value <- String(CWTools.Utilities.StringResource.stringManager.InternIdentifierToken replaced)
                    | Value.QString s ->
                        let raw = s.GetString()
                        let replaced = stringReplace raw

                        if not (obj.ReferenceEquals(replaced, raw)) && replaced <> raw then
                            l.Value <- QString(CWTools.Utilities.StringResource.stringManager.InternIdentifierToken replaced)
                    | _ -> ()
                | NodeC child -> foldOverNode child
                | _ -> ()

        foldOverNode node

    let mergeDefinedVariablesMany
        (initial: Map<string, (string * range) array>)
        (maps: seq<Map<string, ResizeArray<string * range>>>)
        =
        let chunksByKey = Dictionary<string, ResizeArray<ResizeArray<string * range>>>(StringComparer.Ordinal)

        for map in maps do
            for kv in map do
                let mutable list = Unchecked.defaultof<_>

                if not (chunksByKey.TryGetValue(kv.Key, &list)) then
                    list <- ResizeArray<_>()
                    chunksByKey.[kv.Key] <- list

                list.Add(kv.Value)

        let mutable result = initial

        for kv in chunksByKey do
            let key = kv.Key
            let chunks = kv.Value
            let existing = result |> Map.tryFind key |> Option.defaultValue [||]
            let mutable total = existing.Length

            for i = 0 to chunks.Count - 1 do
                total <- total + chunks.[i].Count

            let combined = Array.zeroCreate<string * range> total
            let mutable offset = 0

            // Fold semantics prepend newer chunks before older chunks while preserving per-chunk order.
            for i = chunks.Count - 1 downto 0 do
                let chunk = chunks.[i]
                let count = chunk.Count

                if count > 0 then
                    chunk.CopyTo(0, combined, offset, count)
                    offset <- offset + count

            if existing.Length > 0 then
                Array.Copy(existing, 0, combined, offset, existing.Length)

            result <- Map.add key combined result

        result

    // Both full and staged refresh use this exact deterministic winner helper.
    let scriptedVariableContributions (entities: struct (Entity * Lazy<'T>) list) =
        entities
        |> Seq.map (fun struct (entity, _) -> entity)
        |> ScriptedVariableContribution.collect

    let refreshConfigFor
        (refreshLookup: 'L)
        (initialTempTypeMap: Map<string, PrefixOptimisedStringSet>)
        (initialTempEnumMap: FrozenDictionary<string, string * PrefixOptimisedStringSet>)
        (initialRulesDataGenerated: bool)
        =
        // Full refresh preparation owns all of its mutable state. In particular,
        // the clone is never installed into the live RulesManager.lookup field.
        let lookup = refreshLookup
        let mutable tempTypeMap = initialTempTypeMap
        let mutable tempEnumMap = initialTempEnumMap
        let mutable rulesDataGenerated = initialRulesDataGenerated

        let refreshDynamicParameterEnums () =
            settings.refreshConfigBeforeFirstTypesHook lookup resources embeddedSettings
            tempEnumMap <- enumMapFrom lookup.enumDefs

        let buildRuleValidationService rulesWrapper typeMap varMap loc files aliasKeyMap =
            buildRuleValidationServiceFor lookup tempEnumMap rulesWrapper typeMap varMap loc files aliasKeyMap

        let buildServices rulesWrapper typeMapSource loc files =
            buildServicesFor lookup tempEnumMap rulesWrapper typeMapSource loc files

        let timer = System.Diagnostics.Stopwatch()
        let endToEndTimer = System.Diagnostics.Stopwatch()
        timer.Start()
        endToEndTimer.Start()
        let rulesWrapper = rulesWrapperFor lookup.configRules

        // Materialize all entities once to avoid repeated Seq creation (5+ calls previously)
        let allEntitiesList = resources.AllEntities() |> Seq.toList

        let collectMaxUtilitySlots (entities: Entity list) =
            let mutable maxLarge = 0
            let mutable maxMedium = 0
            let mutable maxSmall = 0
            let mutable maxAux = 0

            let rec visitNode (node: Node) =
                for leaf in node.Leaves do
                    let key = leaf.Key
                    let valueText = leaf.ValueText
                    match leaf.Value with
                    | Value.Int i ->
                        if i >= 0L && i <= int64 Int32.MaxValue then
                            let value = int i
                            if key.Equals("large_utility_slots", StringComparison.OrdinalIgnoreCase) then
                                maxLarge <- max maxLarge value
                            elif key.Equals("medium_utility_slots", StringComparison.OrdinalIgnoreCase) then
                                maxMedium <- max maxMedium value
                            elif key.Equals("small_utility_slots", StringComparison.OrdinalIgnoreCase) then
                                maxSmall <- max maxSmall value
                            elif key.Equals("aux_utility_slots", StringComparison.OrdinalIgnoreCase) then
                                maxAux <- max maxAux value
                    | _ ->
                        let parsed, num = System.Int32.TryParse(valueText)
                        if parsed then
                            if key.Equals("large_utility_slots", StringComparison.OrdinalIgnoreCase) then
                                maxLarge <- max maxLarge num
                            elif key.Equals("medium_utility_slots", StringComparison.OrdinalIgnoreCase) then
                                maxMedium <- max maxMedium num
                            elif key.Equals("small_utility_slots", StringComparison.OrdinalIgnoreCase) then
                                maxSmall <- max maxSmall num
                            elif key.Equals("aux_utility_slots", StringComparison.OrdinalIgnoreCase) then
                                maxAux <- max maxAux num

                for child in node.Nodes do
                    visitNode child

            for e in entities do
                visitNode e.entity

            maxLarge, maxMedium, maxSmall, maxAux

        /// Enums
        let complexEnumDefs =
            getEnumsFromComplexEnums complexEnums (allEntitiesList |> Seq.map structFst)

        let allEnums = simpleEnums @ complexEnumDefs

        let allEnums =
            if settings.stellarisScopeTriggers then
                let maxL, maxM, maxS, maxA = collectMaxUtilitySlots (allEntitiesList |> List.map structFst)
                allEnums
                |> List.map (fun e ->
                    if e.key.Equals("utility_component_slots", StringComparison.OrdinalIgnoreCase) then
                        let existingSet = e.values |> HashSet
                        let extraValues = [
                            for i in 1 .. maxL do
                                let v = $"LARGE_UTILITY_{i}"
                                if not (existingSet.Contains v) then yield v
                            for i in 1 .. maxM do
                                let v = $"MEDIUM_UTILITY_{i}"
                                if not (existingSet.Contains v) then yield v
                            for i in 1 .. maxS do
                                let v = $"SMALL_UTILITY_{i}"
                                if not (existingSet.Contains v) then yield v
                            for i in 1 .. maxA do
                                let v = $"AUX_UTILITY_{i}"
                                if not (existingSet.Contains v) then yield v
                        ]
                        if List.isEmpty extraValues then
                            e
                        else
                            let newValues = Array.append e.values (extraValues |> List.toArray)
                            let newValuesWithRange = 
                                Array.append e.valuesWithRange (extraValues |> List.map (fun v -> v, None) |> List.toArray)
                            { e with values = newValues; valuesWithRange = newValuesWithRange }
                    else
                        e
                )
            else
                allEnums

        let newEnumDefs =
            allEnums
            |> Seq.map (fun e -> (e.key, (e.description, e.valuesWithRange)))
            |> Map.ofSeq

        lookup.enumDefs <- addEmbeddedEnumDefData newEnumDefs

        refreshDynamicParameterEnums ()

        /// First pass type defs
        let loc = currentLoc ()
        // log "Refresh rule caches time: %i" timer.ElapsedMilliseconds; timer.Restart()
        let files = currentFiles ()
        // log "Refresh rule caches time: %i" timer.ElapsedMilliseconds; timer.Restart()
        // log "Refresh rule caches time: %i" timer.ElapsedMilliseconds; timer.Restart()

        let allEntities = allEntitiesList |> Seq.map structFst

        let refreshTypeInfo (typesToProcess: TypeDefinition list) (baseTypeDefInfo: Map<string, TypeDefInfo array> option) =
            let emptyVarMap: FrozenDictionary<string, PrefixOptimisedStringSet> = FrozenDictionary.Empty

            let tempRuleValidationService =
                buildRuleValidationService
                    rulesWrapper
                    (tempTypeMap.ToFrozenDictionary())
                    emptyVarMap
                    loc
                    files
                    None

            let typeDefInfo =
                getTypesFromDefinitions (Some tempRuleValidationService) typesToProcess allEntities

            let mergedTypeDefInfo =
                match baseTypeDefInfo with
                | Some baseInfo ->
                    typeDefInfo
                    |> Map.fold (fun acc k v -> Map.add k v acc) baseInfo
                | None ->
                    typeDefInfo

            lookup.typeDefInfo <- addEmbeddedTypeDefData mergedTypeDefInfo // |> Map.map (fun _ v -> v |> List.map (fun (_, t, r) -> (t, r)))

            typeMapFromTypeDefInfo tempTypeMap lookup.typeDefInfo

        // Round 1: evaluate all types to establish base definitions
        tempTypeMap <- refreshTypeInfo tempTypes None
        let initialTypeDefInfo = lookup.typeDefInfo
        let dynamicSubtypes = tempTypes |> List.filter (fun t -> not t.subtypes.IsEmpty)

        logDiag $"Pre-refresh types time: %0.3f{float timer.ElapsedMilliseconds / 1000.0}"
        timer.Restart()
        let mutable i = 0
        let mutable beforeCount = tempTypeMap.Values |> Seq.sumBy _.IdCount

        let step () =
            //log "%A" current
            i <- i + 1
            if dynamicSubtypes.IsEmpty then
                true
            else
                // In subsequent iterations, only re-evaluate types which actually have subtypes
                tempTypeMap <- refreshTypeInfo dynamicSubtypes (Some initialTypeDefInfo)
                logDiag $"Refresh types time: %0.3f{float timer.ElapsedMilliseconds / 1000.0}"
                timer.Restart()
                let afterCount = tempTypeMap.Values |> Seq.sumBy _.IdCount
                let complete = beforeCount = afterCount || i > 5
                beforeCount <- afterCount
                complete

        // TODO check this actually stops early
        while not (step ()) do
            ()

        let emptyVarMap: FrozenDictionary<string, PrefixOptimisedStringSet> = FrozenDictionary.Empty

        let tempRuleValidationService =
            buildRuleValidationService
                rulesWrapper
                (tempTypeMap.ToFrozenDictionary())
                emptyVarMap
                loc
                files
                None

        lookup.typeDefInfoForValidation <- typeDefInfoForValidationFrom lookup.typeDefInfo

        settings.refreshConfigAfterFirstTypesHook lookup resources embeddedSettings

        tempTypeMap <- typeMapFromTypeDefInfo tempTypeMap lookup.typeDefInfo

        let processLoc, validateLoc = settings.locFunctions lookup

        let tempInfoService =
            InfoService(
                rulesWrapper,
                lookup.typeDefs,
                tempTypeMap.ToFrozenDictionary(),
                tempEnumMap,
                FrozenDictionary.Empty,
                loc,
                files,
                lookup.eventTargetLinksMap,
                lookup.valueTriggerMap,
                tempRuleValidationService,
                settings.changeScope,
                settings.defaultContext,
                settings.anyScope,
                settings.defaultLang,
                processLoc,
                validateLoc,
                extendedConfigMetadata = lookup.extendedConfigMetadata,
                scopeContextOverride = settings.scopeContextOverride
            )


        // Computed-data lazies are rebuilt after the new services are published.
        // Refresh derives its small cross-entity fact set directly from the raw entities.
        let predefValues =
            tempValues
            |> Map.map (fun k vs -> (expandPredefinedValues tempTypeMap lookup.enumDefs vs))
            |> Map.toList
            |> List.map (fun (s, sl) -> s, (sl |> Seq.map (fun s2 -> s2, range.Zero) |> Array.ofSeq))
            |> Map.ofList

        let subTimer = System.Diagnostics.Stopwatch.StartNew()
        let collectEntityFacts (entity: Entity) =
            try
                let struct (referencedTypes, definedVariables, savedEventTargets) =
                    tempInfoService.BatchRefreshFolds("scripted_effect", entity)
                let scriptedEffectReferences =
                    match referencedTypes.TryGetValue "scripted_effect" with
                    | true, refs -> List.ofSeq refs
                    | false, _ -> []
                struct (definedVariables, scriptedEffectReferences, savedEventTargets)
            with ex ->
                // Keep refresh safe for unusual rule sets while retaining the old individual-fold behaviour.
                logDiag $"Refresh compact fact batch failed for %s{entity.filepath}: %s{ex.Message}"
                let scriptedEffectReferences =
                    match (tempInfoService.GetReferencedTypes entity).TryGetValue "scripted_effect" with
                    | true, refs -> List.ofSeq refs
                    | false, _ -> []
                struct (
                    tempInfoService.GetDefinedVariables entity,
                    scriptedEffectReferences,
                    tempInfoService.GetSavedEventTargets entity
                )

        let entityFacts =
            allEntitiesList
            |> PSeq.map (fun struct (entity, _) -> collectEntityFacts entity)
            |> Seq.toArray
        logDiag $"Refresh step compact entity facts: %0.3f{float subTimer.ElapsedMilliseconds / 1000.0}s"
        subTimer.Restart()

        let results =
            entityFacts
            |> Seq.map (fun struct (definedVariables, _, _) -> definedVariables)
            |> mergeDefinedVariablesMany predefValues
        logDiag $"Refresh step GetDefinedVariables: %0.3f{float subTimer.ElapsedMilliseconds / 1000.0}s"
        subTimer.Restart()

        let collectExpandedScriptedData () =
            let entityMap =
                allEntitiesList
                |> Seq.map (fun struct (e, d) -> e.filepath, struct (e, d))
                |> Map.ofSeq

            let rec findNodeAtPosition (node: Node) (pos: range) =
                if node.Position.Equals pos then
                    Some node
                else
                    node.Nodes
                    |> Seq.tryFind (fun n -> rangeContainsRange n.Position pos)
                    |> Option.bind (fun child -> findNodeAtPosition child pos)

            let findEntityNode (pos: range) =
                entityMap
                |> Map.tryFind pos.FileName
                |> Option.bind (fun struct (e, _) -> findNodeAtPosition e.entity pos |> Option.map (fun n -> e, n))

            let scriptedEffectContextAtPosition (entity: Entity) (pos: range) =
                let cursor = mkPos pos.StartLine (int pos.StartColumn)
                match tempInfoService.GetInfo(cursor, entity) with
                | Some(context, (_, Some(TypeRef(typeName, _)), _)) when typeName == "scripted_effect" -> Some context
                | _ -> None

            let infoContextAtPosition (entity: Entity) (pos: range) =
                let cursor = mkPos pos.StartLine (int pos.StartColumn)
                tempInfoService.GetInfo(cursor, entity) |> Option.map fst

            let expandedPathToPosition (expandedRoot: Node) (pos: range) =
                let rec pathToPosition path (node: Node) =
                    node.Nodes
                    |> Seq.tryFind (fun child -> rangeContainsRange child.Position pos)
                    |> Option.map (fun child -> pathToPosition (child :: path) child)
                    |> Option.defaultValue (List.rev path)

                pathToPosition [] expandedRoot

            let isUnresolvedScope (scope: Scope) =
                scope.Equals(settings.anyScope) || scope.Equals(scopeManager.InvalidScope)

            let oneToOneScopeNames =
                settings.oneToOneScopesNames |> List.map _.ToUpperInvariant() |> Set.ofList

            // Scripted effects execute inline. InfoService describes the definition's
            // relative scope frames; replay only the frames introduced below its root
            // over the caller context. This preserves rule-driven iterators as well as
            // relative FROM/FROMFROM cursors and PREV's restored frame stack.
            // The frames depend only on the expanded definition, so they are captured once
            // and replayed for every caller scope.
            let captureScriptedFrames
                (expandedRoot: Node)
                (rootContext: ScopeContext)
                (staticContext: ScopeContext)
                (pos: range)
                =
                let introducedCount = max 0 (staticContext.Scopes.Length - rootContext.Scopes.Length)
                let staticDepths = staticContext.FromDepth :: staticContext.FromDepthStack

                let introducedFrames =
                    List.zip
                        (staticContext.Scopes |> List.truncate introducedCount)
                        (staticDepths |> List.truncate introducedCount)
                    |> List.rev

                let nearestExplicitScope =
                    expandedPathToPosition expandedRoot pos
                    |> List.rev
                    |> List.tryFind (fun node ->
                        let key = node.Key.ToUpperInvariant()

                        oneToOneScopeNames.Contains key
                        || key.StartsWith("EVENT_TARGET:", StringComparison.Ordinal)
                        || key.StartsWith("PARAMETER:", StringComparison.Ordinal))
                    |> Option.map (fun node -> node.Key.ToUpperInvariant())

                struct (introducedFrames, rootContext.FromDepth, (nearestExplicitScope = Some "ROOT"))

            let materializeScriptedContext
                (callContext: ScopeContext)
                (struct (introducedFrames: (Scope * int) list, rootFromDepth: int, usesRootScope: bool))
                =
                let mutable previousStaticDepth = rootFromDepth
                let mutable previousActualDepth = callContext.FromDepth
                let mutable actualContext = callContext

                for staticScope, staticDepth in introducedFrames do
                    let actualDepth =
                        if FromPath.usesFixedSlots callContext.FromDepth || FromPath.usesFixedSlots staticDepth then
                            FromPath.FixedSlots
                        elif staticDepth = 0 then
                            0
                        elif previousStaticDepth >= 0 && staticDepth >= previousStaticDepth then
                            previousActualDepth + staticDepth - previousStaticDepth
                        else
                            staticDepth

                    let actualScope =
                        if not (isUnresolvedScope staticScope) then
                            staticScope
                        elif staticDepth > 0 then
                            let fromIndex =
                                if FromPath.usesFixedSlots callContext.FromDepth then staticDepth else actualDepth

                            callContext.GetFrom fromIndex
                        elif usesRootScope then
                            callContext.Root
                        else
                            settings.anyScope

                    actualContext <- actualContext.PushScope(actualScope, actualDepth)
                    previousStaticDepth <- staticDepth
                    previousActualDepth <- actualDepth

                actualContext

            let lower (s: string) = s.ToLowerInvariant()

            let typedScriptedDefinitions =
                lookup.typeDefInfo
                |> Map.tryFind "scripted_effect"
                |> Option.defaultValue [||]
                |> Array.choose (fun se ->
                    findEntityNode se.range
                    |> Option.map (fun (entity, node) -> lower se.id, (entity, node)))
                |> Map.ofArray

            // Dynamic scripted-effect type references may not exist yet during the first refresh.
            // The definition folder remains available and is the canonical fallback in that phase.
            let scriptedDefinitions =
                allEntitiesList
                |> Seq.collect (fun struct (entity, _) ->
                    let logicalPath = entity.logicalpath.Replace('\\', '/')

                    if logicalPath.StartsWith("common/scripted_effects/", StringComparison.OrdinalIgnoreCase) then
                        entity.entity.Nodes |> Seq.map (fun node -> lower node.Key, (entity, node))
                    else
                        Seq.empty)
                |> Seq.fold (fun definitions (name, definition) -> Map.add name definition definitions) typedScriptedDefinitions

            if Map.isEmpty scriptedDefinitions then
                ResizeArray()
            else
                let scriptedDefNames =
                    let hs = HashSet<string>(scriptedDefinitions.Count, StringComparer.OrdinalIgnoreCase)
                    for kv in scriptedDefinitions do
                        hs.Add(kv.Key) |> ignore
                    hs

                let extractCallParams (callNode: Node) =
                    let leaves = callNode.Leaves
                    if leaves.Length = 0 then
                        []
                    else
                        let mutable acc = []
                        for i = leaves.Length - 1 downto 0 do
                            let l = leaves.[i]
                            acc <- ("$" + l.Key + "$", l.ValueText) :: acc
                        acc

                let findCallParams (pos: range) =
                    findEntityNode pos |> Option.map (snd >> extractCallParams) |> Option.defaultValue []

                let findNestedCalls (node: Node) =
                    let calls = ResizeArray<string * (string * string) list * range>()

                    let rec visit (current: Node) =
                        let arr = current.AllArray
                        for i = 0 to arr.Length - 1 do
                            match arr.[i] with
                            | LeafC value ->
                                if scriptedDefNames.Contains(value.Key) then
                                    calls.Add(value.Key, [], value.Position)
                            | _ -> ()

                        for i = 0 to arr.Length - 1 do
                            match arr.[i] with
                            | NodeC child ->
                                if scriptedDefNames.Contains(child.Key) then
                                    calls.Add(child.Key, extractCallParams child, child.Position)
                            | _ -> ()

                        for i = 0 to arr.Length - 1 do
                            match arr.[i] with
                            | NodeC child -> visit child
                            | _ -> ()

                    visit node
                    List.ofSeq calls

                // Scope inspection is relatively expensive. Restrict it to effects that can save
                // a target directly or through a bounded scripted-effect call chain.
                let directTargetSavingEffects =
                    scriptedDefinitions
                    |> Map.toSeq
                    |> Seq.choose (fun (name, (_, node)) ->
                        if
                            not (Set.isEmpty (STLProcess.findAllSavedEventTargets node))
                            || not (Set.isEmpty (STLProcess.findAllSavedGlobalEventTargets node))
                        then
                            Some name
                        else
                            None)
                    |> Set.ofSeq

                let callsByEffect =
                    scriptedDefinitions
                    |> Map.map (fun _ (_, node) ->
                        findNestedCalls node
                        |> Seq.map (fun (name, _, _) -> lower name)
                        |> Set.ofSeq)

                let rec closeTargetSavingEffects remaining targetSavingEffects =
                    if remaining <= 0 then
                        targetSavingEffects
                    else
                        let expanded =
                            callsByEffect
                            |> Map.fold (fun relevant name calls ->
                                if Set.intersect calls relevant |> Set.isEmpty then relevant else Set.add name relevant) targetSavingEffects

                        if expanded = targetSavingEffects then
                            targetSavingEffects
                        else
                            closeTargetSavingEffects (remaining - 1) expanded

                let targetSavingEffects = closeTargetSavingEffects 12 directTargetSavingEffects

                let canonicalParams (parameters: (string * string) list) =
                    // Length-prefixed encoding guarantees strict injectivity (INV-21b) even when values contain '=' or ';'.
                    let inline appendPair (sb: System.Text.StringBuilder) (k: string) (v: string) =
                        sb.Append(k.Length).Append(':').Append(k).Append(v.Length).Append(':').Append(v) |> ignore
                    match parameters with
                    | [] -> ""
                    | [ (k, v) ] ->
                        let sb = System.Text.StringBuilder(k.Length + v.Length + 8)
                        appendPair sb k v
                        sb.ToString()
                    | [ (k1, v1); (k2, v2) ] ->
                        let sb = System.Text.StringBuilder(k1.Length + v1.Length + k2.Length + v2.Length + 16)
                        if String.CompareOrdinal(k1, k2) <= 0 then
                            appendPair sb k1 v1; appendPair sb k2 v2
                        else
                            appendPair sb k2 v2; appendPair sb k1 v1
                        sb.ToString()
                    | _ ->
                        let arr = Array.ofList parameters
                        // Stable insertion sort preserves List.sortBy fst semantics with zero extra clones.
                        for i = 1 to arr.Length - 1 do
                            let cur = arr.[i]
                            let curKey = fst cur
                            let mutable j = i - 1
                            while j >= 0 && String.CompareOrdinal(fst arr.[j], curKey) > 0 do
                                arr.[j + 1] <- arr.[j]
                                j <- j - 1
                            arr.[j + 1] <- cur
                        let sb = System.Text.StringBuilder(arr.Length * 20)
                        for i = 0 to arr.Length - 1 do
                            let k, v = arr.[i]
                            appendPair sb k v
                        sb.ToString()

                let onlyConcreteValues (definedVariables: Map<string, ResizeArray<string * range>>) =
                    definedVariables
                    |> Map.toSeq
                    |> Seq.choose (fun (name, values) ->
                        let concrete =
                            values
                            |> Seq.filter (fun (value, _) -> value.IndexOf('$') < 0)
                            |> ResizeArray

                        if concrete.Count = 0 then None else Some(name, concrete))
                    |> Map.ofSeq

                // Everything an expansion result reads from its caller: the cursor of FROM, the
                // FROM slots, ROOT and the current scope. Frames below the current one are never
                // consulted, so including them would only multiply identical expansions.
                let contextKey (context: ScopeContext) =
                    String.concat
                        "|"
                        [ context.Root.ToString()
                          context.CurrentScope.ToString()
                          string context.FromDepth
                          context.From |> List.map string |> String.concat "," ]

                // The parts of an expanded definition that do not depend on the caller scope.
                // The substituted clone itself is not retained.
                let analyseDefinition name parameters =
                    scriptedDefinitions
                    |> Map.tryFind name
                    |> Option.map (fun (definitionEntity, definitionNode) ->
                        // Most calls pass no parameters. Avoid a deep clone and a
                        // second tree walk when parameter substitution is a no-op.
                        let expandedNode =
                            if List.isEmpty parameters then
                                definitionNode
                            else
                                let cloned = STLProcess.cloneNode definitionNode
                                replaceNodeScriptedParameters parameters cloned
                                cloned

                        let rootNode = Node("root")
                        rootNode.AllArray <- [| NodeC expandedNode |]

                        let expandedEntity =
                            { definitionEntity with
                                rawEntity = rootNode
                                entity = rootNode }

                        let variables =
                            tempInfoService.GetDefinedVariables expandedEntity |> onlyConcreteValues

                        let savedTargets =
                            if Set.contains name directTargetSavingEffects then
                                tempInfoService.GetSavedEventTargets expandedEntity
                                |> Seq.filter (fun (target, _, _) ->
                                    not (String.IsNullOrWhiteSpace target) && target.IndexOf('$') < 0)
                                |> Seq.toList
                            else
                                []

                        let nestedCalls = findNestedCalls expandedNode

                        if savedTargets.IsEmpty && nestedCalls.IsEmpty then
                            variables, [], []
                        else
                            let rootContext =
                                infoContextAtPosition expandedEntity expandedNode.Position
                                |> Option.defaultValue settings.defaultContext

                            let framesAt position =
                                infoContextAtPosition expandedEntity position
                                |> Option.map (fun staticContext ->
                                    captureScriptedFrames expandedNode rootContext staticContext position)

                            variables,
                            savedTargets |> List.map (fun (target, position, _) -> target, position, framesAt position),
                            nestedCalls
                            |> List.map (fun (nestedName, nestedParams, position) ->
                                lower nestedName, nestedParams, framesAt position))

                let memoize (cache: ConcurrentDictionary<string, Lazy<'Value>>) key compute =
                    match cache.TryGetValue key with
                    | true, cached -> cached.Value
                    | false, _ ->
                        cache
                            .GetOrAdd(
                                key,
                                fun _ ->
                                    Lazy<'Value>(
                                        Func<'Value> compute,
                                        System.Threading.LazyThreadSafetyMode.ExecutionAndPublication
                                    )
                            )
                            .Value

                let definitionCache = ConcurrentDictionary<string, Lazy<_>>(StringComparer.Ordinal)

                let expansionCache =
                    ConcurrentDictionary<string, Lazy<ScriptedEffectExpansion option>>(StringComparer.Ordinal)

                let rec expandScriptedEffect name parameters (callContext: ScopeContext) : ScriptedEffectExpansion option =
                    let definitionKey = name + "|" + canonicalParams parameters
                    let key = definitionKey + "|" + contextKey callContext

                    memoize expansionCache key (fun () ->
                        memoize definitionCache definitionKey (fun () -> analyseDefinition name parameters)
                        |> Option.map (fun (variables, savedTargets, nestedCalls) ->
                            let contextFor frames =
                                frames
                                |> Option.map (materializeScriptedContext callContext)
                                |> Option.defaultValue callContext

                            { key = key
                              variables = variables
                              eventTargets =
                                savedTargets
                                |> List.map (fun (target, position, frames) ->
                                    target, position, (contextFor frames).CurrentScope)
                              callees =
                                lazy
                                    (nestedCalls
                                     |> List.choose (fun (nestedName, nestedParams, frames) ->
                                         expandScriptedEffect nestedName nestedParams (contextFor frames))) }))

                // Top-level calls with the same effect, parameters and context produce
                // identical expansions. Reuse them across the reference-based and
                // scope-aware passes.
                let topLevelExpansions =
                    ConcurrentDictionary<string, Lazy<ScriptedEffectExpansion array>>(StringComparer.Ordinal)

                let collectFromTopLevel name parameters callContext =
                    match expandScriptedEffect (lower name) parameters callContext with
                    | None -> [||]
                    | Some root ->
                        memoize topLevelExpansions root.key (fun () ->
                            ScriptedEffectExpansion.collectReachable
                                ScriptedEffectExpansion.MaxDepth
                                _.key
                                _.callees.Value
                                root)

                let referencedExpansions =
                    entityFacts
                    |> PSeq.collect (fun struct (_, scriptedEffectReferences, _) -> scriptedEffectReferences)
                    |> PSeq.filter (fun reference -> reference.referenceType = ReferenceType.TypeDef)
                    |> PSeq.map (fun reference ->
                        struct (reference.position,
                                collectFromTopLevel
                                    (reference.name.GetString())
                                    (findCallParams reference.position)
                                    settings.defaultContext))
                    |> Seq.toArray

                let scopedExpansions =
                    allEntities
                    |> PSeq.collect (fun entity ->
                        let logicalPath = entity.logicalpath.Replace('\\', '/')
                        let calls =
                            if logicalPath.StartsWith("common/scripted_effects/", StringComparison.OrdinalIgnoreCase) then
                                entity.entity.Nodes |> Seq.collect findNestedCalls
                            else
                                findNestedCalls entity.entity

                        calls
                        |> Seq.filter (fun (effectName, _, _) -> Set.contains (lower effectName) targetSavingEffects)
                        |> Seq.choose (fun (effectName, parameters, position) ->
                            scriptedEffectContextAtPosition entity position
                            |> Option.map (fun ctx -> struct (position, collectFromTopLevel effectName parameters ctx))))
                    |> Seq.filter (fun struct (_, expansions) -> expansions.Length > 0)
                    |> Seq.toArray

                // The reference-based pass starts every scripted-effect call at Any and can
                // therefore duplicate the scope-aware expansion at that call site. Drop only
                // those synthetic Any duplicates. Any produced by the scope-aware pass remains
                // significant evidence that a target is ambiguous.
                let scopedExpansionPositions =
                    let set = HashSet<range>()
                    for struct (position, _) in scopedExpansions do
                        set.Add position |> ignore
                    set

                // Call sites share most of their callees. The consumers below keep the first
                // occurrence of each result, so report every expansion once per filter mode.
                let results = ResizeArray<Map<string, ResizeArray<string * range>> * (string * range * Scope) list>()
                let reported = HashSet<ScriptedEffectExpansion>(HashIdentity.Reference)
                let reportedWithoutAny = HashSet<ScriptedEffectExpansion>(HashIdentity.Reference)

                for struct (callPosition, expansions) in referencedExpansions do
                    if scopedExpansionPositions.Contains callPosition then
                        for expansion in expansions do
                            if not (reported.Contains expansion) && reportedWithoutAny.Add expansion then
                                results.Add(
                                    expansion.variables,
                                    expansion.eventTargets
                                    |> List.filter (fun (_, _, scope) -> not (scope.Equals settings.anyScope))
                                )
                    else
                        for expansion in expansions do
                            if reported.Add expansion then
                                results.Add(expansion.variables, expansion.eventTargets)

                for struct (_, expansions) in scopedExpansions do
                    for expansion in expansions do
                        if reported.Add expansion then
                            results.Add(expansion.variables, expansion.eventTargets)

                results

        let expandedScriptedData = collectExpandedScriptedData ()

        let results =
            let seenVarMaps = HashSet<obj>(ReferenceEqualityComparer.Instance)
            expandedScriptedData
            |> Seq.choose (fun (vars, _) ->
                if vars.IsEmpty || not (seenVarMaps.Add(box vars)) then None else Some vars)
            |> mergeDefinedVariablesMany results
            // The same definition is reported by its own file and by every parameter set it is expanded with.
            |> Map.map (fun _ values -> Array.distinct values)

        lookup.varDefInfo <- addEmbeddedVarDefData results
        logDiag $"Refresh step collectExpandedScriptedData: %0.3f{float subTimer.ElapsedMilliseconds / 1000.0}s"
        subTimer.Restart()

        // eprintfn "vdi %A" results
        let savedEventTargetResults =
            entityFacts
            |> Seq.map (fun struct (_, _, savedEventTargets) -> savedEventTargets)
            |> Seq.fold
                (fun (acc: ResizeArray<_>) e ->
                    acc.AddRange e
                    acc)
                (new ResizeArray<_>())

        let seenExpandedTargets = HashSet<struct (string * range * byte)>()
        for _, targets in expandedScriptedData do
            for (tName, tPos, tScope) as item in targets do
                if seenExpandedTargets.Add(struct (tName, tPos, tScope.Tag)) then
                    savedEventTargetResults.Add(item)

        lookup.savedEventTargets <- savedEventTargetResults
        logDiag $"Refresh step savedEventTargets: %0.3f{float subTimer.ElapsedMilliseconds / 1000.0}s"
        subTimer.Restart()

        //|> Seq.fold (fun m map -> Map.toList map |>  List.fold (fun m2 (n,k) -> if Map.containsKey n m2 then Map.add n ((k |> List.ofSeq)@m2.[n]) m2 else Map.add n (k |> List.ofSeq) m2) m) tempValues
        settings.refreshConfigAfterVarDefHook lookup resources embeddedSettings

        // The same ordered contribution fold is used by incremental preparation so
        // duplicate winners and reorder-only changes exactly mirror a full refresh.
        let scriptedVariables, globalScriptedVariableNames = scriptedVariableContributions allEntitiesList
        lookup.scriptedVariables <- scriptedVariables
        lookup.globalScriptedVariableNames <- globalScriptedVariableNames

        logDiag $"Refresh step scriptVariablesWithScope: %0.3f{float subTimer.ElapsedMilliseconds / 1000.0}s"
        subTimer.Restart()

        let ruleValidationService, infoService, completionService =
            buildServices rulesWrapper tempTypeMap (currentLoc ()) (currentFiles ())
        logDiag $"Refresh step buildServices: %0.3f{float subTimer.ElapsedMilliseconds / 1000.0}s"

        // log "Refresh rule caches time: %i" timer.ElapsedMilliseconds; timer.Restart()
        // game.RefreshValidationManager()
        logInfo $"Refresh all lookups: %0.3f{float endToEndTimer.ElapsedMilliseconds / 1000.0}s"
        // Log type counts for key types
        let stCount = lookup.typeDefInfo |> Map.tryFind "scripted_trigger" |> Option.map Array.length |> Option.defaultValue 0
        let seCount = lookup.typeDefInfo |> Map.tryFind "scripted_effect" |> Option.map Array.length |> Option.defaultValue 0
        logInfo $"Type counts: scripted_trigger=%d{stCount}, scripted_effect=%d{seCount}, total types=%d{lookup.typeDefInfo.Count}"
        ruleValidationService,
        infoService,
        completionService,
        tempTypeMap,
        tempEnumMap,
        rulesDataGenerated

    let refreshConfig () =
        clearPreparedTypeIndexServiceCache ()
        let (ruleValidationService,
             infoService,
             completionService,
             refreshedTempTypeMap,
             refreshedTempEnumMap,
             refreshedRulesDataGenerated) =
            refreshConfigFor lookup tempTypeMap tempEnumMap rulesDataGenerated

        tempTypeMap <- refreshedTempTypeMap
        tempEnumMap <- refreshedTempEnumMap
        rulesDataGenerated <- refreshedRulesDataGenerated
        ruleValidationService, infoService, completionService

    let resourcesExcluding (files: string list) =
        let fileSet = files |> List.map normaliseFilePath |> Set.ofList
        let readOnly () = invalidOp "Detached deletion resources are read-only"
        { new IResourceAPI<'T> with
            member _.UpdateFiles = fun _ -> readOnly ()
            member _.UpdateFile = fun _ -> readOnly ()
            member _.RemoveFile = fun _ -> readOnly ()
            member _.PrepareRemoveFiles _ = readOnly ()
            member _.CommitRemoveFiles _ = readOnly ()
            member _.GetResources =
                fun () ->
                    resources.GetResources()
                    |> List.filter (function
                        | EntityResource(_, entity) -> not (fileSet.Contains(normaliseFilePath entity.filepath))
                        | FileResource(_, file) -> not (fileSet.Contains(normaliseFilePath file.filepath))
                        | FileWithContentResource(_, file) -> not (fileSet.Contains(normaliseFilePath file.filepath)))
            member _.ValidatableFiles =
                fun () ->
                    resources.ValidatableFiles()
                    |> List.filter (fun f -> not (fileSet.Contains(normaliseFilePath f.filepath)))
            member _.AllEntities =
                fun () ->
                    resources.AllEntities()
                    |> Seq.filter (fun struct (entity, _) -> not (fileSet.Contains(normaliseFilePath entity.filepath)))
            member _.ValidatableEntities =
                fun () ->
                    resources.ValidatableEntities()
                    |> List.filter (fun struct (entity, _) -> not (fileSet.Contains(normaliseFilePath entity.filepath)))
            member _.ForceRecompute() = readOnly ()
            member _.ForceDynamicParameterData(_, _) = readOnly ()
            member _.ForceDynamicParameterDataForFiles _ = readOnly ()
            member _.ForceRulesDataGenerate() = ()
            member _.GetInlineScriptCallers scriptName =
                resources.GetInlineScriptCallers scriptName
                |> List.filter (fun f -> not (fileSet.Contains(normaliseFilePath f)))
            member _.RefreshInlineScriptCallers _ = readOnly ()
            member _.PrepareInlineScriptCallers _ = readOnly ()
            member _.CommitInlineScriptCallers _ = readOnly ()
            member _.GetFileNames =
                fun () ->
                    resources.GetFileNames()
                    |> Seq.filter (fun f -> not (fileSet.Contains(normaliseFilePath f)))
            member _.GetEntityByFilePath path =
                if fileSet.Contains(normaliseFilePath path) then None
                else resources.GetEntityByFilePath path }
    let getEntityByFilePathWithFallback (path: string) =
        match resources.GetEntityByFilePath path with
        | Some entity -> Some entity
        | None ->
            let target = normaliseFilePath path
            let fallback =
                resources.AllEntities()
                |> Seq.tryFind (fun struct (entity, _) -> normaliseFilePath entity.filepath = target)
            if fallback.IsSome then
                logDiag $"Refresh scripted types used normalised entity lookup fallback for %s{path}"
            fallback

    /// `loadConfigRulesHook` leaves only the links embedded in the rules. Generate the data links
    /// and saved event target scopes again with the hook a full refresh ends with; without them,
    /// `event_target:` scopes stay unknown until the next full refresh.
    let restoreGeneratedLinks (resourceSource: IResourceAPI<'T>) =
        settings.refreshConfigAfterVarDefHook lookup resourceSource embeddedSettings

    let refreshScriptedTypes (files: string list) (typeKeys: string list) =
        let timer = System.Diagnostics.Stopwatch.StartNew()
        let typeKeys = typeKeys |> List.distinct
        let typeKeySet = typeKeys |> Set.ofList
        let fileSet = files |> List.map normaliseFilePath |> Set.ofList

        lookup.configRules <- settings.loadConfigRulesHook baseConfigRules lookup embeddedSettings
        refreshDynamicParameterEnums ()
        let rulesWrapper = rulesWrapperFor lookup.configRules
        let loc = currentLoc ()
        let allFiles = currentFiles ()
        let emptyVarMap: FrozenDictionary<string, PrefixOptimisedStringSet> = FrozenDictionary.Empty
        let baseFrozenTypeMap = frozenTypeMapFor tempTypeMap

        let tempRuleValidationService =
            buildRuleValidationService
                rulesWrapper
                baseFrozenTypeMap
                emptyVarMap
                loc
                allFiles
                (Some(aliasKeyMapFor rulesWrapper tempTypeMap tempEnumMap))

        let entities =
            files
            |> List.choose (fun path ->
                getEntityByFilePathWithFallback path
                |> Option.map (fun struct (entity, _) -> entity))

        let changedTypes =
            tempTypes |> List.filter (fun t -> typeKeySet.Contains t.name)

        let changedTypeDefInfo =
            if entities.IsEmpty || changedTypes.IsEmpty then
                Map.empty
            else
                getTypesFromDefinitions (Some tempRuleValidationService) changedTypes entities

        lookup.typeDefInfo <-
            typeKeys
            |> List.fold
                (fun typeDefInfo typeKey ->
                    let existing =
                        typeDefInfo
                        |> Map.tryFind typeKey
                        |> Option.defaultValue [||]
                        |> Array.filter (TypeDefinitionSource.isInFiles normaliseFilePath fileSet >> not)

                    let updated =
                        changedTypeDefInfo
                        |> Map.tryFind typeKey
                        |> Option.defaultValue [||]

                    typeDefInfo |> Map.add typeKey (Array.append existing updated))
                lookup.typeDefInfo

        tempTypeMap <-
            typeKeys
            |> List.fold
                (fun acc typeKey ->
                    let ids =
                        lookup.typeDefInfo
                        |> Map.tryFind typeKey
                        |> Option.defaultValue [||]
                        |> Seq.map _.id
                    Map.add typeKey (createStringSet ids) acc)
                tempTypeMap
        lookup.typeDefInfoForValidation <- typeDefInfoForValidationFrom lookup.typeDefInfo
        restoreGeneratedLinks resources

        let scriptedVariables, globalScriptedVariableNames =
            resources.AllEntities() |> Seq.toList |> scriptedVariableContributions
        lookup.scriptedVariables <- scriptedVariables
        lookup.globalScriptedVariableNames <- globalScriptedVariableNames

        let ruleValidationService, infoService, completionService =
            buildServices rulesWrapper tempTypeMap loc allFiles

        logInfo $"Refresh scripted types: files=%d{files.Length}, typeKeys=%d{typeKeys.Length}, elapsed=%0.3f{float timer.ElapsedMilliseconds / 1000.0}s"
        ruleValidationService, infoService, completionService

    let prepareTypeIndexFrom (resourceSource: IResourceAPI<'T>) (files: string list) (typeKeys: string list) : StagedTypeIndex option =
        let timer = System.Diagnostics.Stopwatch.StartNew()
        let typeKeys = typeKeys |> List.distinct
        let typeKeySet = typeKeys |> Set.ofList
        let fileSet = files |> List.map normaliseFilePath |> Set.ofList

        // Snapshot the shared maps once; the folds below seed from these locals, never the
        // live lookup fields, so this whole function leaves shared state untouched.
        let baseTypeDefInfo = lookup.typeDefInfo
        let baseTempTypeMap = tempTypeMap

        let configRulesIdentity = box lookup.configRules
        let typeMapIdentity = box baseTempTypeMap
        let typeRulesEpoch = ResourceManagerEager.currentTypeRules ()
        let localisationEpoch = ResourceManagerEager.currentLocalisation ()
        let fileSetEpoch = ResourceManagerEager.currentFileSet ()

        let tempRuleValidationService =
            lock preparedTypeIndexServiceCacheLock (fun () ->
                match preparedTypeIndexServiceCache with
                | Some(cachedRules, cachedTypeMap, cachedTypeRules, cachedLocalisation, cachedFiles, service)
                    when Object.ReferenceEquals(cachedRules, configRulesIdentity)
                         && Object.ReferenceEquals(cachedTypeMap, typeMapIdentity)
                         && cachedTypeRules = typeRulesEpoch
                         && cachedLocalisation = localisationEpoch
                         && cachedFiles = fileSetEpoch ->
                    preparedTypeIndexServiceCacheHits <- preparedTypeIndexServiceCacheHits + 1L
                    service
                | _ ->
                    preparedTypeIndexServiceCacheMisses <- preparedTypeIndexServiceCacheMisses + 1L
                    let rulesWrapper = rulesWrapperFor lookup.configRules
                    let loc = currentLoc ()
                    let allFiles = currentFilesFrom resourceSource
                    let emptyVarMap: FrozenDictionary<string, PrefixOptimisedStringSet> = FrozenDictionary.Empty
                    let baseFrozenTypeMap = frozenTypeMapFor baseTempTypeMap
                    let service =
                        buildRuleValidationService
                            rulesWrapper
                            baseFrozenTypeMap
                            emptyVarMap
                            loc
                            allFiles
                            (Some(aliasKeyMapFor rulesWrapper baseTempTypeMap tempEnumMap))
                    preparedTypeIndexServiceCache <-
                        Some(
                            configRulesIdentity,
                            typeMapIdentity,
                            typeRulesEpoch,
                            localisationEpoch,
                            fileSetEpoch,
                            service
                        )
                    service)

        let entities =
            files
            |> List.choose (fun path ->
                resourceSource.GetEntityByFilePath path
                |> Option.map (fun struct (entity, _) -> entity))

        let changedTypes =
            tempTypes |> List.filter (fun t -> typeKeySet.Contains t.name)

        let changedTypeDefInfo =
            if entities.IsEmpty || changedTypes.IsEmpty then
                Map.empty
            else
                getTypesFromDefinitions (Some tempRuleValidationService) changedTypes entities

        let newTypeDefInfo =
            typeKeys
            |> List.fold
                (fun typeDefInfo typeKey ->
                    let existing =
                        typeDefInfo
                        |> Map.tryFind typeKey
                        |> Option.defaultValue [||]
                        |> Array.filter (TypeDefinitionSource.isInFiles normaliseFilePath fileSet >> not)

                    let updated =
                        changedTypeDefInfo
                        |> Map.tryFind typeKey
                        |> Option.defaultValue [||]

                    typeDefInfo |> Map.add typeKey (Array.append existing updated))
                baseTypeDefInfo

        let newTempTypeMap: Map<string, PrefixOptimisedStringSet> =
            typeKeys
            |> List.fold
                (fun (acc: Map<string, PrefixOptimisedStringSet>) typeKey ->
                    let values =
                        newTypeDefInfo
                        |> Map.tryFind typeKey
                        |> Option.defaultValue [||]

                    match acc |> Map.tryFind typeKey with
                    | Some existing when
                        values.Length >= existing.Count
                        && (let seen = HashSet<string>(StringComparer.OrdinalIgnoreCase)
                            let mutable allInExisting = true
                            let mutable i = 0
                            while allInExisting && i < values.Length do
                                let id = values.[i].id
                                if id <> "" then
                                    if not (existing.Contains id) then
                                        allInExisting <- false
                                    else
                                        seen.Add id |> ignore
                                i <- i + 1
                            allInExisting && seen.Count = existing.Count)
                        -> acc
                    | _ ->
                        Map.add typeKey (values |> Seq.map _.id |> createStringSet) acc)
                baseTempTypeMap

        // Only touched keys need new validation arrays. Untouched arrays are shared
        // with the live lookup instead of rebuilding the whole project-wide map.
        let newTypeDefInfoForValidation =
            typeKeys
            |> List.fold
                (fun acc typeKey ->
                    let values =
                        newTypeDefInfo
                        |> Map.tryFind typeKey
                        |> Option.defaultValue [||]
                    Map.add typeKey (typeDefInfoForValidationForKey values) acc)
                lookup.typeDefInfoForValidation

        let semanticChanged =
            typeKeys
            |> List.exists (fun typeKey ->
                let oldValues = baseTypeDefInfo |> Map.tryFind typeKey |> Option.defaultValue [||]
                let newValues = newTypeDefInfo |> Map.tryFind typeKey |> Option.defaultValue [||]
                not (typeDefInfoArraysSemanticallyEqual oldValues newValues))

        logInfo $"Prepare type index: files=%d{files.Length}, typeKeys=%d{typeKeys.Length}, cacheHits=%d{preparedTypeIndexServiceCacheHits}, cacheMisses=%d{preparedTypeIndexServiceCacheMisses}, elapsed=%0.3f{float timer.ElapsedMilliseconds / 1000.0}s"

        Some
            { typeDefInfo = newTypeDefInfo
              tempTypeMap = newTempTypeMap
              typeDefInfoForValidation = newTypeDefInfoForValidation
              semanticChanged = semanticChanged
              baseTypeDefInfo = baseTypeDefInfo }

    let prepareScriptedTypesFrom
        (resourceSource: IResourceAPI<'T>)
        (files: string list)
        (typeKeys: string list)
        (additionalSemanticChanged: bool)
        : StagedScriptedTypes option =
        let timer = System.Diagnostics.Stopwatch.StartNew()
        let original = lookup
        let baseEnumDefs = original.enumDefs
        let baseConfigRulesRef = original.configRules
        let baseCoreLinks = original.allCoreLinks
        let baseOnlyScriptedEffects = original.onlyScriptedEffects
        let baseOnlyScriptedTriggers = original.onlyScriptedTriggers
        let baseScriptedVariables = original.scriptedVariables
        let baseGlobalScriptedVariableNames = original.globalScriptedVariableNames
        let resourceEpoch = ResourceManagerEager.currentResource ()
        let baseTempEnumMap = tempEnumMap
        let clone = original.ShallowClone() :?> 'L
        lookup <- clone
        // Dynamic enum/config staging has additional clone-local inputs that are
        // intentionally not retained by the ordinary type-index cache.
        clearPreparedTypeIndexServiceCache ()

        try
            refreshDynamicParameterEnumsFrom resourceSource

            match prepareTypeIndexFrom resourceSource files typeKeys with
            | None -> None
            | Some stagedIndex ->
                let scriptedVariables, globalScriptedVariableNames =
                    resourceSource.AllEntities() |> Seq.toList |> scriptedVariableContributions

                let scriptedVariablesChanged =
                    scriptedVariables <> baseScriptedVariables
                    || globalScriptedVariableNames <> baseGlobalScriptedVariableNames

                let semanticChanged =
                    additionalSemanticChanged
                    || stagedIndex.semanticChanged
                    || scriptedVariablesChanged
                    || not (enumDefsSemanticallyEqual baseEnumDefs lookup.enumDefs)

                if semanticChanged then
                    lookup.scriptedVariables <- scriptedVariables
                    lookup.globalScriptedVariableNames <- globalScriptedVariableNames

                let mutable finalTypeDefInfo = stagedIndex.typeDefInfo
                let mutable finalTempTypeMap = stagedIndex.tempTypeMap
                let mutable finalTypeDefInfoForValidation = stagedIndex.typeDefInfoForValidation

                let lookupSnapshot, services =
                    if semanticChanged then
                        lookup.typeDefInfo <- stagedIndex.typeDefInfo
                        lookup.typeDefInfoForValidation <- stagedIndex.typeDefInfoForValidation
                        // Rebuild type-derived modifiers and dynamic subtypes when actual type definitions changed
                        // so references like planet_building_<key>_build_speed_mult update incrementally too.
                        if stagedIndex.semanticChanged then
                            settings.refreshConfigAfterFirstTypesHook lookup resourceSource embeddedSettings
                            let refreshedInfo = lookup.typeDefInfo
                            if not (obj.ReferenceEquals(refreshedInfo, stagedIndex.typeDefInfo)) then
                                finalTypeDefInfo <- refreshedInfo
                                for kv in refreshedInfo do
                                    let prevOpt = stagedIndex.typeDefInfo |> Map.tryFind kv.Key
                                    let changed =
                                        match prevOpt with
                                        | Some prev -> not (obj.ReferenceEquals(prev, kv.Value))
                                        | None -> true
                                    if changed then
                                        finalTempTypeMap <-
                                            Map.add kv.Key (kv.Value |> Seq.map _.id |> createStringSet) finalTempTypeMap
                                        finalTypeDefInfoForValidation <-
                                            Map.add kv.Key (typeDefInfoForValidationForKey kv.Value) finalTypeDefInfoForValidation
                                lookup.typeDefInfoForValidation <- finalTypeDefInfoForValidation
                        // Scope inference and core links are refreshed only for a
                        // real semantic delta; no-op stages retain the live services.
                        lookup.configRules <- settings.loadConfigRulesHook baseConfigRules lookup embeddedSettings
                        restoreGeneratedLinks resourceSource
                        let rulesWrapper = rulesWrapperFor lookup.configRules
                        let loc = currentLoc ()
                        let allFiles = currentFilesFrom resourceSource
                        let ruleValidationService, infoService, completionService =
                            buildServices rulesWrapper finalTempTypeMap loc allFiles
                        Some(clone.CreateFieldSnapshot()),
                        Some(struct (box ruleValidationService, box infoService, box completionService))
                    else
                        None, None

                logInfo $"Prepare scripted types: files=%d{files.Length}, semantic=%b{semanticChanged}, elapsed=%0.3f{float timer.ElapsedMilliseconds / 1000.0}s"

                Some
                    { typeDefInfo = finalTypeDefInfo
                      tempTypeMap = finalTempTypeMap
                      typeDefInfoForValidation = finalTypeDefInfoForValidation
                      semanticChanged = semanticChanged
                      baseTypeDefInfo = stagedIndex.baseTypeDefInfo
                      baseEnumDefs = box baseEnumDefs
                      baseConfigRules = box baseConfigRulesRef
                      baseCoreLinks = box baseCoreLinks
                      baseOnlyScriptedEffects = box baseOnlyScriptedEffects
                      baseOnlyScriptedTriggers = box baseOnlyScriptedTriggers
                      baseScriptedVariables = box baseScriptedVariables
                      baseGlobalScriptedVariableNames = box baseGlobalScriptedVariableNames
                      resourceEpoch = resourceEpoch
                      newEnumDefs = box lookup.enumDefs
                      newTempEnumMap = box tempEnumMap
                      lookupSnapshot = lookupSnapshot
                      services = services }
        finally
            clearPreparedTypeIndexServiceCache ()
            lookup <- original
            tempEnumMap <- baseTempEnumMap

    let prepareTypeIndex files typeKeys = prepareTypeIndexFrom resources files typeKeys

    let prepareScriptedTypes files typeKeys additionalSemanticChanged =
        prepareScriptedTypesFrom resources files typeKeys additionalSemanticChanged

    let prepareDeletedTypeIndex files typeKeys =
        prepareTypeIndexFrom (resourcesExcluding files) files typeKeys

    let prepareDeletedScriptedTypes files typeKeys additionalSemanticChanged =
        prepareScriptedTypesFrom (resourcesExcluding files) files typeKeys additionalSemanticChanged

    let canCommitScriptedTypes (staged: StagedScriptedTypes) =
        let baseGuardsHold =
            System.Object.ReferenceEquals(lookup.typeDefInfo, staged.baseTypeDefInfo)
            && System.Object.ReferenceEquals(lookup.enumDefs, staged.baseEnumDefs)
            && System.Object.ReferenceEquals(lookup.scriptedVariables, staged.baseScriptedVariables)
            && System.Object.ReferenceEquals(lookup.globalScriptedVariableNames, staged.baseGlobalScriptedVariableNames)
            && ResourceManagerEager.currentResource () = staged.resourceEpoch

        let semanticGuardsHold =
            not staged.semanticChanged
            || (System.Object.ReferenceEquals(lookup.configRules, staged.baseConfigRules)
                && System.Object.ReferenceEquals(lookup.allCoreLinks, staged.baseCoreLinks)
                && System.Object.ReferenceEquals(lookup.onlyScriptedEffects, staged.baseOnlyScriptedEffects)
                && System.Object.ReferenceEquals(lookup.onlyScriptedTriggers, staged.baseOnlyScriptedTriggers))

        baseGuardsHold && semanticGuardsHold

    let canCommitTypeIndex (staged: StagedTypeIndex) =
        System.Object.ReferenceEquals(lookup.typeDefInfo, staged.baseTypeDefInfo)

    let commitScriptedTypes (staged: StagedScriptedTypes) =
        if not (canCommitScriptedTypes staged) then
            clearPreparedTypeIndexServiceCache ()
            None
        else
            match staged.lookupSnapshot with
            | Some snapshot -> lookup.ApplyFieldSnapshot snapshot
            | None ->
                lookup.typeDefInfo <- staged.typeDefInfo
                lookup.typeDefInfoForValidation <- staged.typeDefInfoForValidation
                lookup.enumDefs <- staged.newEnumDefs :?> Map<string, string * (string * range option) array>

            tempTypeMap <- staged.tempTypeMap
            tempEnumMap <-
                staged.newTempEnumMap :?> FrozenDictionary<string, string * PrefixOptimisedStringSet>

            if staged.semanticChanged then ResourceManagerEager.nextTypeRules () |> ignore

            Some(
                staged.services
                |> Option.map (fun struct (rules, info, completion) ->
                    rules :?> RuleValidationService,
                    info :?> InfoService,
                    completion :?> CompletionService)
            )

    let commitTypeIndex (staged: StagedTypeIndex) =
        if not (System.Object.ReferenceEquals(lookup.typeDefInfo, staged.baseTypeDefInfo)) then
            false
        else
            lookup.typeDefInfo <- staged.typeDefInfo
            tempTypeMap <- staged.tempTypeMap
            lookup.typeDefInfoForValidation <- staged.typeDefInfoForValidation
            if staged.semanticChanged then ResourceManagerEager.nextTypeRules () |> ignore
            true

    // Staged full refresh: run the heavy refreshConfig against a shallow clone and
    // call-local mutable state. The shared lookup and manager fields stay untouched
    // until CommitRefreshConfig applies the guarded snapshot.
    let prepareRefreshConfig () =
        clearPreparedTypeIndexServiceCache ()
        let baseTypeDefInfo = lookup.typeDefInfo
        let baseVarDefInfo = lookup.varDefInfo
        let baseConfigRules = lookup.configRules
        let baseProcessedLoc = lookup.proccessedLoc
        let baseLocalisationSources = localisation.LocalisationSourceIdentity
        let localisationEpoch = ResourceManagerEager.currentLocalisation ()
        let clone = lookup.ShallowClone() :?> 'L
        let (ruleValidationService,
             infoService,
             completionService,
             refreshedTempTypeMap,
             refreshedTempEnumMap,
             refreshedRulesDataGenerated) =
            refreshConfigFor clone tempTypeMap tempEnumMap rulesDataGenerated

        // Processed-localisation commands resolve against the indexes rebuilt on the
        // clone (event targets, scripted loc, variables). Prepare the candidate now so
        // the write-locked commit only publishes it, and fold it into the field
        // snapshot so the apply is a single guarded swap.
        let processedLocCandidate = localisation.PrepareProcessedLocalisationCommands(clone)
        clone.proccessedLoc <- processedLocCandidate

        Some
            { lookupSnapshot = clone.CreateFieldSnapshot()
              baseTypeDefInfo = box baseTypeDefInfo
              baseVarDefInfo = box baseVarDefInfo
              baseConfigRules = box baseConfigRules
              newTempTypeMap = box refreshedTempTypeMap
              newTempEnumMap = box refreshedTempEnumMap
              newRulesDataGenerated = refreshedRulesDataGenerated
              ruleService = box ruleValidationService
              infoService = box infoService
              completionService = box completionService
              processedLocCandidate = box processedLocCandidate
              baseProcessedLoc = box baseProcessedLoc
              baseLocalisationSources = baseLocalisationSources
              localisationEpoch = localisationEpoch }

    let prepareConfigRules (rulesSettings: RulesSettings) =
        clearPreparedTypeIndexServiceCache ()
        let baseRules = baseConfigRules
        let detachedLookup = lookup.ShallowClone() :?> 'L
        let detachedManager =
            RulesManager<'T, 'L>(
                resources, detachedLookup, settings, localisation, embeddedSettings, languages, debugMode)
        detachedManager.LoadBaseConfig rulesSettings
        detachedManager.PrepareRefreshConfig()
        |> Option.map (fun refresh ->
            { refresh =
                { refresh with
                    baseTypeDefInfo = box lookup.typeDefInfo
                    baseVarDefInfo = box lookup.varDefInfo
                    baseConfigRules = box lookup.configRules }
              baseRules = box baseRules
              newBaseRules = box detachedManager.BaseConfigRules })

    let commitRefreshConfig (staged: StagedCacheRefresh) =
        clearPreparedTypeIndexServiceCache ()
        let lookupGuardsHold =
            System.Object.ReferenceEquals(lookup.typeDefInfo, staged.baseTypeDefInfo)
            && System.Object.ReferenceEquals(lookup.varDefInfo, staged.baseVarDefInfo)
            && System.Object.ReferenceEquals(lookup.configRules, staged.baseConfigRules)

        // The processed-localisation candidate was resolved against the staged clone's
        // indexes and the localisation sources observed at prepare. Publishing it after
        // a localisation edit would resurrect stale command diagnostics, so the live
        // processed entries, the parsed-source identity, and the localisation epoch
        // must all still match prepare.
        let localisationGuardsHold =
            System.Object.ReferenceEquals(lookup.proccessedLoc, staged.baseProcessedLoc)
            && System.Object.ReferenceEquals(localisation.LocalisationSourceIdentity, staged.baseLocalisationSources)
            && ResourceManagerEager.currentLocalisation () = staged.localisationEpoch

        if not (lookupGuardsHold && localisationGuardsHold) then
            None
        else
            lookup.ApplyFieldSnapshot(staged.lookupSnapshot)
            tempTypeMap <- staged.newTempTypeMap :?> Map<string, PrefixOptimisedStringSet>

            tempEnumMap <-
                staged.newTempEnumMap :?> FrozenDictionary<string, string * PrefixOptimisedStringSet>

            rulesDataGenerated <- staged.newRulesDataGenerated

            // Publish the prepared candidate and commit its reverse reference index.
            // The delta journal is deliberately not cleared or acknowledged here.
            localisation.CommitProcessedLocalisationCommands(
                staged.processedLocCandidate :?> (Lang * Collections.Map<string, LocEntry>) list
            )

            ResourceManagerEager.nextTypeRules () |> ignore

            Some(
                staged.ruleService :?> RuleValidationService,
                staged.infoService :?> InfoService,
                staged.completionService :?> CompletionService
            )

    /// Build request-local rule services against detached entities. The temporary
    /// resource API replaces live entities with the overlay as one immutable snapshot;
    /// neither the live lookup nor resource maps are installed or mutated.
    member _.PrepareOverlayValidationService(
        overlayEntities: struct (Entity * Lazy<'T>) list,
        overlayResourceInputs: Resource list,
        buildLocalisation: IResourceAPI<'T> -> 'L -> LocalisationManager<'T>) =
        let overlayByPath =
            overlayEntities
            |> Seq.map (fun (struct (entity, _) as pair) -> normaliseFilePath entity.filepath, pair)
            |> Map.ofSeq

        let allEntities =
            resources.AllEntities()
            |> Seq.filter (fun struct (entity, _) -> not (overlayByPath.ContainsKey(normaliseFilePath entity.filepath)))
            |> Seq.append overlayEntities
            |> Seq.toArray

        let resourcePath = function
            | EntityResource(_, entity) -> normaliseFilePath entity.filepath
            | FileResource(_, file) -> normaliseFilePath file.filepath
            | FileWithContentResource(_, file) -> normaliseFilePath file.filepath
        let overlayResourcePaths = overlayResourceInputs |> Seq.map resourcePath |> Set.ofSeq
        let allResources = resources.GetResources() |> List.filter (resourcePath >> overlayResourcePaths.Contains >> not) |> fun live -> live @ overlayResourceInputs

        let overlayFiles =
            seq {
                yield! resources.GetFileNames()
                yield! overlayEntities |> Seq.map (fun struct (entity, _) -> entity.filepath)
            }
            |> Seq.distinct
            |> Seq.toArray

        let readOnly () = invalidOp "Detached overlay resources are read-only"
        let overlayResources =
            { new IResourceAPI<'T> with
                member _.UpdateFiles = fun _ -> readOnly ()
                member _.UpdateFile = fun _ -> readOnly ()
                member _.RemoveFile = fun _ -> readOnly ()
                member _.PrepareRemoveFiles _ = readOnly ()
                member _.CommitRemoveFiles _ = readOnly ()
                member _.GetResources = fun () -> allResources
                member _.ValidatableFiles = fun () -> resources.ValidatableFiles()
                member _.AllEntities = fun () -> allEntities :> seq<_>
                member _.ValidatableEntities = fun () -> allEntities |> Array.toList
                member _.ForceRecompute() = readOnly ()
                member _.ForceDynamicParameterData(_, _) = readOnly ()
                member _.ForceDynamicParameterDataForFiles _ = readOnly ()
                // The refresh below forces request data where it consumes it. Do not
                // prewarm live Lazy values from this detached request.
                member _.ForceRulesDataGenerate() = ()
                member _.GetInlineScriptCallers scriptName =
                    let normalized = scriptName.Replace('\\', '/').Trim().TrimStart('/').ToLowerInvariant()
                    let overlayCallers =
                        overlayEntities
                        |> List.choose (fun struct (entity, _) ->
                            let rec hasCall (node: Node) =
                                (node.Leaves |> Seq.exists (fun leaf -> leaf.Key.Equals("inline_script", StringComparison.OrdinalIgnoreCase) && leaf.ValueText.Replace('\\', '/').Trim().TrimStart('/').ToLowerInvariant() = normalized))
                                || (node.Nodes |> Seq.exists hasCall)
                            if hasCall entity.rawEntity then Some entity.filepath else None)
                    List.append overlayCallers (resources.GetInlineScriptCallers scriptName) |> List.distinct
                member _.RefreshInlineScriptCallers _ = readOnly ()
                member _.PrepareInlineScriptCallers _ = readOnly ()
                member _.CommitInlineScriptCallers _ = readOnly ()
                member _.GetFileNames = fun () -> overlayFiles :> seq<_>
                member _.GetEntityByFilePath path = overlayByPath |> Map.tryFind (normaliseFilePath path)
                                                    |> Option.orElseWith (fun () -> resources.GetEntityByFilePath path) }

        let detachedLookup = lookup.ShallowClone() :?> 'L
        let detachedLocalisation = buildLocalisation overlayResources detachedLookup
        detachedLocalisation.UpdateAllLocalisation()
        let detachedManager: RulesManager<'T, 'L> =
            RulesManager<'T, 'L>(
                overlayResources, detachedLookup, settings, detachedLocalisation, embeddedSettings, languages, debugMode)

        settings.rulesSettings |> Option.iter (fun (rulesSettings: RulesSettings) -> detachedManager.LoadBaseConfig(rulesSettings))
        match detachedManager.PrepareRefreshConfig() with
        | Some(staged: StagedCacheRefresh) ->
            detachedLookup.ApplyFieldSnapshot staged.lookupSnapshot
            // The staged snapshot may not carry a freshly computed validation index;
            // rebuild it so overlay entities participate in global checks.
            detachedLookup.typeDefInfoForValidation <- typeDefInfoForValidationFrom detachedLookup.typeDefInfo
            // Scripted definitions are ordinary types in the staged index. Add
            // request-local effect/trigger links before rebuilding the final rule service.
            let linksFor typeName effectType =
                detachedLookup.typeDefInfo
                |> Map.tryFind typeName
                |> Option.defaultValue [||]
                |> Array.map (fun info ->
                    ScriptedEffect(
                        CWTools.Utilities.StringResource.stringManager.InternIdentifierToken info.id,
                        settings.allScopes, effectType, "", [], [], [], [])
                    :> Effect)
                |> Array.toList
            let scriptedEffects = linksFor "scripted_effect" EffectType.Effect
            let scriptedTriggers = linksFor "scripted_trigger" EffectType.Trigger
            detachedLookup.onlyScriptedEffects <- scriptedEffects
            detachedLookup.onlyScriptedTriggers <- scriptedTriggers
            detachedLookup.allCoreLinks <-
                detachedLookup.allCoreLinks
                |> List.filter (fun link ->
                    not (detachedLookup.onlyScriptedEffects |> List.exists (fun candidate -> candidate.Name = link.Name))
                    && not (detachedLookup.onlyScriptedTriggers |> List.exists (fun candidate -> candidate.Name = link.Name)))
                |> fun core -> core @ scriptedEffects @ scriptedTriggers
            // Reload the unexpanded source rules so scripted type placeholders are
            // expanded from this request's definitions rather than the live catalog.
            settings.rulesSettings
            |> Option.iter (fun rulesSettings -> detachedManager.LoadBaseConfig rulesSettings)
            detachedLookup.configRules <-
                settings.loadConfigRulesHook detachedLookup.configRules detachedLookup embeddedSettings
            { ruleService = detachedManager.BuildValidationServiceForCurrentLookup()
              infoService = staged.infoService :?> InfoService
              resources = overlayResources
              lookup = detachedLookup
              localisation = detachedLocalisation }
        | None -> invalidOp "Unable to prepare detached overlay rules"

    member _.BuildValidationServiceForCurrentLookup() =
        let typeMap = typeMapFromTypeDefInfo tempTypeMap lookup.typeDefInfo
        let rulesWrapper = rulesWrapperFor lookup.configRules
        let rules, _, _ = buildServices rulesWrapper typeMap (currentLoc ()) (currentFiles ())
        rules

    member internal _.PreparedTypeIndexServiceCacheStats() =
        lock preparedTypeIndexServiceCacheLock (fun () ->
            preparedTypeIndexServiceCache.IsSome,
            preparedTypeIndexServiceCacheHits,
            preparedTypeIndexServiceCacheMisses)

    /// Aggregate hit/miss counters for the reference-keyed service input caches
    /// (rules wrapper, frozen type map, var map, alias key map).
    member internal _.ServiceInputCacheStats() =
        lock serviceInputCacheLock (fun () -> serviceInputCacheHits, serviceInputCacheMisses)

    member _.LoadBaseConfig(rulesSettings) = loadBaseConfig rulesSettings
    member internal _.BaseConfigRules = baseConfigRules
    member _.PrepareConfigRules(rulesSettings) = prepareConfigRules rulesSettings
    member _.CommitConfigRules(staged: StagedRulesReplacement) =
        if not (Object.ReferenceEquals(baseConfigRules, staged.baseRules)) then None
        else
            match commitRefreshConfig staged.refresh with
            | Some services ->
                baseConfigRules <- staged.newBaseRules :?> RootRule array
                Some services
            | None -> None
    member _.RefreshConfig() =
        let result = refreshConfig ()
        ResourceManagerEager.nextTypeRules () |> ignore
        result
    member _.PrepareRefreshConfig() = prepareRefreshConfig ()
    member _.CommitRefreshConfig(staged) = commitRefreshConfig staged
    member _.RefreshScriptedTypes(files, typeKeys) = refreshScriptedTypes files typeKeys
    member _.PrepareTypeIndex(files, typeKeys) = prepareTypeIndex files typeKeys
    member _.PrepareDeletedTypeIndex(files, typeKeys) = prepareDeletedTypeIndex files typeKeys
    member _.PrepareDeletedScriptedTypes(files, typeKeys, additionalSemanticChanged) =
        prepareDeletedScriptedTypes files typeKeys additionalSemanticChanged
    member _.CommitTypeIndex(staged) = commitTypeIndex staged
    member _.PrepareScriptedTypes(files, typeKeys, additionalSemanticChanged) =
        prepareScriptedTypes files typeKeys additionalSemanticChanged
    member _.CommitScriptedTypes(staged) = commitScriptedTypes staged
    member _.CanCommitTypeIndex(staged) = canCommitTypeIndex staged
    member _.CanCommitScriptedTypes(staged) = canCommitScriptedTypes staged
