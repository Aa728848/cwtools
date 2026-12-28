namespace CWTools.Games

open System
open System.Linq

open CWTools.Common
// open CWTools.Process.STLScopes
open Files
open System.Text
open CWTools.Utilities.Utils
open CWTools.Utilities.Position
open System.IO
open System.Collections.Generic
open CWTools.Rules
open CWTools.Validation



type ValidationSettings =
    { langs: Lang array
      validateVanilla: bool
      experimental: bool }

type internal LazyRefreshStats =
    { beforeCreated: int
      afterRefreshCreated: int
      afterRecomputeCreated: int
      newlyCreated: int
      total: int }

type private StagedValidationManagers<'T when 'T :> ComputedData> =
    { baseline: ValidationManager<'T>
      candidate: ValidationManager<'T> }

type GameSettings<'L> =
    { rootDirectories: WorkspaceDirectoryInput array
      embedded: EmbeddedSettings
      validation: ValidationSettings
      rules: RulesSettings option
      scriptFolders: string array option
      excludeGlobPatterns: string array option
      modFilter: string option
      initialLookup: 'L
      maxFileSize: int option
      enableInlineScripts: bool }

type EmbeddedSetupSettings =
    | FromConfig of embeddedFiles: (string * string) list * cachedResourceData: (Resource * Entity) list
    | Metadata of cachedRuleMetadata: CachedRuleMetadata
    | ManualSettings of EmbeddedSettings

type StopPoint =
    | GameCtor
    | GameInitLoad
    | GameAfterInit
    | GameInitialConfigRules
    | Full

type DebugSettings =
    { EarlyStop: StopPoint }

    static member Default = { EarlyStop = Full }

type GameSetupSettings<'L> =
    { rootDirectories: WorkspaceDirectoryInput array
      embedded: EmbeddedSetupSettings
      validation: ValidationSettings
      rules: RulesSettings option
      scriptFolders: string array option
      excludeGlobPatterns: string array option
      modFilter: string option
      maxFileSize: int option
      debugSettings: DebugSettings
      vanillaPath: string option }

[<Sealed>]
type GameObject<'T, 'L when 'T :> ComputedData and 'L :> Lookup>
    (
        settings: GameSettings<'L>,
        game,
        scriptFolders,
        computeFunction,
        computeUpdateFunction,
        localisationService,
        locFunctions,
        defaultContext,
        noneContext,
        encoding: Encoding,
        fallbackencoding: Encoding,
        validationSettings,
        globalLocalisation: GameObject<'T, 'L> -> CWError list,
        afterUpdateFile: GameObject<'T, 'L> -> string -> unit,
        localisationExtension: string,
        ruleManagerSettings: RuleManagerSettings<'T, 'L>,
        debugSettings: DebugSettings
    ) as this =
    let scriptFolders = settings.scriptFolders |> Option.defaultValue scriptFolders
    let excludeGlobPatterns = settings.excludeGlobPatterns |> Option.defaultValue [||]

    let embeddedDir =
        settings.embedded.cachedResourceData
        |> List.tryHead
        |> Option.map (fun (r, e) -> e.filepath.Replace("\\", "/").TrimStart('.').Replace(e.logicalpath, ""))

    let fileManager =
        FileManager(
            settings.rootDirectories,
            embeddedDir,
            scriptFolders,
            game,
            encoding,
            excludeGlobPatterns,
            settings.maxFileSize |> Option.defaultValue 2,
            fallbackencoding
        )
    // let computeEU4Data (e : Entity) = EU4ComputedData()
    // let mutable infoService : InfoService<_> option = None
    // let mutable completionService : CompletionService<_> option = None
    let mutable ruleValidationService: RuleValidationService option = None
    let mutable infoService: InfoService option = None

    let computeEntityData = computeFunction (fun () -> this.InfoService)

    let resourceManager =
        ResourceManager<'T>(
            computeEntityData,
            computeUpdateFunction (fun () -> this.InfoService),
            encoding,
            fallbackencoding,
            settings.enableInlineScripts
        )

    let validatableFiles () = this.Resources.ValidatableFiles
    let lookup = settings.initialLookup

    let localisationManager =
        LocalisationManager<'T>(
            resourceManager.Api,
            localisationService,
            settings.validation.langs,
            lookup,
            locFunctions >> fst,
            localisationExtension
        )

    let debugMode =
        settings.rules |> Option.map (fun r -> r.debugMode) |> Option.defaultValue false

    let addEmbeddedLoc langs =
        CachedRuleMetadata.MergeEmbeddedLoc settings.embedded.cachedRuleMetadata langs

    let validationServices () =
        { resources = resourceManager.Api
          lookup = lookup
          ruleValidationService = ruleValidationService
          infoService = infoService
          localisationKeys =
            (fun _ -> addEmbeddedLoc settings.validation.langs (localisationManager.LocalisationKeys()))
          fileManager = fileManager }

    let createValidationManager errorCache =
        ValidationManager(
            validationSettings,
            validationServices (),
            locFunctions >> snd,
            defaultContext,
            (if debugMode then noneContext else defaultContext),
            errorCache
        )

    let mutable validationManager: ValidationManager<'T> =
        createValidationManager (ErrorCache())

    let rulesManager =
        RulesManager<'T, 'L>(
            resourceManager.Api,
            lookup,
            ruleManagerSettings,
            localisationManager,
            settings.embedded,
            settings.validation.langs,
            debugMode
        )
    let errorCache = System.Collections.Concurrent.ConcurrentDictionary<string, CWError list>()
    let mutable incrementalLocalisationValidationCount = 0
    let mutable localisationPublicationState =
        { generation = 0L
          localErrors = Map.empty
          globalErrors = Map.empty
          flattenedLocalErrors = []
          flattenedGlobalErrors = [] }

    let readLocalisationPublicationState () =
        System.Threading.Volatile.Read(&localisationPublicationState)

    let errorsByPath (errors: CWError seq) : Map<string, CWError array> =
        errors
        |> Seq.groupBy (fun error -> error.range.FileName)
        |> Seq.map (fun (path, values) -> path, values |> Seq.toArray)
        |> Map.ofSeq

    let replacePublicationErrors
        (files: Set<string>)
        (replacements: CWError array)
        (existing: Map<string, CWError array>)
        =
        let retained = existing |> Map.filter (fun path _ -> not (files.Contains path))
        errorsByPath replacements |> Map.fold (fun state path errors -> Map.add path errors state) retained

    let flattenPublicationErrors (errors: Map<string, CWError array>) : CWError list =
        errors |> Map.toSeq |> Seq.collect snd |> Seq.toList

    let createLocalisationPublicationState generation localErrors globalErrors =
        { generation = generation
          localErrors = localErrors
          globalErrors = globalErrors
          flattenedLocalErrors = flattenPublicationErrors localErrors
          flattenedGlobalErrors = flattenPublicationErrors globalErrors }

    do
        localisationManager.SetPublishedErrorsProvider(fun () ->
            let state = readLocalisationPublicationState ()
            if state.generation = 0L then None, None
            else Some state.flattenedLocalErrors, Some state.flattenedGlobalErrors)

    let readTextWithDeclaredEncoding filepath =
        let strictPrimary =
            Encoding.GetEncoding(
                encoding.CodePage,
                EncoderFallback.ExceptionFallback,
                DecoderFallback.ExceptionFallback
            )

        try
            File.ReadAllText(filepath, strictPrimary)
        with :? DecoderFallbackException ->
            File.ReadAllText(filepath, fallbackencoding)

    let normaliseIncrementalPath path =
        let resolved = safeGetFullPath path
        if OperatingSystem.IsWindows() then resolved.ToLowerInvariant() else resolved

    let incrementalTypeKeysForFiles (files: string list) =
        let fileSet = files |> List.map normaliseIncrementalPath |> Set.ofList

        let indexedTypeKeys =
            lookup.typeDefInfo
            |> Map.toSeq
            |> Seq.choose (fun (typeKey, infos) ->
                if
                    infos
                    |> Array.exists (TypeDefinitionSource.isInFiles normaliseIncrementalPath fileSet)
                then
                    Some typeKey
                else
                    None)

        let currentTypeKeys =
            files
            |> Seq.choose resourceManager.Api.GetEntityByFilePath
            |> Seq.collect (fun struct (entity, _) ->
                lookup.typeDefs
                |> Seq.choose (fun definition ->
                    if
                        CSharpHelpers.FieldValidatorsHelper.CheckPathDir(
                            definition.pathOptions,
                            entity.logicalpath
                        )
                    then
                        Some definition.name
                    else
                        None))

        Seq.append indexedTypeKeys currentTypeKeys
        |> Seq.distinct
        |> Seq.toList

    let semanticSignatureForFile (filepath: string) =
        match resourceManager.Api.GetEntityByFilePath filepath, infoService with
        | Some struct (entity, _), Some info ->
            let logicalPath = entity.logicalpath.Replace('\\', '/').ToLowerInvariant()
            let localSignature = info.GetSemanticSignature entity

            let parameterSignature =
                seq {
                    if
                        logicalPath.Contains("common/scripted_effects/")
                        || logicalPath.Contains("common/scripted_triggers/")
                    then
                        yield!
                            Compute.EU4.getScriptedEffectParamsEntity entity
                            |> Seq.map (fun (parameter: string) -> "parameter|effect|" + parameter)

                    if
                        logicalPath.Contains("common/script_values/")
                        || logicalPath.Contains("common/scripted_values/")
                    then
                        yield!
                            Compute.Jomini.getScriptValueParamsEntity entity
                            |> Seq.map (fun (parameter: string) -> "parameter|value|" + parameter)
                }

            Seq.append localSignature parameterSignature
            |> Seq.distinct
            |> Seq.sort
            |> Seq.toArray
            |> Some
        | Some struct (entity, _), None ->
            let logicalPath = entity.logicalpath.Replace('\\', '/').ToLowerInvariant()
            seq {
                if
                    logicalPath.Contains("common/scripted_effects/")
                    || logicalPath.Contains("common/scripted_triggers/")
                then
                    yield!
                        Compute.EU4.getScriptedEffectParamsEntity entity
                        |> Seq.map (fun (parameter: string) -> "parameter|effect|" + parameter)

                if
                    logicalPath.Contains("common/script_values/")
                    || logicalPath.Contains("common/scripted_values/")
                then
                    yield!
                        Compute.Jomini.getScriptValueParamsEntity entity
                        |> Seq.map (fun (parameter: string) -> "parameter|value|" + parameter)
            }
            |> Seq.distinct
            |> Seq.sort
            |> Seq.toArray
            |> Some
        | None, _ -> None

    let validateIncrementalLocalisationFiles
        (changedKeys: string array)
        (initialFiles: seq<string>)
        =
        let pathComparer =
            if OperatingSystem.IsWindows() then
                StringComparer.OrdinalIgnoreCase
            else
                StringComparer.Ordinal

        let affectedFiles = HashSet<string>(pathComparer)
        affectedFiles.UnionWith initialFiles

        if changedKeys.Length > 0 then
            affectedFiles.UnionWith(validationManager.LocalisationFilesForKeys changedKeys)
            affectedFiles.UnionWith(validationManager.GlobalLocalisationFilesForKeys changedKeys)

        let affectedFileSet = affectedFiles |> Set.ofSeq
        let onlyAffected (errors: CWError list) =
            errors
            |> List.filter (fun error -> affectedFileSet.Contains error.range.FileName)

        let localErrors =
            validationManager.ValidateLocalisationFiles affectedFileSet
            |> onlyAffected

        let cachedRuleErrors =
            validationManager.CachedRuleLocalisationErrorsForFiles affectedFileSet
            |> onlyAffected

        let globalErrors = globalLocalisation this |> onlyAffected
        // Detached incremental validation must not publish localisation error-cache replacements.
        // A future Phase 3 stage may carry and atomically swap those caches at commit.
        { affectedFiles = affectedFiles |> Seq.sortWith (fun left right -> pathComparer.Compare(left, right)) |> Seq.toArray
          errors = cachedRuleErrors @ localErrors @ globalErrors
          localisationErrorReplacements = localErrors |> List.toArray
          globalLocalisationErrorReplacements = globalErrors |> List.toArray }

    let updateFile (shallow: bool) filepath (fileText: string option) =
        log $"updateFile %s{filepath}"
        LanguageFeatures.removeScriptedEffectParamMapCache filepath
        let timer = System.Diagnostics.Stopwatch()
        timer.Start()

        let res =
            match filepath with
            | x when x.EndsWith(localisationExtension, StringComparison.OrdinalIgnoreCase) ->
                let file = fileText |> Option.defaultWith (fun () -> readTextWithDeclaredEncoding filepath)

                let resourceInput =
                    LanguageFeatures.makeFileWithContentResourceInput fileManager filepath file

                let resource, _ = this.Resources.UpdateFile(resourceInput)

                match resource with
                | FileWithContentResource(_, r) -> this.LocalisationManager.UpdateLocalisationFile r
                | _ -> logWarning (sprintf "Localisation file failed to parse %s" filepath)

                ResourceManagerEager.nextLocalisation () |> ignore
                []
            | x when PdxShaderFeatures.isShaderFile x ->
                let file =
                    fileText |> Option.defaultWith (fun () -> readTextWithDeclaredEncoding filepath)

                let resource =
                    LanguageFeatures.makeFileWithContentResourceInput fileManager filepath file

                this.Resources.UpdateFile resource |> ignore
                PdxShaderFeatures.validate this.Resources filepath file
            | _ ->
                let file =
                    fileText |> Option.defaultWith (fun () -> readTextWithDeclaredEncoding filepath)

                let resource = LanguageFeatures.makeEntityResourceInput fileManager filepath file
                let newEntities = [ this.Resources.UpdateFile resource ] |> List.choose snd
                afterUpdateFile this filepath
                validationManager.InvalidateInteractive newEntities
                validationManager.MarkScriptedParamsDirty [ filepath ]

                match shallow with
                | true ->
                    let shallowres, _ = validationManager.ValidateLocal(newEntities)
                    let shallowres = shallowres @ (validationManager.ValidateLocalisation newEntities)
                    let deep = match errorCache.TryGetValue(filepath) with true, v -> v | _ -> []
                    shallowres @ deep
                | false ->
                    let shallowres, deepres = validationManager.ValidateLocal(newEntities)
                    let shallowres = shallowres @ (validationManager.ValidateLocalisation newEntities)
                    errorCache.[filepath] <- deepres
                    shallowres @ deepres

        log $"Update file Time: %i{timer.ElapsedMilliseconds}"
        res

    /// Parse an editor update without mutating the live resource maps.
    let prepareUpdateFileInteractive filepath (fileText: string option) =
        let fullPath = Path.GetFullPath filepath
        let kind, file, resourceInput =
            match fullPath with
            | x when x.EndsWith(localisationExtension, StringComparison.OrdinalIgnoreCase) ->
                let file = fileText |> Option.defaultWith (fun () -> readTextWithDeclaredEncoding fullPath)
                LocalisationFile,
                file,
                LanguageFeatures.makeFileWithContentResourceInput fileManager fullPath file
            | x when PdxShaderFeatures.isShaderFile x ->
                let file = fileText |> Option.defaultWith (fun () -> readTextWithDeclaredEncoding fullPath)
                ShaderFile,
                file,
                LanguageFeatures.makeFileWithContentResourceInput fileManager fullPath file
            | _ ->
                let file = fileText |> Option.defaultWith (fun () -> readTextWithDeclaredEncoding fullPath)
                EntityFile,
                file,
                LanguageFeatures.makeEntityResourceInput fileManager fullPath file

        { filepath = fullPath
          fileText = file
          kind = kind
          resourceUpdate = resourceManager.PrepareFile resourceInput }

    /// Install a prepared editor resource. Parsing and rule validation are not
    /// part of this mutation phase, keeping the caller's write lock short.
    let commitUpdateFileInteractive (staged: StagedFileUpdate) =
        LanguageFeatures.removeScriptedEffectParamMapCache staged.filepath
        let resource, entity = resourceManager.CommitPreparedFile staged.resourceUpdate

        match staged.kind with
        | LocalisationFile ->
            match resource with
            | FileWithContentResource(_, r) -> this.LocalisationManager.UpdateLocalisationFile r
            | _ -> logWarning (sprintf "Localisation file failed to parse %s" staged.filepath)
            ResourceManagerEager.nextLocalisation () |> ignore
        | ShaderFile -> ()
        | EntityFile ->
            afterUpdateFile this staged.filepath
            entity
            |> Option.iter (fun current -> validationManager.InvalidateInteractive [ current ])
            validationManager.MarkScriptedParamsDirty [ staged.filepath ]

        true

    let stagedEntity (staged: StagedFileUpdate) =
        staged.resourceUpdate.parsedEntity
        |> Option.map (fun entity ->
            let data =
                System.Lazy<_>((fun () -> computeEntityData entity), System.Threading.LazyThreadSafetyMode.PublicationOnly)
            struct (entity, data))

    /// Validate a prepared editor resource without committing it to the live
    /// resource map or updating cross-file/deep-validation caches.
    let validateFileInteractive (staged: StagedFileUpdate) =
        match staged.kind with
        | LocalisationFile -> []
        | ShaderFile -> PdxShaderFeatures.validate this.Resources staged.filepath staged.fileText
        | EntityFile ->
            match stagedEntity staged with
            | Some entity -> validationManager.ValidateInteractiveDetached [ entity ]
            | None -> []

    let validateOverlayFile filepath fileText =
        let staged = prepareUpdateFileInteractive filepath (Some fileText)
        match staged.kind with
        | LocalisationFile -> []
        | ShaderFile -> PdxShaderFeatures.validate this.Resources staged.filepath staged.fileText
        | EntityFile ->
            match stagedEntity staged with
            | Some entity -> validationManager.ValidateInteractiveDetachedPure [ entity ]
            | None -> []

    let validateOverlayFilesCancellable (files: (string * string) list) (shouldCancel: unit -> bool) =
        if shouldCancel () then
            None
        else
            let stagedFiles =
                files
                |> List.distinctBy (fst >> normaliseIncrementalPath)
                |> List.map (fun (filepath, text) -> prepareUpdateFileInteractive filepath (Some text))

            if shouldCancel () then
                None
            else
                let entities = stagedFiles |> List.choose stagedEntity
                let stagedResources = stagedFiles |> List.map (fun staged -> staged.resourceUpdate.parsedResource)
                let entityFiles =
                    entities
                    |> Seq.map (fun struct (entity, _) -> normaliseIncrementalPath entity.filepath)
                    |> Set.ofSeq

                let shaderErrors =
                    stagedFiles
                    |> List.collect (fun staged ->
                        match staged.kind with
                        | ShaderFile -> PdxShaderFeatures.validate this.Resources staged.filepath staged.fileText
                        | _ -> [])

                if shouldCancel () then
                    None
                elif entities.IsEmpty && (stagedFiles |> List.forall (fun staged -> staged.kind <> LocalisationFile)) then
                    Some shaderErrors
                else
                    let buildLocalisation (overlayResources: IResourceAPI<'T>) (detachedLookup: 'L) =
                        LocalisationManager<'T>(
                            overlayResources, localisationService, settings.validation.langs,
                            detachedLookup, locFunctions >> fst, localisationExtension)
                    let overlay = rulesManager.PrepareOverlayValidationService(entities, stagedResources, buildLocalisation)
                    if shouldCancel () then
                        None
                    else
                        let mutable cancelled = false
                        let errors =
                            entities
                            |> List.collect (fun struct (entity, _) ->
                                match overlay.ruleService.RuleValidateEntityCancellable(entity, shouldCancel) with
                                | None ->
                                    cancelled <- true
                                    []
                                | Some result ->
                                    match result with
                                    | Invalid(_, diagnostics) ->
                                        diagnostics
                                        |> List.filter (fun error ->
                                            entityFiles.Contains(normaliseIncrementalPath error.range.FileName))
                                    | _ -> [])

                        if cancelled || shouldCancel () then
                            None
                        elif entities.IsEmpty then
                            Some shaderErrors
                        else
                            // Request-local global/reference validation: the detached
                            // ValidationManager sees the overlay resource snapshot,
                            // detached lookup, detached localisation keys, and a fresh
                            // ErrorCache; nothing writes live validation state.
                            let globalServices: ValidationManagerServices<'T> =
                                { resources = overlay.resources
                                  lookup = overlay.lookup
                                  ruleValidationService = Some overlay.ruleService
                                  infoService = Some overlay.infoService
                                  localisationKeys = (fun () -> overlay.localisation.LocalisationKeys())
                                  fileManager = fileManager }
                            let detachedValidation =
                                ValidationManager<'T>(
                                    validationSettings, globalServices, locFunctions >> snd,
                                    defaultContext,
                                    (if debugMode then noneContext else defaultContext),
                                    ErrorCache())
                            match detachedValidation.ValidateCancellable(true, entities, shouldCancel) with
                            | None -> None
                            | Some(shallowErrors, deepErrors) ->
                                let typeLocalisationErrors =
                                    if shouldCancel () then []
                                    else
                                        match detachedValidation.ValidateGlobalLocalisation() with
                                        | Invalid(_, es) -> es
                                        | _ -> []
                                if shouldCancel () then
                                    None
                                else
                                    let globalErrors = shallowErrors @ deepErrors @ typeLocalisationErrors
                                    let globalErrors =
                                        globalErrors
                                        |> List.filter (fun error ->
                                            entityFiles.Contains(normaliseIncrementalPath error.range.FileName))
                                    Some(shaderErrors @ errors @ globalErrors)

    let validateFileInteractiveCancellable (staged: StagedFileUpdate) (shouldCancel: unit -> bool) =
        if shouldCancel () then
            None
        else
            match staged.kind with
            | LocalisationFile -> Some []
            | ShaderFile ->
                let result = PdxShaderFeatures.validate this.Resources staged.filepath staged.fileText
                if shouldCancel () then None else Some result
            | EntityFile ->
                match stagedEntity staged with
                | Some entity -> validationManager.ValidateInteractiveDetachedCancellable([ entity ], shouldCancel)
                | None -> Some []

    /// Compatibility wrapper for callers that do not split prepare/commit/validate.
    let updateFileInteractive filepath (fileText: string option) =
        log $"updateFileInteractive %s{filepath}"
        let timer = System.Diagnostics.Stopwatch.StartNew()
        let staged = prepareUpdateFileInteractive filepath fileText
        commitUpdateFileInteractive staged |> ignore
        let res = validateFileInteractive staged
        log $"Interactive update file time: %i{timer.ElapsedMilliseconds}"
        res

    let normaliseComparableFilePath = normaliseFilePath

    /// Resolves entities for one request. The first path that is not stored verbatim builds
    /// a normalized index, so a batch of unknown paths does not rescan every entity.
    let entityByFilePathResolver () =
        let normalisedEntities =
            lazy
                (let entities = Dictionary<string, struct (Entity * Lazy<'T>)>()

                 for struct (entity, data) in resourceManager.Api.AllEntities() do
                     entities.TryAdd(normaliseComparableFilePath entity.filepath, struct (entity, data)) |> ignore

                 entities)

        fun filepath ->
            match resourceManager.Api.GetEntityByFilePath filepath with
            | Some entity -> Some entity
            | None ->
                match normalisedEntities.Value.TryGetValue(normaliseComparableFilePath filepath) with
                | true, entity -> Some entity
                | false, _ -> None

    let validateFile (shallow: bool) filepath =
        log $"validateFile %s{filepath}"
        let timer = System.Diagnostics.Stopwatch.StartNew()
        let res =
            match entityByFilePathResolver () filepath with
            | None -> []
            | Some entity ->
                match shallow with
                | true ->
                    let shallowres, _ = validationManager.ValidateLocal([ entity ])
                    let shallowres = shallowres @ (validationManager.ValidateLocalisation [ entity ])
                    let deep = match errorCache.TryGetValue(filepath) with true, v -> v | _ -> []
                    shallowres @ deep
                | false ->
                    let shallowres, deepres = validationManager.ValidateLocal([ entity ])
                    let shallowres = shallowres @ (validationManager.ValidateLocalisation [ entity ])
                    errorCache.[filepath] <- deepres
                    shallowres @ deepres

        log $"Validate file Time: %i{timer.ElapsedMilliseconds}"
        res

    let validateFileCancellable (shallow: bool) filepath (shouldCancel: unit -> bool) =
        log $"validateFileCancellable %s{filepath}"
        let timer = System.Diagnostics.Stopwatch.StartNew()
        let result =
            if shouldCancel () then
                None
            else
                match entityByFilePathResolver () filepath with
                | None -> Some []
                | Some entity ->
                    match validationManager.ValidateLocalCancellable([ entity ], shouldCancel) with
                    | None -> None
                    | Some(shallowres, deepres) ->
                        if shouldCancel () then
                            None
                        else
                            let localisationErrors = validationManager.ValidateLocalisation [ entity ]
                            if shouldCancel () then
                                None
                            else
                                let shallowres = shallowres @ localisationErrors
                                if shallow then
                                    let deep = match errorCache.TryGetValue(filepath) with true, v -> v | _ -> []
                                    Some(shallowres @ deep)
                                else
                                    errorCache.[filepath] <- deepres
                                    Some(shallowres @ deepres)

        log $"Validate cancellable file Time: %i{timer.ElapsedMilliseconds}"
        result

    let validateFiles (filepaths: string list) =
        log $"validateFiles count=%i{filepaths.Length}"
        let timer = System.Diagnostics.Stopwatch.StartNew()
        let entities =
            filepaths
            |> List.distinctBy normaliseComparableFilePath
            |> List.choose (entityByFilePathResolver ())

        let shallowres, deepres = validationManager.Validate(false, entities)
        log $"Validate files Time: %i{timer.ElapsedMilliseconds} files=%i{entities.Length}"
        shallowres @ deepres

    let validateFilesLocalCancellable (filepaths: string list) (shouldCancel: unit -> bool) =
        log $"validateFilesLocalCancellable count=%i{filepaths.Length}"
        let timer = System.Diagnostics.Stopwatch.StartNew()
        let entities =
            filepaths
            |> List.distinctBy normaliseComparableFilePath
            |> List.choose (entityByFilePathResolver ())

        let result =
            if shouldCancel () then
                None
            else
                match validationManager.ValidateDynamicLocalCancellable(entities, shouldCancel) with
                | None -> None
                | Some(shallowres, deepres) when shouldCancel () -> None
                | Some(shallowres, deepres) ->
                    let localisationErrors = validationManager.ValidateLocalisation entities
                    if shouldCancel () then None
                    else Some(shallowres @ localisationErrors @ deepres)

        log $"Validate local files time: %i{timer.ElapsedMilliseconds} files=%i{entities.Length}"
        result

    let initialLoad () =
        let timer = System.Diagnostics.Stopwatch()
        timer.Start()

        let embeddedFiles =
            settings.embedded.embeddedFiles
            |> List.map (fun (filePath: string, fileText) ->
                let newFilePath = filePath.Replace('\\', '/')
                if fileText = "" then
                    FileResourceInput
                        { scope = "embedded"
                          filepath = newFilePath
                          logicalpath = (fileManager.ConvertPathToLogicalPath newFilePath) }
                else
                    FileWithContentResourceInput
                        { scope = "embedded"
                          filepath = newFilePath
                          logicalpath = (fileManager.ConvertPathToLogicalPath newFilePath)
                          filetext = fileText
                          validate = false })

        let disableValidate (r, e) : Resource * Entity =
            match r with
            | EntityResource(s, er) ->
                EntityResource(
                    s,
                    { er with
                        validate = false
                        scope = "embedded" }
                )
            | x -> x
            , { e with validate = false }

        let cached =
            settings.embedded.cachedResourceData
            |> List.map (fun (r, e) -> CachedResourceInput(disableValidate (r, e)))

        let embedded = embeddedFiles.Concat(cached).ToArray()

        // Load vanilla cache BEFORE workspace files so that inline scripts
        // from the base game are available when processing mod files
        if fileManager.ShouldUseEmbedded then
            resourceManager.Api.UpdateFiles(embedded) |> ignore
            log $"Parsed embedded in %A{timer.ElapsedMilliseconds}"
            timer.Restart()
        else
            ()

        let files = fileManager.AllFilesByPath()
        log $"Parsing %i{files.Length} files"

        let filteredfiles =
            if settings.validation.validateVanilla then
                files
            else
                files
                |> Array.choose (function
                    | FileResourceInput f -> Some(FileResourceInput f)
                    | FileWithContentResourceInput f -> Some(FileWithContentResourceInput f)
                    | EntityResourceInput f ->
                        (if f.scope = "vanilla" then
                             Some(EntityResourceInput { f with validate = false })
                         else
                             Some(EntityResourceInput f))
                    | _ -> None)

        resourceManager.Api.UpdateFiles(filteredfiles) |> ignore
        log $"Parsed files in %A{timer.ElapsedMilliseconds}"

    let mutable prevRuleServiceRef: System.WeakReference option = None
    let mutable prevInfoServiceRef: System.WeakReference option = None
    let mutable prevCompletionServiceRef: System.WeakReference option = None
    let mutable lastLazyRefreshStats: LazyRefreshStats option = None

    let createdLazyCount () =
        this.Resources.AllEntities() |> Seq.sumBy (fun struct (_, data) -> if data.IsValueCreated then 1 else 0)

    /// Localisation command chains are resolved against the event-target,
    /// scripted-loc, and variable indexes that a rules refresh (re)builds. The
    /// processed entries captured when localisation was first parsed therefore
    /// keep stale "command does not exist" results (CW226) for saved event
    /// targets such as `[my_target.GetName]`. Reprocess after every index
    /// refresh so the published diagnostics use the current index. The pending
    /// incremental-localisation delta journal is preserved: the parsed sources
    /// did not change, only the index used to resolve their commands.
    let refreshProcessedLocalisation () = localisationManager.ReprocessLocalisationCommands()

    let updateRulesCache () =
        LanguageFeatures.clearScriptedEffectParamMapCache ()
        let total = this.Resources.AllEntities() |> Seq.length
        let beforeCreated = createdLazyCount ()
        // Capture old service instances for leak detection
        let oldRule = this.RuleValidationService |> Option.map (fun x -> System.WeakReference(x))
        let oldInfo = this.InfoService |> Option.map (fun x -> System.WeakReference(x))
        let oldCompletion = this.completionService |> Option.map (fun x -> System.WeakReference(x))

        let rules, info, completion = rulesManager.RefreshConfig()
        this.RuleValidationService <- Some rules
        this.InfoService <- Some info
        this.completionService <- Some completion
        let afterRefreshCreated = createdLazyCount ()
        this.Resources.ForceRecompute()
        let afterRecomputeCreated = createdLazyCount ()
        let newlyCreated = max 0 (afterRefreshCreated - beforeCreated)
        lastLazyRefreshStats <-
            Some
                { beforeCreated = beforeCreated
                  afterRefreshCreated = afterRefreshCreated
                  afterRecomputeCreated = afterRecomputeCreated
                  newlyCreated = newlyCreated
                  total = total }
        log $"[LazyRefresh] before=%d{beforeCreated} afterRefresh=%d{afterRefreshCreated} afterRecompute=%d{afterRecomputeCreated} newlyCreated=%d{newlyCreated} total=%d{total}"
        refreshProcessedLocalisation ()
        this.RefreshValidationManager()
        LanguageFeatures.clearCompletionEntityCache ()
        LanguageFeatures.clearTypeReferenceIndexCache ()

        // Check if previous instances were collected (diagnostic)
        match prevRuleServiceRef, prevInfoServiceRef, prevCompletionServiceRef with
        | Some r, Some i, Some c ->
            log $"[MemDiag:WeakRef] prev services alive: rule={r.IsAlive} info={i.IsAlive} completion={c.IsAlive}"
        | _ -> ()
        prevRuleServiceRef <- oldRule
        prevInfoServiceRef <- oldInfo
        prevCompletionServiceRef <- oldCompletion

    let updateScriptedTypesCache files typeKeys =
        let rules, info, completion = rulesManager.RefreshScriptedTypes(files, typeKeys)
        this.RuleValidationService <- Some rules
        this.InfoService <- Some info
        this.completionService <- Some completion
        this.RefreshValidationManager()
        LanguageFeatures.clearCompletionEntityCache ()
        LanguageFeatures.clearTypeReferenceIndexCache ()

    let initialConfigRules () =
        log "Initial config rules update"
        let timer = new System.Diagnostics.Stopwatch()
        timer.Start()
        localisationManager.UpdateAllLocalisation()
        log (sprintf "Loc updated in %A" timer.ElapsedMilliseconds)
        timer.Restart()

        if settings.rules.IsSome then
            rulesManager.LoadBaseConfig(settings.rules.Value)
        else
            ()

        log (sprintf "Rules loaded in %A" timer.ElapsedMilliseconds)
        timer.Restart()
        updateRulesCache ()
        log (sprintf "Rules cache updated and resources reset in %A" timer.ElapsedMilliseconds)

    do
        lookup.rootFolders <- settings.rootDirectories

        if debugSettings.EarlyStop >= GameInitLoad then
            initialLoad ()

    member _.RuleValidationService = ruleValidationService

    member _.RuleValidationService
        with set value = ruleValidationService <- value
    // member val ruleValidationService : RuleValidationService<'S> option = None with get, set
    member _.InfoService = infoService

    member _.InfoService
        with set value = infoService <- value
    // member val infoService : InfoService<'S> option = None with get, set
    member val completionService: CompletionService option = None with get, set

    member _.Resources: IResourceAPI<'T> = resourceManager.Api
    member internal _.LastLazyRefreshStats = lastLazyRefreshStats

    /// Aggregate hit/miss counters for the reference-keyed service input caches.
    member internal _.ServiceInputCacheStats() = rulesManager.ServiceInputCacheStats()

    /// Aggregate counters for the staged processed-localisation candidate lifecycle.
    member internal _.ProcessedLocalisationCommandStats() =
        localisationManager.ProcessedLocalisationCommandStats()

    /// Aggregate replaced/skipped counters for the last on-demand Lazy recompute.
    member internal _.ForceRecomputeStats() = resourceManager.ForceRecomputeStats()

    member _.ResourceManager = resourceManager
    member _.Lookup: 'L = lookup
    // member __.AllLocalisation() = localisationManager.allLocalisation()
    // member __.ValidatableLocalisation() = localisationManager.validatableLocalisation()
    member _.FileManager = (fun () -> fileManager) ()
    member _.LocalisationManager: LocalisationManager<'T> = localisationManager
    member _.IsLocalisationFile(filepath: string) =
        Path.GetExtension(filepath).Equals(localisationExtension, StringComparison.OrdinalIgnoreCase)

    member _.IncrementalTypeKeysForFiles(files) = incrementalTypeKeysForFiles files
    member _.PrepareIncrementalTypeIndex(files) =
        rulesManager.PrepareTypeIndex(files, incrementalTypeKeysForFiles files)
    member _.RemoveIncrementalTypeIndex(files) =
        let typeKeys = incrementalTypeKeysForFiles files
        for file in files do
            this.RemoveFile file |> ignore
        match rulesManager.PrepareTypeIndex(files, typeKeys) with
        | Some staged -> rulesManager.CommitTypeIndex staged
        | None -> false

    member _.PrepareIncrementalScriptedTypes(files, additionalSemanticChanged) =
        let typeKeys = incrementalTypeKeysForFiles files
        if typeKeys.IsEmpty then
            None
        else
            rulesManager.PrepareScriptedTypes(files, typeKeys, additionalSemanticChanged)

    member this.RemoveIncrementalScriptedTypes(files) =
        let typeKeys = incrementalTypeKeysForFiles files
        for file in files do
            this.RemoveFile file |> ignore
        if typeKeys.IsEmpty then
            false
        else
            this.RefreshScriptedTypesForFiles(files, typeKeys)
            true

    member _.PrepareIncrementalFileDeletion(files, scripted) =
        let typeKeys = incrementalTypeKeysForFiles files
        let hasScriptedVariableContribution =
            files |> List.exists ScriptedVariableContribution.isScriptedVariablesPath
        let resourceEpoch = ResourceManagerEager.currentResource ()
        if scripted then
            if typeKeys.IsEmpty && not hasScriptedVariableContribution then
                match rulesManager.PrepareDeletedScriptedTypes(files, [], false) with
                | Some stagedScripted ->
                    Some
                        { files = files
                          resourceEpoch = resourceEpoch
                          typeIndex = None
                          scriptedTypes = Some stagedScripted }
                | None -> None
            else
                match rulesManager.PrepareDeletedScriptedTypes(files, typeKeys, true) with
                | Some stagedScripted ->
                    Some
                        { files = files
                          resourceEpoch = resourceEpoch
                          typeIndex = None
                          scriptedTypes = Some stagedScripted }
                | None -> None
        else
            match rulesManager.PrepareDeletedTypeIndex(files, typeKeys) with
            | Some stagedTypeIndex ->
                Some
                    { files = files
                      resourceEpoch = resourceEpoch
                      typeIndex = Some stagedTypeIndex
                      scriptedTypes = None }
            | None -> None

    member _.SemanticSignatureForFile(filepath) = semanticSignatureForFile filepath

    member internal _.LocalisationPublicationIdentity =
        readLocalisationPublicationState () :> obj

    member internal _.LocalisationPublicationStats =
        let state = readLocalisationPublicationState ()
        state.generation, state.localErrors.Count, state.globalErrors.Count

    member internal _.PublishFullLocalisationErrors(localErrors: CWError list, globalErrors: CWError list) =
        let current = readLocalisationPublicationState ()
        let published =
            createLocalisationPublicationState
                (current.generation + 1L)
                (errorsByPath localErrors)
                (errorsByPath globalErrors)
        System.Threading.Volatile.Write(&localisationPublicationState, published)
        published

    member internal _.LocalisationPublicationSnapshot =
        readLocalisationPublicationState ()

    member _.PeekLocalisationDelta(owner: string) =
        let state = readLocalisationPublicationState ()
        if state.generation > 0L then
            localisationManager.PeekDelta owner
        else
            Ok None

    member _.AckLocalisationDelta(cursor: LocalisationDeltaCursor) =
        let state = readLocalisationPublicationState ()
        if state.generation > 0L then
            localisationManager.AckDelta cursor
        else
            LocalisationDeltaAckResult.Stale

    member _.DiscardLocalisationDelta(cursor: LocalisationDeltaCursor) = localisationManager.DiscardDelta cursor

    member _.TakeLocalisationDelta() =
        let state = readLocalisationPublicationState ()
        if state.generation > 0L then
            localisationManager.TakeDelta()
        else
            None

    member _.ValidateIncrementalLocalisationDelta(delta: LocalisationDelta) =
        validateIncrementalLocalisationFiles delta.changedKeys delta.affectedLocalisationFiles

    member _.PrepareLocalisationRefresh(owner: string, validate: LocalisationDelta -> IncrementalLocalisationResult) =
        let readyState = readLocalisationPublicationState ()
        if readyState.generation = 0L then
            Ok None
        else
            let resourceEpoch = ResourceManagerEager.currentResource ()
            let typeRulesEpoch = ResourceManagerEager.currentTypeRules ()
            let localisationEpoch = ResourceManagerEager.currentLocalisation ()
            let fileSetEpoch = ResourceManagerEager.currentFileSet ()
            match localisationManager.PeekDelta owner with
            | Error error -> Error error
            | Ok None -> Ok None
            | Ok(Some detached) ->
                System.Threading.Interlocked.Increment(&incrementalLocalisationValidationCount) |> ignore
                let baselineValidationManager = validationManager
                let validated = validate detached.delta
                let candidateValidationManager =
                    createValidationManager (baselineValidationManager.ErrorCache())
                let stagedValidationManagers =
                    { baseline = baselineValidationManager
                      candidate = candidateValidationManager }
                let pathComparer = if OperatingSystem.IsWindows() then StringComparer.OrdinalIgnoreCase else StringComparer.Ordinal
                let materialised =
                    { affectedFiles = validated.affectedFiles |> Array.copy |> Array.sortWith (fun left right -> pathComparer.Compare(left, right))
                      errors = validated.errors |> List.ofSeq
                      localisationErrorReplacements = validated.localisationErrorReplacements |> Array.copy
                      globalLocalisationErrorReplacements = validated.globalLocalisationErrorReplacements |> Array.copy }
                let baseState = readLocalisationPublicationState ()
                let affectedFileSet = materialised.affectedFiles |> Set.ofArray
                let candidateState =
                    createLocalisationPublicationState
                        (baseState.generation + 1L)
                        (replacePublicationErrors affectedFileSet materialised.localisationErrorReplacements baseState.localErrors)
                        (replacePublicationErrors affectedFileSet materialised.globalLocalisationErrorReplacements baseState.globalErrors)
                Ok(
                    Some(
                        StagedLocalisationRefresh(
                            detached.cursor,
                            resourceEpoch,
                            typeRulesEpoch,
                            localisationEpoch,
                            fileSetEpoch,
                            box stagedValidationManagers,
                            baseState,
                            candidateState,
                            materialised
                        )
                    )
                )

    member _.TryCommitLocalisationRefresh(staged: StagedLocalisationRefresh) =
        lock staged (fun () ->
            if staged.IsCompleted then
                StagedLocalisationCommitResult.AlreadyCompleted
            else
                match staged.CandidateState with
                | None ->
                    staged.TryComplete() |> ignore
                    staged.ClearResult()
                    StagedLocalisationCommitResult.Superseded
                | Some candidate ->
                    let stagedManagers = staged.ValidationManagerIdentity :?> StagedValidationManagers<'T>
                    let currentState = readLocalisationPublicationState ()
                    let guardsValid =
                        ResourceManagerEager.currentResource () = staged.ResourceEpoch
                        && ResourceManagerEager.currentTypeRules () = staged.TypeRulesEpoch
                        && ResourceManagerEager.currentLocalisation () = staged.LocalisationEpoch
                        && ResourceManagerEager.currentFileSet () = staged.FileSetEpoch
                        && (Object.ReferenceEquals(validationManager, stagedManagers.baseline)
                            || Object.ReferenceEquals(validationManager, stagedManagers.candidate))
                        && (Object.ReferenceEquals(currentState, staged.BaseState)
                            || Object.ReferenceEquals(currentState, candidate))
                        && localisationManager.CanAckDelta staged.Cursor
                    if not guardsValid then
                        staged.TryComplete() |> ignore
                        staged.ClearResult()
                        StagedLocalisationCommitResult.Superseded
                    else
                        match
                            localisationManager.TryCommitDelta(
                                staged.Cursor,
                                fun () ->
                                    validationManager <- stagedManagers.candidate
                                    System.Threading.Volatile.Write(&localisationPublicationState, candidate)
                            )
                        with
                        | LocalisationDeltaAckResult.Acknowledged ->
                            staged.TryComplete() |> ignore
                            match staged.TakeResult() with
                            | Some result -> StagedLocalisationCommitResult.Committed result
                            | None -> StagedLocalisationCommitResult.Superseded
                        | LocalisationDeltaAckResult.AlreadyCompleted
                        | LocalisationDeltaAckResult.Stale ->
                            staged.TryComplete() |> ignore
                            staged.ClearResult()
                            StagedLocalisationCommitResult.Superseded)

    member _.DiscardLocalisationRefresh(staged: StagedLocalisationRefresh) =
        // Journal discard is itself exact and idempotent; allow cleanup after Superseded.
        localisationManager.DiscardDelta staged.Cursor
        staged.TryComplete() |> ignore
        staged.ClearResult()

    member internal _.IncrementalLocalisationValidationCount =
        System.Threading.Volatile.Read(&incrementalLocalisationValidationCount)

    member _.ValidateIncrementalLocalisationFiles(files: string array) =
        validateIncrementalLocalisationFiles [||] files

    member this.RemoveIncrementalLocalisationFile(filepath: string) =
        this.RemoveFile filepath |> ignore
        localisationManager.RemoveLocalisationFile filepath
        ResourceManagerEager.nextLocalisation () |> ignore
        let delta =
            localisationManager.TakeDelta()
            |> Option.defaultValue
                { changedKeys = [||]
                  affectedLocalisationFiles = [| filepath |]
                  semanticChanged = true }
        validateIncrementalLocalisationFiles delta.changedKeys delta.affectedLocalisationFiles
    member _.ValidationManager = validationManager
    member _.Settings = settings
    member _.UpdateFile shallow file text = updateFile shallow file text
    member _.UpdateFileInteractive file text = updateFileInteractive file text
    member _.PrepareUpdateFileInteractive file text = prepareUpdateFileInteractive file text
    member _.CommitUpdateFileInteractive staged = commitUpdateFileInteractive staged
    member _.ValidateFileInteractive staged = validateFileInteractive staged
    member _.ValidateOverlayFile filepath fileText = validateOverlayFile filepath fileText
    member _.ValidateOverlayFilesCancellable files shouldCancel =
        validateOverlayFilesCancellable files shouldCancel
    member _.ValidateFileInteractiveCancellable staged shouldCancel =
        validateFileInteractiveCancellable staged shouldCancel
    member _.ValidateFile shallow file = validateFile shallow file
    member _.ValidateFileCancellable shallow file shouldCancel =
        validateFileCancellable shallow file shouldCancel
    member _.ValidateFiles files = validateFiles files
    member _.ValidateFilesLocalCancellable(files, shouldCancel) =
        validateFilesLocalCancellable files shouldCancel
    member _.RemoveFile file =
        LanguageFeatures.removeScriptedEffectParamMapCache file
        validationManager.MarkScriptedParamsDirty [ file ]
        resourceManager.Api.RemoveFile file

    member _.RefreshValidationManager() =
        validationManager <- createValidationManager (validationManager.ErrorCache())

    member _.ResetValidationManager() =
        validationManager <- createValidationManager (ErrorCache())
        errorCache.Clear()
    
    /// 清理不存在文件的缓存条目，防止内存泄漏
    member _.CleanupCache(existingFiles: Set<string>) =
        validationManager.Cleanup existingFiles
        // 清理 errorCache 中不存在文件的条目
        for key in errorCache.Keys |> Seq.toArray do
            if not (existingFiles.Contains key) then
                errorCache.TryRemove(key) |> ignore

    /// 清除单个文件的深度验证缓存。
    /// 在文件编辑时调用，确保 shallow lint 不会返回过时的 deep 错误。
    member _.InvalidateFileCache(filepath: string) =
        errorCache.TryRemove(filepath) |> ignore
        validationManager.InvalidateFile filepath

    member _.RefreshInlineScriptCallers(scriptNames: string list) =
        let callers = resourceManager.Api.RefreshInlineScriptCallers scriptNames
        for filepath in callers do
            errorCache.TryRemove(filepath) |> ignore
        callers

    member _.PrepareInlineScriptCallers scriptNames =
        resourceManager.Api.PrepareInlineScriptCallers scriptNames

    member _.CommitInlineScriptCallers(staged: StagedInlineScriptCallers) =
        if resourceManager.Api.CommitInlineScriptCallers staged then
            for filepath in staged.callerFiles do
                errorCache.TryRemove(filepath) |> ignore
            true
        else false

    member this.InfoAtPos pos file text =
        if PdxShaderFeatures.isShaderFile file then
            PdxShaderFeatures.infoAtPos this.Resources pos file text
        else
            LanguageFeatures.symbolInformationAtPos
                this.FileManager
                this.ResourceManager
                this.InfoService
                this.Lookup
                pos
                file
                text

    member _.OverrideModeAtPath(file: string) =
        let logicalPath =
            (try
                fileManager.ConvertPathToLogicalPath file
             with _ ->
                file)

        ExtendedConfigMetadata.tryFindPriorityForPath logicalPath lookup.extendedConfigMetadata

    member _.OverrideModes() =
        lookup.extendedConfigMetadata.priorities
        |> Map.toSeq
        |> Seq.map snd
        |> Seq.sortBy (fun p -> p.path)
        |> Seq.toArray

    member _.OverrideModesInfo() =
        lookup.extendedConfigMetadata.overrideModesInfo
        |> Map.toSeq
        |> Seq.map snd
        |> Seq.sortBy (fun m -> m.id)
        |> Seq.toArray

    member this.ReplaceConfigRules rules =
        LanguageFeatures.clearScriptedEffectParamMapCache ()
        rulesManager.LoadBaseConfig rules
        this.ResetValidationManager()

    member _.PrepareConfigRules rules = rulesManager.PrepareConfigRules rules

    member this.CommitConfigRules(staged) =
        LanguageFeatures.clearScriptedEffectParamMapCache ()
        match rulesManager.CommitConfigRules staged with
        | Some(rules, info, completion) ->
            // The staged commit already published the processed-localisation candidate
            // resolved during prepare; do not re-run a full reprocess here.
            this.RuleValidationService <- Some rules
            this.InfoService <- Some info
            this.completionService <- Some completion
            this.ResetValidationManager()
            LanguageFeatures.clearCompletionEntityCache ()
            LanguageFeatures.clearTypeReferenceIndexCache ()
            true
        | None -> false

    member this.RefreshCaches() =
        updateRulesCache ()
        this.ResetValidationManager()

    member _.PrepareRefreshCaches() = rulesManager.PrepareRefreshConfig()

    member this.CommitRefreshCaches(staged) =
        LanguageFeatures.clearScriptedEffectParamMapCache ()
        match rulesManager.CommitRefreshConfig(staged) with
        | Some(rules, info, completion) ->
            let total = this.Resources.AllEntities() |> Seq.length
            let beforeCreated = createdLazyCount ()
            this.RuleValidationService <- Some rules
            this.InfoService <- Some info
            this.completionService <- Some completion
            let afterRefreshCreated = createdLazyCount ()
            this.Resources.ForceRecompute()
            let afterRecomputeCreated = createdLazyCount ()
            lastLazyRefreshStats <-
                Some
                    { beforeCreated = beforeCreated
                      afterRefreshCreated = afterRefreshCreated
                      afterRecomputeCreated = afterRecomputeCreated
                      newlyCreated = max 0 (afterRefreshCreated - beforeCreated)
                      total = total }
            // The staged commit already published the processed-localisation candidate
            // resolved during prepare; do not re-run a full reprocess here.
            this.ResetValidationManager()
            LanguageFeatures.clearCompletionEntityCache ()
            LanguageFeatures.clearTypeReferenceIndexCache ()
            true
        | None -> false

    member _.RefreshScriptedTypesForFiles(files, typeKeys) = updateScriptedTypesCache files typeKeys

    member _.PrepareScriptedTypesForFiles(files, typeKeys, additionalSemanticChanged) =
        rulesManager.PrepareScriptedTypes(files, typeKeys, additionalSemanticChanged)

    member this.CommitScriptedTypesForFiles(staged) =
        match rulesManager.CommitScriptedTypes(staged) with
        | Some(Some(rules, info, completion)) ->
            this.RuleValidationService <- Some rules
            this.InfoService <- Some info
            this.completionService <- Some completion
            this.RefreshValidationManager()
            LanguageFeatures.clearCompletionEntityCache ()
            LanguageFeatures.clearTypeReferenceIndexCache ()
            true
        | Some None -> true
        | None -> false

    member _.PrepareTypeIndexForFiles(files, typeKeys) =
        rulesManager.PrepareTypeIndex(files, typeKeys)

    member _.CommitTypeIndexForFiles(staged) =
        let committed = rulesManager.CommitTypeIndex(staged)

        // A committed type index changes which type values exist, so the derived
        // TypeReferenceIndex has to go with it. Its cache key is the resource
        // epoch, and `CommitTypeIndex` only advances the type-rules epoch, so
        // relying on the key alone leaves a stale index for callers that commit a
        // type index without moving the resource epoch. Rebuilding is lazy
        // (`getOrBuildTypeReferenceIndex`), so dropping the entry here only costs
        // the next lookup one full rebuild. Done inside the commit unit rather
        // than at each call site so the delete path (RemoveTypeIndexForFiles and
        // the staged file-deletion commit both land here) inherits it.
        if committed then
            LanguageFeatures.clearTypeReferenceIndexCache ()

        committed

    member this.RemoveTypeIndexForFiles(files, typeKeys) =
        for file in files do
            this.RemoveFile file |> ignore
        match rulesManager.PrepareTypeIndex(files, typeKeys) with
        | Some staged -> this.CommitTypeIndexForFiles staged
        | None -> false

    member _.PrepareFileDeletionForFiles(files: string list, scripted: bool, typeKeys: string list) : StagedFileDeletion option =
        let resourceEpoch = ResourceManagerEager.currentResource ()
        if scripted then
            match rulesManager.PrepareDeletedScriptedTypes(files, typeKeys, true) with
            | Some stagedScripted ->
                Some
                    { files = files
                      resourceEpoch = resourceEpoch
                      typeIndex = None
                      scriptedTypes = Some stagedScripted }
            | None -> None
        else
            match rulesManager.PrepareDeletedTypeIndex(files, typeKeys) with
            | Some stagedTypeIndex ->
                Some
                    { files = files
                      resourceEpoch = resourceEpoch
                      typeIndex = Some stagedTypeIndex
                      scriptedTypes = None }
            | None -> None

    member this.CommitFileDeletionForFiles(staged: StagedFileDeletion) : bool =
        if ResourceManagerEager.currentResource () <> staged.resourceEpoch then
            false
        else
            // Preflight 1: 确保待删文件全部存在于当前资源集合中
            let existingResourcePaths =
                resourceManager.Api.GetResources()
                |> List.map (fun r ->
                    let path =
                        match r with
                        | EntityResource(_, e) -> e.filepath
                        | FileResource(_, f) -> f.filepath
                        | FileWithContentResource(_, f) -> f.filepath
                    normaliseIncrementalPath path)
                |> Set.ofList

            let allTargetFilesExist =
                not staged.files.IsEmpty
                && staged.files |> List.forall (fun file ->
                    existingResourcePaths.Contains(normaliseIncrementalPath file))

            // Preflight 2: 完整校验 lookup / typeIndex / scriptedTypes 的所有 base & semantic guards
            let typeGuardsHold =
                match staged.scriptedTypes with
                | Some scriptedStaged -> rulesManager.CanCommitScriptedTypes scriptedStaged
                | None ->
                    match staged.typeIndex with
                    | Some typeIndexStaged -> rulesManager.CanCommitTypeIndex typeIndexStaged
                    | None -> true

            if not allTargetFilesExist || not typeGuardsHold then
                false
            else
                let indexCommitted =
                    match staged.scriptedTypes with
                    | Some scriptedStaged ->
                        this.CommitScriptedTypesForFiles(scriptedStaged)
                    | None ->
                        match staged.typeIndex with
                        | Some typeIndexStaged ->
                            this.CommitTypeIndexForFiles(typeIndexStaged)
                        | None -> true

                if not indexCommitted then
                    false
                else
                    let stagedResource: StagedResourceDeletion =
                        { files = staged.files
                          resourceEpoch = staged.resourceEpoch }
                    let resourceCommitted = resourceManager.Api.CommitRemoveFiles stagedResource

                    if not resourceCommitted then
                        false
                    else
                        for file in staged.files do
                            LanguageFeatures.removeScriptedEffectParamMapCache file
                            validationManager.MarkScriptedParamsDirty [ file ]
                            errorCache.TryRemove(file) |> ignore
                            validationManager.InvalidateFile file
                        true

    member _.InitialConfigRules() = initialConfigRules ()
    member private _.DebugSettings = debugSettings

    static member CreateGame settings afterInit =
        let game = GameObject(settings)

        if game.DebugSettings.EarlyStop >= GameAfterInit then
            afterInit game

        if game.DebugSettings.EarlyStop >= GameInitialConfigRules then
            game.InitialConfigRules()

        game
