namespace CWTools.Games

open CWTools.Utilities.Position
open CWTools.Common
open CWTools.Process.Scopes

type SymbolLocalisationInfo = { key: string; value: string }

type SymbolInformation =
    { typename: string
      name: string
      localisation: SymbolLocalisationInfo list
      ruleDescription: string option
      ruleRequiredScopes: string list
      /// Engine cost class declared on the matched rule via `## cost = ...`.
      engineCost: string option
      /// Engine mechanism note declared via `## engine = ...`.
      engineNote: string option
      /// Confirmation citation declared via `## engine_evidence = ...`.
      engineEvidence: string option }

module TypeDefinitionSource =
    /// range.Zero is the source-less sentinel for embedded/generated definitions.
    /// Its FileName decodes through FileIndex 0, so it must never claim ownership by
    /// whichever real source file happened to receive that index.
    let isInFiles (normalisePath: string -> string) (files: Set<string>) (definition: TypeDefInfo) =
        definition.range <> range.Zero
        && files.Contains(normalisePath definition.range.FileName)

type GraphDataItem =
    {
        id: string
        displayName: string option
        documentation: string option
        /// name * isOutgoing
        references: (string * bool * string option) list
        location: range option
        details: Map<string, string list> option
        /// Whether this item is in the files given (as opposed to only referenced to)
        isPrimary: bool
        entityType: string
        entityTypeDisplayName: string option
        abbreviation: string option
    }

type GraphDataRequest = string list -> string -> int -> GraphDataItem list



type CWRelatedError = { location: range; message: string }

type CWError =
    { code: string
      severity: Severity
      range: range
      keyLength: int
      message: string
      data: string option
      relatedErrors: CWRelatedError list option }

type CachedRuleMetadata =
    { typeDefs: Map<string, array<TypeDefInfo>>
      enumDefs: Map<string, string * array<string>>
      varDefs: Map<string, array<string * range>>
      loc: (Lang * Set<string>) array
      files: Set<string>
      scriptedLoc: string array }

    static member MergeEmbeddedLoc (metadata: CachedRuleMetadata option) (langs: Lang array) : (Lang * Set<string>) array -> (Lang * Set<string>) array =
        match metadata with
        | None -> id
        | Some md ->
            fun (newList: (Lang * Set<string>) array) ->
                let newMap = newList |> Map.ofArray
                let oldList = md.loc |> Array.filter (fun (l, _) -> Array.contains l langs)
                let embeddedMap = oldList |> Map.ofArray

                let res =
                    Map.fold
                        (fun s k v ->
                            match Map.tryFind k s with
                            | Some v' -> Map.add k (Set.union v v') s
                            | None -> Map.add k v s)
                        newMap
                        embeddedMap

                res |> Map.toArray

type CompletionCategory =
    | Link = 1uy
    | Global = 2uy
    | Variable = 3uy
    | Value = 4uy
    | Other = 5uy

type CompletionResponse =
    | Simple of label: string * score: int option * CompletionCategory
    | Detailed of label: string * desc: string option * score: int option * CompletionCategory
    | Snippet of label: string * snippet: string * desc: string option * score: int option * CompletionCategory

    static member CreateSimple(label: string) = Simple(label, None, CompletionCategory.Other)

    static member CreateSnippet(label, snippet, desc) =
        Snippet(label, snippet, desc, None, CompletionCategory.Other)

type InteractiveFileKind =
    | EntityFile
    | LocalisationFile
    | ShaderFile

/// Prepared editor update. The resource is parsed but has not yet been committed
/// to the live game state, so callers may build it without taking the write lock.
type StagedFileUpdate =
    { filepath: string
      fileText: string
      kind: InteractiveFileKind
      resourceUpdate: PreparedResourceUpdate }

type StagedScriptedTypes =
    { typeDefInfo: Map<string, TypeDefInfo array>
      tempTypeMap: Map<string, CWTools.Utilities.Utils2.PrefixOptimisedStringSet>
      typeDefInfoForValidation: Map<string, struct (string * range) array>
      /// True only when caller-visible validation/completion semantics changed.
      /// Range-only changes still commit the staged indexes but keep live services.
      semanticChanged: bool
      /// lookup.typeDefInfo reference the fold was seeded from; commit-time ReferenceEquals guard
      baseTypeDefInfo: Map<string, TypeDefInfo array>
      /// Dynamic enum state used by scripted parameters is staged with the type index.
      baseEnumDefs: obj
      baseConfigRules: obj
      baseCoreLinks: obj
      baseOnlyScriptedEffects: obj
      baseOnlyScriptedTriggers: obj
      /// Scripted-variable contribution guards reject stages prepared against stale lookup/resources.
      baseScriptedVariables: obj
      baseGlobalScriptedVariableNames: obj
      resourceEpoch: int
      newEnumDefs: obj
      newTempEnumMap: obj
      /// Present only for a semantic change. The lookup snapshot and services are
      /// omitted for a no-op so body/range edits avoid rebuilding global services.
      lookupSnapshot: LookupFieldSnapshot option
      services: struct (obj * obj * obj) option }

type StagedFileDeletion =
    { files: string list
      resourceEpoch: int
      typeIndex: StagedTypeIndex option
      scriptedTypes: StagedScriptedTypes option }

and StagedTypeIndex =
    { typeDefInfo: Map<string, TypeDefInfo array>
      tempTypeMap: Map<string, CWTools.Utilities.Utils2.PrefixOptimisedStringSet>
      typeDefInfoForValidation: Map<string, struct (string * range) array>
      /// True only when validation/completion-visible type metadata changed.
      /// Source ranges are deliberately excluded so body-only edits can update
      /// navigation positions without forcing a full rules/localisation rebuild.
      semanticChanged: bool
      /// lookup.typeDefInfo reference the fold was seeded from; commit-time ReferenceEquals guard
      baseTypeDefInfo: Map<string, TypeDefInfo array> }

/// Staged full rules refresh: the heavy rebuild runs against a temporary lookup clone
/// without holding the write lock. Prepare then releases the clone and retains only
/// its structurally-shared field snapshot for the brief write-locked commit.
type StagedCacheRefresh =
    { lookupSnapshot: LookupFieldSnapshot
      /// Commit-time ReferenceEquals guards: the live state must still match these
      baseTypeDefInfo: obj
      baseVarDefInfo: obj
      baseConfigRules: obj
      newTempTypeMap: obj
      newTempEnumMap: obj
      newRulesDataGenerated: bool
      ruleService: obj
      infoService: obj
      completionService: obj
      /// Processed-localisation candidate resolved against the staged clone's indexes
      /// during prepare. Commit publishes this instead of re-running a full reprocess.
      processedLocCandidate: obj
      /// lookup.proccessedLoc reference at prepare; commit-time ReferenceEquals guard.
      baseProcessedLoc: obj
      /// LocalisationManager parsed-source identity at prepare; commit-time guard so a
      /// candidate can never be published after a localisation edit.
      baseLocalisationSources: obj
      /// ResourceManagerEager localisation epoch at prepare; commit-time guard.
      localisationEpoch: int }

/// Parsed replacement rules and fully prepared derived services. The live lookup
/// is unchanged until CommitConfigRules validates the captured generation guards.
type StagedRulesReplacement =
    { refresh: StagedCacheRefresh
      baseRules: obj
      newBaseRules: obj }

/// Incremental localisation dependency delta accumulated since the previous
/// deep analysis pass. Keys are language-agnostic because script references
/// and required type localisation apply to every configured language.
type LocalisationDelta =
    { changedKeys: string array
      affectedLocalisationFiles: string array
      semanticChanged: bool }

/// Stable prefix of the localisation revision journal owned by one consumer.
type LocalisationDeltaCursor =
    { owner: string
      fromRevision: int64
      throughRevision: int64 }

/// Pure materialisation of a journal prefix. Arrays are copied and sorted so the
/// payload does not retain mutable manager state or depend on hash enumeration.
type DetachedLocalisationDelta =
    { cursor: LocalisationDeltaCursor
      delta: LocalisationDelta }

type LocalisationDeltaCursorError =
    | Stale

type LocalisationDeltaAckResult =
    | Acknowledged
    | AlreadyCompleted
    | Stale

type IncrementalLocalisationResult =
    { affectedFiles: string array
      errors: CWError list
      localisationErrorReplacements: CWError array
      globalLocalisationErrorReplacements: CWError array }

[<NoEquality; NoComparison>]
type internal LocalisationPublicationState =
    { generation: int64
      localErrors: Map<string, CWError array>
      globalErrors: Map<string, CWError array>
      flattenedLocalErrors: CWError list
      flattenedGlobalErrors: CWError list }

/// Opaque, single-use localisation validation and immutable publication candidate
/// prepared against one exact journal prefix.
[<Sealed>]
type StagedLocalisationRefresh internal
    (
        cursor: LocalisationDeltaCursor,
        resourceEpoch: int,
        typeRulesEpoch: int,
        localisationEpoch: int,
        fileSetEpoch: int,
        validationManagerIdentity: obj,
        baseState: LocalisationPublicationState,
        candidateState: LocalisationPublicationState,
        result: IncrementalLocalisationResult
    ) =
    let mutable completed = 0
    let mutable retainedResult = Some result
    let mutable retainedCandidate = Some candidateState
    member internal _.Cursor = cursor
    member internal _.ResourceEpoch = resourceEpoch
    member internal _.TypeRulesEpoch = typeRulesEpoch
    member internal _.LocalisationEpoch = localisationEpoch
    member internal _.FileSetEpoch = fileSetEpoch
    member internal _.ValidationManagerIdentity = validationManagerIdentity
    member internal _.BaseState = baseState
    member internal _.CandidateState = retainedCandidate
    member internal _.TryComplete() = System.Threading.Interlocked.CompareExchange(&completed, 1, 0) = 0
    member internal _.TakeResult() =
        let current = retainedResult
        retainedResult <- None
        retainedCandidate <- None
        current
    member internal _.ClearResult() =
        retainedResult <- None
        retainedCandidate <- None
    member internal _.IsCompleted = System.Threading.Volatile.Read(&completed) <> 0

type StagedLocalisationCommitResult =
    | Committed of IncrementalLocalisationResult
    | Superseded
    | AlreadyCompleted

/// Optional precise localisation invalidation. Games that do not implement it
/// keep the existing full localisation refresh behaviour.
type IIncrementalLocalisation =
    abstract IsLocalisationFile: string -> bool
    abstract PeekLocalisationDelta: owner: string -> Result<DetachedLocalisationDelta option, LocalisationDeltaCursorError>
    abstract AckLocalisationDelta: LocalisationDeltaCursor -> LocalisationDeltaAckResult
    abstract DiscardLocalisationDelta: LocalisationDeltaCursor -> unit
    abstract TakeLocalisationDelta: unit -> LocalisationDelta option
    abstract ValidateLocalisationDelta: LocalisationDelta -> IncrementalLocalisationResult
    /// Require ready localisation caches, detach the current prefix, and fully validate it.
    /// This does not acknowledge the journal or publish validation/cache mutations.
    abstract PrepareLocalisationRefresh:
        owner: string -> Result<StagedLocalisationRefresh option, LocalisationDeltaCursorError>
    /// Recheck all dependency epochs and the exact active prefix, then acknowledge only.
    abstract TryCommitLocalisationRefresh: StagedLocalisationRefresh -> StagedLocalisationCommitResult
    abstract DiscardLocalisationRefresh: StagedLocalisationRefresh -> unit
    abstract ValidateLocalisationFiles: string array -> IncrementalLocalisationResult
    abstract RemoveLocalisationFile: string -> IncrementalLocalisationResult

type IIncrementalTypeIndex =
    abstract PrepareTypeIndex: string list -> StagedTypeIndex option
    abstract CommitTypeIndex: StagedTypeIndex -> bool
    abstract RemoveTypeIndex: string list -> bool

/// Optional batching for `FindAllRefsByType`. Preparing a set of (type, id) queries first
/// lets the following calls share one workspace walk; it never changes their results.
type IBatchReferenceLookup =
    abstract PrepareRefsByType: (string * string) list -> unit

/// Optional semantic contribution fingerprint for a loaded entity. It covers
/// cross-file definitions that are not represented by TypeDefInfo (for example
/// value_set variables and saved event targets), allowing body-only edits to
/// remain local without hiding real global changes.
type ISemanticDeltaProvider =
    abstract SemanticSignatureForFile: string -> string array option

/// Optional cooperative cancellation for latency-sensitive editor validation.
/// Returning None means the caller's snapshot was superseded and no partial
/// diagnostics or validation-cache writes are safe to publish.
type ICancellableFileValidation =
    abstract ValidateFileInteractiveCancellable:
        StagedFileUpdate * (unit -> bool) -> CWError list option
    abstract ValidateFileCancellable:
        bool * string * (unit -> bool) -> CWError list option

type ScopeInferenceInfo =
    { kind: string
      candidates: string list
      resolvedScope: string
      certainty: string
      evidence: string list
      isIncomplete: bool }

type IScopeInferenceProvider =
    abstract ScopeInferenceAtPos: pos -> string -> string -> ScopeContext -> ScopeInferenceInfo option

type IGame =
    abstract ParserErrors: unit -> (string * string * FParsec.Position) list
    abstract ValidationErrors: unit -> CWError list
    abstract LocalisationErrors: bool * bool -> CWError list
    abstract Folders: unit -> (string * string) array
    abstract AllFiles: unit -> Resource list
    abstract AllLoadedLocalisation: unit -> string list
    abstract UpdateFile: bool -> string -> string option -> CWError list
    /// Latency-sensitive editor update: refresh the resource and run only current-entity rule validation.
    abstract UpdateFileInteractive: string -> string option -> CWError list
    /// Parse an editor update without mutating the live game state.
    abstract PrepareUpdateFileInteractive: string -> string option -> StagedFileUpdate
    /// Atomically install a prepared editor resource. The caller holds the write lock.
    abstract CommitUpdateFileInteractive: StagedFileUpdate -> bool
    /// Validate the committed editor resource without mutating validation caches.
    abstract ValidateFileInteractive: StagedFileUpdate -> CWError list
    /// Parse and validate candidate text against the current single-file rule catalog
    /// without committing it to the live resource map or validation caches.
    abstract ValidateOverlayFile: string * string -> CWError list
    /// Parse and validate a detached multi-file snapshot. Every candidate is visible
    /// to the other candidates, and cancellation discards the complete result.
    abstract ValidateOverlayFilesCancellable:
        (string * string) list * (unit -> bool) -> CWError list option
    abstract ValidateFile: bool -> string -> CWError list
    /// Deep-validate several files in one validation round so shared indexes are built once.
    abstract ValidateFiles: string list -> CWError list
    /// Deep-validate only the requested files, cooperatively discarding the whole batch when superseded.
    abstract ValidateFilesLocalCancellable: string list * (unit -> bool) -> CWError list option
    abstract Complete: pos -> string -> string -> CompletionResponse list
    abstract GoToType: pos -> string -> string -> range option
    abstract FindAllRefs: pos -> string -> string -> range list option
    abstract FindAllRefsByType: string -> string -> range list
    abstract TypeReferenceIndex: unit -> Map<string * string, range list>
    abstract ReplaceConfigRules: (string * string) list -> unit
    /// Parse and fully prepare replacement rules without mutating the live lookup.
    abstract PrepareConfigRules: (string * string) list -> StagedRulesReplacement option
    /// Guarded write-locked snapshot/service swap.
    abstract CommitConfigRules: StagedRulesReplacement -> bool
    abstract RefreshCaches: unit -> unit
    /// Lockless build phase of a staged full cache refresh; None when not supported.
    abstract PrepareRefreshCaches: unit -> StagedCacheRefresh option
    /// Write-locked commit; false when a guard fails and a locked RefreshCaches is needed.
    abstract CommitRefreshCaches: StagedCacheRefresh -> bool
    abstract RefreshScriptedTypes: string list -> bool
    abstract RemoveScriptedTypes: string list -> bool
    /// Build deletion indexes/services against a filtered resource snapshot.
    abstract PrepareFileDeletion: string list * scripted: bool -> StagedFileDeletion option
    /// Guarded resource removal plus index/service publication.
    abstract CommitFileDeletion: StagedFileDeletion -> bool
    /// Lockless build phase of an incremental scripted-type refresh; None when not applicable.
    abstract PrepareScriptedTypes: string list * additionalSemanticChanged: bool -> StagedScriptedTypes option
    /// Write-locked swap phase; false when a guard fails and a full refresh is needed.
    abstract CommitScriptedTypes: StagedScriptedTypes -> bool
    abstract RefreshLocalisationCaches: unit -> unit
    abstract CleanupCache: Set<string> -> unit
    abstract InvalidateFileCache: string -> unit
    abstract ForceRecompute: unit -> unit
    abstract ForceDynamicParameterData: int * int -> int
    /// Force computed data only for the requested loaded files.
    abstract ForceDynamicParameterDataForFiles: string list -> int
    abstract GetInlineScriptCallers: string -> string list
    abstract RefreshInlineScriptCallers: string list -> string list
    abstract PrepareInlineScriptCallers: string list -> StagedInlineScriptCallers option
    abstract CommitInlineScriptCallers: StagedInlineScriptCallers -> bool
    abstract Types: unit -> Map<string, TypeDefInfo array>
    abstract TypeDefs: unit -> CWTools.Rules.TypeDefinition list
    abstract InfoAtPos: pos -> string -> string -> SymbolInformation option
    abstract OverrideModeAtPath: string -> CWTools.Rules.ConfigPriority option
    abstract OverrideModes: unit -> CWTools.Rules.ConfigPriority array
    abstract OverrideModesInfo: unit -> CWTools.Rules.ConfigOverrideModeInfo array
    abstract GetPossibleCodeEdits: string -> string -> range list
    abstract GetCodeEdits: string -> string -> (range seq * pos * string) list option
    abstract GetEventGraphData: GraphDataRequest
    abstract ScriptedTriggers: unit -> Effect list
    abstract ScriptedEffects: unit -> Effect list
    abstract ScriptedVariables: unit -> (string * string) list
    abstract StaticModifiers: unit -> StaticModifier array
    abstract ScopesAtPos: pos -> string -> string -> ScopeContext option
    abstract GetEmbeddedMetadata: unit -> CachedRuleMetadata

type IGame<'T when 'T :> ComputedData> =
    inherit IGame
    abstract AllEntities: unit -> struct (Entity * Lazy<'T>) seq
    abstract References: unit -> References<'T>
