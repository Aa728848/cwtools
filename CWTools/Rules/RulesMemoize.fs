module CWTools.Rules.RulesMemoize

open System
open System.Collections.Generic
open System.Collections.Frozen
open CWTools.Utilities.Utils
open CWTools.Process
open CWTools.Rules.RulesWrapper
open CWTools.Utilities
open CWTools.Utilities.Utils2
open CWTools.Utilities.StringResource

[<Sealed>]
type CompiledRuleBucket
    (
        nodeRules: NewRule array,
        leafRules: NewRule array,
        leafValueRules: NewRule array,
        valueClauseRules: NewRule array,
        nodeSpecific: Dictionary<StringToken, NewRule list>,
        leafSpecific: Dictionary<StringToken, NewRule list>
    ) =
    static let emptyNodeDict = Dictionary<StringToken, NewRule list>(0)
    static let emptyLeafDict = Dictionary<StringToken, NewRule list>(0)

    static member val Empty =
        CompiledRuleBucket([||], [||], [||], [||], emptyNodeDict, emptyLeafDict)

    member _.NodeRules = nodeRules
    member _.LeafRules = leafRules
    member _.LeafValueRules = leafValueRules
    member _.ValueClauseRules = valueClauseRules
    member _.NodeSpecific = nodeSpecific
    member _.LeafSpecific = leafSpecific

    member _.IsEmpty =
        nodeRules.Length = 0
        && leafRules.Length = 0
        && leafValueRules.Length = 0
        && valueClauseRules.Length = 0
        && nodeSpecific.Count = 0
        && leafSpecific.Count = 0

/// Overlay view combining a clause's own rules with shared pre-indexed alias buckets.
/// Preserves the exact enumeration order of eager expansion:
/// - specific maps (LIFO prepend): baseAliases (rev) -> own -> subtypedAliases (rev)
/// - generic arrays (FIFO append): subtypedAliases (fwd) -> own -> baseAliases (fwd)
[<Sealed>]
type CompiledRuleSet
    (
        own: CompiledRuleBucket,
        baseAliases: CompiledRuleBucket array,
        subtypedAliases: CompiledRuleBucket array
    ) =
    let hasAliases = baseAliases.Length > 0 || subtypedAliases.Length > 0
    let singleDirect =
        if own.IsEmpty && baseAliases.Length = 1 && subtypedAliases.Length = 0 then
            Some baseAliases.[0]
        elif own.IsEmpty && baseAliases.Length = 0 && subtypedAliases.Length = 1 then
            Some subtypedAliases.[0]
        elif not hasAliases then
            Some own
        else
            None

    member _.Own = own
    member _.BaseAliases = baseAliases
    member _.SubtypedAliases = subtypedAliases
    member _.SingleBucket = singleDirect

    member _.ContainsLeafKey(token: StringToken) =
        match singleDirect with
        | Some b -> b.LeafSpecific.ContainsKey token
        | None ->
            if own.LeafSpecific.ContainsKey token then
                true
            else
                let mutable found = false
                let mutable i = baseAliases.Length - 1
                while not found && i >= 0 do
                    if baseAliases.[i].LeafSpecific.ContainsKey token then found <- true
                    i <- i - 1
                let mutable j = subtypedAliases.Length - 1
                while not found && j >= 0 do
                    if subtypedAliases.[j].LeafSpecific.ContainsKey token then found <- true
                    j <- j - 1
                found

    member _.LeafSpecificKeys : seq<StringToken> =
        match singleDirect with
        | Some b -> b.LeafSpecific.Keys :> seq<_>
        | None ->
            seq {
                for i = baseAliases.Length - 1 downto 0 do
                    yield! baseAliases.[i].LeafSpecific.Keys
                yield! own.LeafSpecific.Keys
                for i = subtypedAliases.Length - 1 downto 0 do
                    yield! subtypedAliases.[i].LeafSpecific.Keys
            }

    member val LeafSuggestionCacheKey = obj ()
    member val NodeSuggestionCacheKey = obj ()

    member _.NodeSpecificKeys : seq<StringToken> =
        match singleDirect with
        | Some b -> b.NodeSpecific.Keys :> seq<_>
        | None ->
            seq {
                for i = baseAliases.Length - 1 downto 0 do
                    yield! baseAliases.[i].NodeSpecific.Keys
                yield! own.NodeSpecific.Keys
                for i = subtypedAliases.Length - 1 downto 0 do
                    yield! subtypedAliases.[i].NodeSpecific.Keys
            }

    member _.ForEachNodeCandidate(token: StringToken, action: NewRule -> unit) =
        match singleDirect with
        | Some b ->
            match b.NodeSpecific.TryGetValue token with
            | true, spec ->
                for j = 0 to spec.Length - 1 do action spec.[j]
            | false, _ -> ()
            let nr = b.NodeRules
            for j = 0 to nr.Length - 1 do action nr.[j]
        | None ->
            for i = baseAliases.Length - 1 downto 0 do
                match baseAliases.[i].NodeSpecific.TryGetValue token with
                | true, spec ->
                    for j = 0 to spec.Length - 1 do action spec.[j]
                | false, _ -> ()
            match own.NodeSpecific.TryGetValue token with
            | true, spec ->
                for j = 0 to spec.Length - 1 do action spec.[j]
            | false, _ -> ()
            for i = subtypedAliases.Length - 1 downto 0 do
                match subtypedAliases.[i].NodeSpecific.TryGetValue token with
                | true, spec ->
                    for j = 0 to spec.Length - 1 do action spec.[j]
                | false, _ -> ()
            for i = 0 to subtypedAliases.Length - 1 do
                let nr = subtypedAliases.[i].NodeRules
                for j = 0 to nr.Length - 1 do action nr.[j]
            let ownNr = own.NodeRules
            for j = 0 to ownNr.Length - 1 do action ownNr.[j]
            for i = 0 to baseAliases.Length - 1 do
                let nr = baseAliases.[i].NodeRules
                for j = 0 to nr.Length - 1 do action nr.[j]

    member _.ForEachLeafCandidate(token: StringToken, action: NewRule -> unit) =
        match singleDirect with
        | Some b ->
            match b.LeafSpecific.TryGetValue token with
            | true, spec ->
                for j = 0 to spec.Length - 1 do action spec.[j]
            | false, _ -> ()
            let lr = b.LeafRules
            for j = 0 to lr.Length - 1 do action lr.[j]
        | None ->
            for i = baseAliases.Length - 1 downto 0 do
                match baseAliases.[i].LeafSpecific.TryGetValue token with
                | true, spec ->
                    for j = 0 to spec.Length - 1 do action spec.[j]
                | false, _ -> ()
            match own.LeafSpecific.TryGetValue token with
            | true, spec ->
                for j = 0 to spec.Length - 1 do action spec.[j]
            | false, _ -> ()
            for i = subtypedAliases.Length - 1 downto 0 do
                match subtypedAliases.[i].LeafSpecific.TryGetValue token with
                | true, spec ->
                    for j = 0 to spec.Length - 1 do action spec.[j]
                | false, _ -> ()
            for i = 0 to subtypedAliases.Length - 1 do
                let lr = subtypedAliases.[i].LeafRules
                for j = 0 to lr.Length - 1 do action lr.[j]
            let ownLr = own.LeafRules
            for j = 0 to ownLr.Length - 1 do action ownLr.[j]
            for i = 0 to baseAliases.Length - 1 do
                let lr = baseAliases.[i].LeafRules
                for j = 0 to lr.Length - 1 do action lr.[j]

    member _.ForEachLeafValueRule(action: NewRule -> unit) =
        match singleDirect with
        | Some b ->
            let rs = b.LeafValueRules
            for j = 0 to rs.Length - 1 do action rs.[j]
        | None ->
            for i = 0 to subtypedAliases.Length - 1 do
                let rs = subtypedAliases.[i].LeafValueRules
                for j = 0 to rs.Length - 1 do action rs.[j]
            let ownRs = own.LeafValueRules
            for j = 0 to ownRs.Length - 1 do action ownRs.[j]
            for i = 0 to baseAliases.Length - 1 do
                let rs = baseAliases.[i].LeafValueRules
                for j = 0 to rs.Length - 1 do action rs.[j]

    member _.ForEachValueClauseRule(action: NewRule -> unit) =
        match singleDirect with
        | Some b ->
            let rs = b.ValueClauseRules
            for j = 0 to rs.Length - 1 do action rs.[j]
        | None ->
            for i = 0 to subtypedAliases.Length - 1 do
                let rs = subtypedAliases.[i].ValueClauseRules
                for j = 0 to rs.Length - 1 do action rs.[j]
            let ownRs = own.ValueClauseRules
            for j = 0 to ownRs.Length - 1 do action ownRs.[j]
            for i = 0 to baseAliases.Length - 1 do
                let rs = baseAliases.[i].ValueClauseRules
                for j = 0 to rs.Length - 1 do action rs.[j]

    member _.GetNodeCandidates(token: StringToken) : seq<NewRule> =
        match singleDirect with
        | Some b ->
            match b.NodeSpecific.TryGetValue token with
            | true, spec -> Seq.append spec b.NodeRules
            | false, _ -> b.NodeRules :> seq<_>
        | None ->
            seq {
                for i = baseAliases.Length - 1 downto 0 do
                    match baseAliases.[i].NodeSpecific.TryGetValue token with
                    | true, spec -> yield! spec
                    | false, _ -> ()
                match own.NodeSpecific.TryGetValue token with
                | true, spec -> yield! spec
                | false, _ -> ()
                for i = subtypedAliases.Length - 1 downto 0 do
                    match subtypedAliases.[i].NodeSpecific.TryGetValue token with
                    | true, spec -> yield! spec
                    | false, _ -> ()
                for i = 0 to subtypedAliases.Length - 1 do
                    yield! subtypedAliases.[i].NodeRules
                yield! own.NodeRules
                for i = 0 to baseAliases.Length - 1 do
                    yield! baseAliases.[i].NodeRules
            }

    member _.GetLeafCandidates(token: StringToken) : seq<NewRule> =
        match singleDirect with
        | Some b ->
            match b.LeafSpecific.TryGetValue token with
            | true, spec -> Seq.append spec b.LeafRules
            | false, _ -> b.LeafRules :> seq<_>
        | None ->
            seq {
                for i = baseAliases.Length - 1 downto 0 do
                    match baseAliases.[i].LeafSpecific.TryGetValue token with
                    | true, spec -> yield! spec
                    | false, _ -> ()
                match own.LeafSpecific.TryGetValue token with
                | true, spec -> yield! spec
                | false, _ -> ()
                for i = subtypedAliases.Length - 1 downto 0 do
                    match subtypedAliases.[i].LeafSpecific.TryGetValue token with
                    | true, spec -> yield! spec
                    | false, _ -> ()
                for i = 0 to subtypedAliases.Length - 1 do
                    yield! subtypedAliases.[i].LeafRules
                yield! own.LeafRules
                for i = 0 to baseAliases.Length - 1 do
                    yield! baseAliases.[i].LeafRules
            }

    member _.LeafValueRules : seq<NewRule> =
        match singleDirect with
        | Some b -> b.LeafValueRules :> seq<_>
        | None ->
            seq {
                for i = 0 to subtypedAliases.Length - 1 do
                    yield! subtypedAliases.[i].LeafValueRules
                yield! own.LeafValueRules
                for i = 0 to baseAliases.Length - 1 do
                    yield! baseAliases.[i].LeafValueRules
            }

    member _.ValueClauseRules : seq<NewRule> =
        match singleDirect with
        | Some b -> b.ValueClauseRules :> seq<_>
        | None ->
            seq {
                for i = 0 to subtypedAliases.Length - 1 do
                    yield! subtypedAliases.[i].ValueClauseRules
                yield! own.ValueClauseRules
                for i = 0 to baseAliases.Length - 1 do
                    yield! baseAliases.[i].ValueClauseRules
            }

type private MemoBucket<'T> =
    | Static of Lazy<'T>
    | BitMask64 of relevant: string array * cache: System.Collections.Concurrent.ConcurrentDictionary<uint64, 'T>
    | BitString of relevant: string array * cache: System.Collections.Concurrent.ConcurrentDictionary<string, 'T>

let private buildRuleBucket (arr1: NewRule array) (arr2: NewRule array) =
    if arr1.Length = 0 && arr2.Length = 0 then
        CompiledRuleBucket.Empty
    else
        let noderules = ResizeArray<NewRule>()
        let leafrules = ResizeArray<NewRule>()
        let leafvaluerules = ResizeArray<NewRule>()
        let valueclauserules = ResizeArray<NewRule>()
        let totalLen = arr1.Length + arr2.Length
        let cap = if totalLen > 16 then totalLen / 2 else 0
        let nodeSpecificMap = Dictionary<StringToken, NewRule list>(cap)
        let leafSpecificMap = Dictionary<StringToken, NewRule list>(cap)

        let inline addRule r =
            match r with
            | NodeRule(SpecificField(SpecificValue v), _), _ as x ->
                let mutable existing = Unchecked.defaultof<_>
                if nodeSpecificMap.TryGetValue(v.lower, &existing) then
                    nodeSpecificMap.[v.lower] <- x :: existing
                else
                    nodeSpecificMap.[v.lower] <- [ x ]
            | NodeRule _, _ as x -> noderules.Add(x)
            | LeafRule(SpecificField(SpecificValue v), _), _ as x ->
                let mutable existing = Unchecked.defaultof<_>
                if leafSpecificMap.TryGetValue(v.lower, &existing) then
                    leafSpecificMap.[v.lower] <- x :: existing
                else
                    leafSpecificMap.[v.lower] <- [ x ]
            | LeafRule _, _ as x -> leafrules.Add(x)
            | LeafValueRule _, _ as x -> leafvaluerules.Add(x)
            | ValueClauseRule _, _ as x -> valueclauserules.Add(x)
            | _ -> ()

        for i = 0 to arr1.Length - 1 do
            addRule arr1.[i]

        for i = 0 to arr2.Length - 1 do
            addRule arr2.[i]

        if
            noderules.Count = 0
            && leafrules.Count = 0
            && leafvaluerules.Count = 0
            && valueclauserules.Count = 0
            && nodeSpecificMap.Count = 0
            && leafSpecificMap.Count = 0
        then
            CompiledRuleBucket.Empty
        else
            CompiledRuleBucket(
                noderules.ToArray(),
                leafrules.ToArray(),
                leafvaluerules.ToArray(),
                valueclauserules.ToArray(),
                nodeSpecificMap,
                leafSpecificMap
            )

/// Shared memoized rules decomposition used by RuleValidationService and
/// InfoService. Pre-indexes each alias once per service so thousands of trigger,
/// effect, and modifier blocks share the same alias dictionaries without copying.
let memoizeRulesWith
    (rootRules: RulesWrapper)
    (subtypedRulesOf: NewRule array -> string list -> NewRule array)
    =
    let aliasBucketCache =
        System.Collections.Concurrent.ConcurrentDictionary<string, Lazy<CompiledRuleBucket>>(StringComparer.Ordinal)

    let getAliasBucket (aliasName: string) =
        let entry =
            aliasBucketCache.GetOrAdd(
                aliasName,
                fun name ->
                    Lazy<CompiledRuleBucket>(
                        (fun () ->
                            match rootRules.Aliases.TryFind name with
                            | Some aliasRules when aliasRules.Length > 0 -> buildRuleBucket aliasRules [||]
                            | _ -> CompiledRuleBucket.Empty),
                        System.Threading.LazyThreadSafetyMode.ExecutionAndPublication
                    )
            )
        entry.Value

    let collectAliasBuckets (arr: NewRule array) =
        let mutable list: ResizeArray<CompiledRuleBucket> | null = null

        for i = 0 to arr.Length - 1 do
            match fst arr.[i] with
            | LeafRule(AliasField a, _)
            | NodeRule(AliasField a, _) ->
                let bucket = getAliasBucket a
                if not bucket.IsEmpty then
                    if isNull list then list <- ResizeArray<CompiledRuleBucket>(2)
                    list.Add(bucket)
            | _ -> ()

        if isNull list then [||] else list.ToArray()

    let extractRelevantSubtypes (rules: NewRule array) =
        let mutable seen: HashSet<string> | null = null
        let mutable list: ResizeArray<string> | null = null

        for i = 0 to rules.Length - 1 do
            match fst rules.[i] with
            | SubtypeRule(key, _, _) ->
                if isNull seen then
                    seen <- HashSet<string>(StringComparer.Ordinal)
                    list <- ResizeArray<string>()

                if seen.Add(key) then
                    list.Add(key)
            | _ -> ()

        if isNull list then [||] else list.ToArray()

    let memFunction (rules: NewRule array) (subtypes: string list) =
        let subtypedrules = subtypedRulesOf rules subtypes
        let subtypedAliases = collectAliasBuckets subtypedrules
        let baseAliases = collectAliasBuckets rules
        let own = buildRuleBucket subtypedrules rules
        CompiledRuleSet(own, baseAliases, subtypedAliases)

    let dict =
        System.Collections.Concurrent.ConcurrentDictionary<NewRule array, MemoBucket<CompiledRuleSet>>(256, 256, HashIdentity.Reference)

    let buildBucket (rules: NewRule array) =
        let relevant = extractRelevantSubtypes rules

        if relevant.Length = 0 then
            Static(
                System.Lazy<_>(
                    (fun () -> memFunction rules []),
                    System.Threading.LazyThreadSafetyMode.PublicationOnly
                )
            )
        elif relevant.Length <= 64 then
            BitMask64(relevant, System.Collections.Concurrent.ConcurrentDictionary<uint64, _>())
        else
            BitString(relevant, System.Collections.Concurrent.ConcurrentDictionary<string, _>())

    let listContainsOrdinal (target: string) (items: string list) =
        let rec loop xs =
            match xs with
            | [] -> false
            | head :: tail -> if head = target then true else loop tail

        loop items

    fun (rules: NewRule array) (subtypes: string list) ->
        let bucket =
            match dict.TryGetValue(rules) with
            | true, existing -> existing
            | false, _ -> dict.GetOrAdd(rules, buildBucket)

        match bucket with
        | Static entry -> entry.Value
        | BitMask64(relevant, cache) ->
            let mutable mask = 0UL

            if not subtypes.IsEmpty then
                for i = 0 to relevant.Length - 1 do
                    if listContainsOrdinal relevant.[i] subtypes then
                        mask <- mask ||| (1UL <<< i)

            match cache.TryGetValue(mask) with
            | true, v -> v
            | _ ->
                let computed = memFunction rules subtypes
                cache.GetOrAdd(mask, computed)
        | BitString(relevant, cache) ->
            let chars = Array.zeroCreate<char> relevant.Length

            for i = 0 to relevant.Length - 1 do
                chars.[i] <- if listContainsOrdinal relevant.[i] subtypes then '1' else '0'

            let key = String(chars)

            match cache.TryGetValue(key) with
            | true, v -> v
            | _ ->
                let computed = memFunction rules subtypes
                cache.GetOrAdd(key, computed)
/// Completion values for a rule; shared by RuleValidationService, InfoService,
/// CompletionService and computeAliasKeyMap (previously four identical copies).
let ruleToCompletionListHelper
    (types: FrozenDictionary<string, PrefixOptimisedStringSet>)
    (enums: FrozenDictionary<string, string * PrefixOptimisedStringSet>)
    =
    function
    | LeafRule(SpecificField(SpecificValue x), _), _ -> seq { yield x.lower }
    | NodeRule(SpecificField(SpecificValue x), _), _ -> seq { yield x.lower }
    | LeafRule(NewField.TypeField(TypeType.Simple t), _), _
    | NodeRule(NewField.TypeField(TypeType.Simple t), _), _ ->
        match types.TryGetValue t with
        | true, s -> s.IdValues |> Seq.map _.lower
        | _ -> Seq.empty
    | LeafRule(NewField.TypeField(TypeType.Complex(p, t, suff)), _), _
    | NodeRule(NewField.TypeField(TypeType.Complex(p, t, suff)), _), _ ->
        match types.TryGetValue t with
        | true, s ->
            s.IdValues
            |> Seq.map (fun i ->
                let s = StringResource.stringManager.GetStringForID i.normal
                StringResource.stringManager.InternIdentifierToken(p + s + suff).lower)
        | _ -> Seq.empty
    | LeafRule(NewField.ValueField(Enum e), _), _
    | NodeRule(NewField.ValueField(Enum e), _), _ ->
        match enums.TryGetValue e with
        | true, (_, s) -> s.IdValues |> Seq.map _.lower
        | _ -> Seq.empty
    | _ -> Seq.empty
