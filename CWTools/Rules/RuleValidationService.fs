namespace CWTools.Rules

open System.Collections.Frozen
open System.Collections.Generic
open CWTools.Rules
open CWTools.Process.Localisation
open CWTools.Process
open CWTools.Rules.RulesWrapper
open CWTools.Utilities.Utils
open CWTools.Utilities.Utils2
open CWTools.Validation
open CWTools.Validation.ValidationCore
open CWTools.Utilities
open CWTools.Common
open System.IO
open System
open CWTools.Process.Scopes
open CWTools.Games
open CWTools.Utilities.StringResource
open CSharpHelpers

// let inline ruleValidationServiceCreator(rootRules : RootRule<_> list, typedefs : TypeDefinition<_> list , types : Collections.Map<string, StringSet>, enums : Collections.Map<string, StringSet>, localisation : (Lang * Collections.Set<string>) list, files : Collections.Set<string>, triggers : Map<string,Effect<_>,InsensitiveStringComparer>, effects : Map<string,Effect<_>,InsensitiveStringComparer>, anyScope, changeScope, (defaultContext : ScopeContext<_>), checkLocField :( (Lang * Collections.Set<string> )list -> bool -> string -> _ -> ValidationResult)) =
// let inline ruleValidationServiceCreator(rootRules : RootRule< ^T> list, typedefs : TypeDefinition<_> list , types : Collections.Map<string, StringSet>, enums : Collections.Map<string, StringSet>, localisation : (Lang * Collections.Set<string>) list, files : Collections.Set<string>, triggers : Map<string,Effect<_>,InsensitiveStringComparer>, effects : Map<string,Effect<_>,InsensitiveStringComparer>, anyScope, changeScope, (defaultContext : ScopeContext<_>), defaultLang) =
module internal RuleValidationHelpers =
    open CWTools.Parser

    let normalizeConditionalLeaf (leaf: Leaf) =
        let key = leaf.Key
        let keyIds = leaf.KeyId
        let metadata = stringManager.GetMetadataForID keyIds.lower
        let hasConditionalPrefix =
            metadata.startsWithSquareBracket && key.StartsWith("[[", StringComparison.Ordinal) && key.IndexOf(']') >= 0

        if not hasConditionalPrefix then
            key, keyIds, leaf
        else
            let prefixEnd = key.IndexOf(']')
            let key, keyIds =
                if prefixEnd >= 0 && prefixEnd + 1 < key.Length then
                    let real = key.Substring(prefixEnd + 1)
                    real, stringManager.InternIdentifierToken real
                else
                    key, keyIds

            let validationLeaf =
                match leaf.Value with
                | Value.String value ->
                    let text = value.GetString()
                    if text.Length > 1 && text.[text.Length - 1] = ']' && text.IndexOf '[' < 0 then
                        let stripped =
                            Value.String(
                                text.Substring(0, text.Length - 1)
                                |> stringManager.InternIdentifierToken
                            )
                        let copy = Leaf(key, stripped, leaf.Position, leaf.Operator)
                        copy.Trivia <- leaf.Trivia
                        copy
                    else
                        leaf
                | _ -> leaf

            key, keyIds, validationLeaf

type RuleValidationService
    (
        rootRules: RulesWrapper,
        typedefs: TypeDefinition list,
        types: FrozenDictionary<string, PrefixOptimisedStringSet>,
        enums: FrozenDictionary<string, string * PrefixOptimisedStringSet>,
        varMap: FrozenDictionary<string, PrefixOptimisedStringSet>,
        localisation: (Lang * Collections.Set<string>) array,
        files: FrozenSet<string>,
        links: EffectMap,
        valueTriggers: EffectMap,
        anyScope,
        changeScope: ChangeScope,
        defaultContext: ScopeContext,
        defaultLang,
        processLocalisation:
            Lang * Collections.Map<string, CWTools.Localisation.Entry> -> Lang * Collections.Map<string, LocEntry>,
        validateLocalisation: LocEntry -> ScopeContext -> ValidationResult,
        ?extendedConfigMetadata: ExtendedConfigMetadata,
        ?aliasKeyMapOverride: Map<string, HashSet<StringToken>>,
        ?scopeContextOverride: IClause -> ScopeContext -> ScopeContext option
    ) =

    let extendedConfigMetadata = defaultArg extendedConfigMetadata ExtendedConfigMetadata.empty
    let scopeContextOverride = defaultArg scopeContextOverride (fun _ _ -> None)
    let cancellationCheck = System.Threading.AsyncLocal<unit -> bool>()

    // Index TypeRules by name (case-insensitive, preserving entry order) so the
    // per-node validation hot path does not re-filter the full rules array.
    let typeRulesByName =
        rootRules.TypeRules
        |> Array.fold
            (fun (m: Map<string, _>) (name, rules) ->
                let key = name.ToLowerInvariant()
                match Map.tryFind key m with
                | Some existing -> Map.add key (Array.append existing [| rules |]) m
                | None -> Map.add key [| rules |] m)
            Map.empty

    let validationCancelled () =
        let check = cancellationCheck.Value
        not (isNull (box check)) && check ()

    let foldUntilCancelled (folder: 'State -> 'Item -> 'State) (state: 'State) (items: seq<'Item>) =
        let mutable result = state
        use iterator = items.GetEnumerator()
        let mutable keepGoing = not (validationCancelled ())

        while keepGoing && iterator.MoveNext() do
            result <- folder result iterator.Current
            keepGoing <- not (validationCancelled ())

        result

    let applyScopeContextOverride (node: IClause) (context: ScopeContext) =
        scopeContextOverride node context |> Option.defaultValue context

    let linkMap = links
    let valueTriggerMap = valueTriggers

    let typesMap = types //|> Map.toSeq |> PSeq.map (fun (k, s) -> k, StringSet.Create(InsensitiveStringComparer(), (s |> List.map fst))) |> Map.ofSeq
    let enumsMap = enums //|> Map.toSeq |> PSeq.map (fun (k, s) -> k, StringSet.Create(InsensitiveStringComparer(), s)) |> Map.ofSeq
    //let varMap = varMap |> Map.toSeq |> PSeq.map (fun (k, s) -> k, StringSet.Create(InsensitiveStringComparer(), s)) |> Map.ofSeq
    let varSet =
        varMap.TryFind "variable" |> Option.defaultValue (PrefixOptimisedStringSet())

    let wildCardLinks =
        linkMap.Values
        |> Seq.choose (function
            | :? ScopedEffect as e when e.IsWildCard -> Some e
            | _ -> None)
        |> List.ofSeq

    let defaultKeys =
        localisation
        |> Array.choose (fun (l, ks) -> if l = defaultLang then Some ks else None)
        |> Array.tryHead
        |> Option.defaultValue Set.empty

    let localisationKeys =
        localisation
        |> Array.choose (fun (l, ks) -> if l = defaultLang then None else Some(l, ks))

    let aliasKeyMap =
        match aliasKeyMapOverride with
        | Some precomputed -> precomputed
        | None ->
            rootRules.Aliases
            |> Map.toList
            |> List.map (fun (key, rules) -> key, (rules |> Seq.collect (RulesMemoize.ruleToCompletionListHelper types enums) |> HashSet<StringToken>))
            |> Map.ofList

    let memoizeRules =
        RulesMemoize.memoizeRulesWith
            rootRules
            (fun rules subtypes ->
                rules
                |> Array.collect (fun (r, o) ->
                    r
                    |> (function
                    | SubtypeRule(key, shouldMatch, cfs) ->
                        (if (not shouldMatch) <> List.contains key subtypes then
                             cfs
                         else
                             [||])
                    | x -> [||])))

    let p =
        { varMap = varMap
          enumsMap = enumsMap
          typesMap = typesMap
          databaseObjectTypes = extendedConfigMetadata.databaseObjectTypes
          linkMap = linkMap
          valueTriggerMap = valueTriggerMap
          varSet = varSet
          localisation = localisationKeys
          defaultLocalisation = defaultKeys
          files = files
          changeScope = changeScope
          anyScope = anyScope
          defaultLang = defaultLang
          wildcardLinks = wildCardLinks
          aliasKeys = aliasKeyMap
          processLocalisation = processLocalisation
          validateLocalisation = validateLocalisation }

    let checkQuotes (quoted: bool) (optionRequiredQuotes: bool) = quoted || (not optionRequiredQuotes)

    let checkForbiddenQuotedValues (severity: Severity) (options: Options) (valueId: StringTokens) (value: IKeyPos) =
        if options.forbiddenQuotedValues.IsEmpty || not valueId.quoted then
            OK
        else
            let key = stringManager.GetLowerStringForIDs valueId

            if options.forbiddenQuotedValues |> List.exists (fun v -> String.Equals(v, key, StringComparison.Ordinal)) then
                let original = stringManager.GetStringForIDs valueId
                let unquoted = original.Trim('"')

                Invalid(
                    nextInvalidId (),
                    [ inv
                        (ErrorCodes.CustomError
                            $"Quoted value %s{original} is not allowed here; use %s{unquoted} instead"
                            severity)
                        value ]
                )
            else
                OK

    /// Apply a block-level `forbid_quoted_values` option to all nested rules so
    /// every matching leaf/value inside the block is checked with the same list.
    let rec inheritForbiddenQuotedValues (forbidden: string list) ((rule, options): NewRule) : NewRule =
        let combined =
            forbidden @ options.forbiddenQuotedValues
            |> List.distinctBy (fun value -> value.ToLowerInvariant())

        let options = { options with forbiddenQuotedValues = combined }

        match rule with
        | NodeRule(left, children) -> NodeRule(left, children |> Array.map (inheritForbiddenQuotedValues combined)), options
        | ValueClauseRule children -> ValueClauseRule(children |> Array.map (inheritForbiddenQuotedValues combined)), options
        | SubtypeRule(name, shouldMatch, children) ->
            SubtypeRule(name, shouldMatch, children |> Array.map (inheritForbiddenQuotedValues combined)), options
        | LeafRule _
        | LeafValueRule _ -> rule, options

    let forbiddenQuotedRulesCache =
        System.Collections.Concurrent.ConcurrentDictionary<NewRule array, System.Collections.Concurrent.ConcurrentDictionary<string list, NewRule array>>(HashIdentity.Reference)

    let inheritForbiddenQuotedRules (forbidden: string list) (rules: NewRule array) =
        if forbidden.IsEmpty then
            rules
        else
            let byForbidden =
                forbiddenQuotedRulesCache.GetOrAdd(
                    rules,
                    fun _ -> System.Collections.Concurrent.ConcurrentDictionary<string list, NewRule array>()
                )

            byForbidden.GetOrAdd(forbidden, fun f -> rules |> Array.map (inheritForbiddenQuotedValues f))

    let dynamicTypePrefixValues (prefixField: string) (clause: IClause) =
        let inline cleanPrefixValue (value: string) =
            let value = value.Trim('"')

            if String.IsNullOrWhiteSpace value
               || String.Equals(value, "yes", StringComparison.OrdinalIgnoreCase)
               || String.Equals(value, "no", StringComparison.OrdinalIgnoreCase) then
                None
            else
                Some value

        let knownPrefixValues =
            match p.typesMap.TryFind prefixField with
            | Some values -> values.StringValues |> Seq.choose cleanPrefixValue |> Seq.toArray
            | None -> [||]

        let isKnownPrefixValue (value: string) =
            match p.typesMap.TryFind prefixField with
            | Some values -> values.Contains(value)
            | None -> false

        let selectPrefixValues (explicitPrefixValues: string array) =
            if explicitPrefixValues.Length = 0 then
                knownPrefixValues |> Seq.ofArray
            elif knownPrefixValues.Length > 0
                 && (explicitPrefixValues |> Array.exists (isKnownPrefixValue >> not)) then
                knownPrefixValues |> Seq.ofArray
            else
                explicitPrefixValues |> Seq.ofArray

        let nodeValues =
            clause.Nodes
            |> Seq.filter (fun node -> String.Equals(node.Key, prefixField, StringComparison.OrdinalIgnoreCase))
            |> Seq.collect (fun node ->
                seq {
                    yield! node.LeafValues |> Seq.choose (fun value -> cleanPrefixValue (value.Value.ToRawString()))
                    yield! node.Leaves |> Seq.choose (fun leaf -> cleanPrefixValue (leaf.Value.ToRawString()))
                })
            |> Seq.toArray

        let leafValues =
            clause.Leaves
            |> Seq.choose (fun leaf ->
                if String.Equals(leaf.Key, prefixField, StringComparison.OrdinalIgnoreCase) then
                    Some(leaf.Value.ToRawString().Trim('"'))
                else
                    None)
            |> Seq.toArray

        let explicitNo =
            leafValues |> Array.exists (fun value -> String.Equals(value, "no", StringComparison.OrdinalIgnoreCase))

        let explicitLeafPrefixes =
            leafValues |> Array.choose cleanPrefixValue

        if explicitNo then
            Seq.empty
        elif nodeValues.Length > 0 then
            selectPrefixValues nodeValues
        elif explicitLeafPrefixes.Length > 0 then
            selectPrefixValues explicitLeafPrefixes
        else
            knownPrefixValues |> Seq.ofArray

    let checkFieldWithDynamicTypeOptions
        (ctx: RuleContext)
        (options: Options)
        (field: NewField)
        (keyIDs: StringTokens)
        (leafornode: IKeyPos)
        (parent: IClause)
        (severity: Severity)
        =
        let direct =
            match field with
            | FilepathField(prefix, extension) when options.fileExtensions.Length > 0 ->
                FieldValidators.checkFilepathField
                    p.files
                    keyIDs
                    prefix
                    extension
                    options.fileExtensions
                    leafornode
                    severity
                    OK
            | _ -> FieldValidators.checkField p severity ctx field keyIDs leafornode OK

        match direct, field with
        | OK, _ -> OK
        | Invalid _, TypeField typeType ->
            let value = stringManager.GetStringForIDs(keyIDs).Trim('"')

            let prefixedValueExists =
                options.typePrefixFrom
                |> Option.exists (fun prefixField ->
                    dynamicTypePrefixValues prefixField parent
                    |> Seq.exists (fun prefix ->
                        let candidate = stringManager.InternIdentifierToken($"%s{prefix}_%s{value}")
                        FieldValidators.checkTypeFieldNE p.typesMap typeType candidate))

            let suffixPatternValueExists =
                FieldValidators.checkTypeFieldSuffixPatternNE p.typesMap typeType keyIDs options.typeSuffixPatterns

            if prefixedValueExists || suffixPatternValueExists then OK else direct
        | _ -> direct


    let isScopeTypeId = stringManager.InternIdentifierToken "is_scope_type"

    let isNonConjunctiveBlock (key: string) =
        String.Equals(key, "OR", StringComparison.OrdinalIgnoreCase)
        || String.Equals(key, "NOR", StringComparison.OrdinalIgnoreCase)
        || String.Equals(key, "NOT", StringComparison.OrdinalIgnoreCase)
        || String.Equals(key, "NAND", StringComparison.OrdinalIgnoreCase)
        || String.Equals(key, "calc_true_if", StringComparison.OrdinalIgnoreCase)

    let rec applyClauseField
        (enforceCardinality: bool)
        (nodeSeverity: Severity option)
        (ctx: RuleContext)
        (rules: NewRule array)
        (startNode: IClause)
        errors
        =
        let severity =
            nodeSeverity
            |> Option.defaultValue (if ctx.warningOnly then Severity.Warning else Severity.Error)
        let compiledRules = memoizeRules rules ctx.subtypes
        let allChildren = startNode.AllArray
        let childCount = allChildren.Length

        // Single-pass zero-allocation scan over AllArray for macro / conditional markers.
        let mutable hasConditionalBranch = false
        let mutable hasMacro = (stringManager.GetMetadataForID startNode.KeyId.lower).containsDoubleDollar
        let mutable scanIdx = 0

        while (not hasConditionalBranch || not hasMacro) && scanIdx < childCount do
            match allChildren.[scanIdx] with
            | LeafValueC lv ->
                let text = lv.ValueText
                if not hasConditionalBranch && (text.StartsWith("[[", StringComparison.Ordinal) || text.StartsWith("\\[", StringComparison.Ordinal)) then
                    hasConditionalBranch <- true
                    hasMacro <- true
                elif not hasMacro && (
                    text.StartsWith("$", StringComparison.Ordinal)
                    || text = "=" || text = "<" || text = ">" || text = "<=" || text = ">=" || text = "!=" || text = "==" || text = "?=") then
                    hasMacro <- true
            | NodeC n ->
                let md = stringManager.GetMetadataForID n.KeyId.lower
                if not hasConditionalBranch && md.startsWithSquareBracket && n.Key.StartsWith("[[", StringComparison.Ordinal) then
                    hasConditionalBranch <- true
                    hasMacro <- true
                elif not hasMacro && md.containsDoubleDollar then
                    hasMacro <- true
            | LeafC l ->
                let md = stringManager.GetMetadataForID l.KeyId.lower
                if not hasConditionalBranch && md.startsWithSquareBracket && l.Key.StartsWith("[[", StringComparison.Ordinal) then
                    hasConditionalBranch <- true
                    hasMacro <- true
                elif not hasMacro && md.containsDoubleDollar then
                    hasMacro <- true
            | _ -> ()

            scanIdx <- scanIdx + 1

        // 在合取语义的触发器块中，若显式使用 `is_scope_type = <scope>` 进行运行时类型守卫，
        // 则将当前块的校验作用域窄化为对应具体作用域，避免多态 from/target 产生误报。
        let ctx =
            if not hasConditionalBranch
               && compiledRules.ContainsLeafKey isScopeTypeId.lower
               && not (isNonConjunctiveBlock startNode.Key) then
                let mutable matchedScope: Scope option = None
                let mutable matchedCount = 0

                for i = 0 to childCount - 1 do
                    match allChildren.[i] with
                    | LeafC leaf when leaf.Operator = CWTools.Parser.Types.Operator.Equals ->
                        let _, keyIds, validationLeaf = RuleValidationHelpers.normalizeConditionalLeaf leaf

                        if keyIds.lower = isScopeTypeId.lower then
                            matchedCount <- matchedCount + 1

                            if matchedCount = 1 then
                                let token = validationLeaf.ValueText.Trim('"')

                                match scopeManager.TryParseScope token with
                                | Some s when s <> anyScope && s <> scopeManager.InvalidScope ->
                                    matchedScope <- Some s
                                | _ -> ()
                    | _ -> ()

                match matchedCount, matchedScope with
                | 1, Some narrowed ->
                    { ctx with
                        scopes =
                            { ctx.scopes with
                                Scopes = narrowed :: ctx.scopes.PopScope } }
                | _ -> ctx
            else
                ctx

        let inline valueFun innerErrors (leaf: Leaf) =
            let key, keyIds, validationLeaf = RuleValidationHelpers.normalizeConditionalLeaf leaf

            let inline createDefault () =
                // 跳过以 @ 开头的变量引用，以及 key 中包含 $...$ 参数模式的条目
                // 如果通过 inline_script 参数注入了代码块而变成了 key，则跳过（含有 "=" 或 "{"）或者被替换为空字符串
                let isExpandedSnippet = key = "" || key.Contains('=') || key.Contains('{') || key.Contains('}')
                if enforceCardinality && not hasMacro && (leaf.Key.[0] <> '@')
                   && not isExpandedSnippet
                   && not (stringManager.GetMetadataForID keyIds.lower).containsDoubleDollar then
                    let suggestion =
                        compiledRules.LeafSpecificKeys
                        |> Seq.map (fun id -> stringManager.GetStringForID id)
                        |> NameSuggestion.didYouMeanCached compiledRules.LeafSuggestionCacheKey key

                    inv
                        (ErrorCodes.ConfigRulesUnexpectedPropertyNode
                            $"%s{key} is unexpected in %s{startNode.Key}%s{suggestion}"
                            severity)
                        leaf
                    <&&&> innerErrors

                else
                    innerErrors

            let mutable foundOK = false
            let mutable any = false
            let mutable res = innerErrors
            let quoted = leaf.KeyId.quoted

            let inline tryLeafRule (rule: NewRule) =
                match rule with
                | LeafRule(l, r), o when
                    checkQuotes quoted o.keyRequiredQuotes
                    && FieldValidators.checkLeftField p Severity.Error ctx l keyIds ->
                    let x = applyLeafRule startNode ctx o l r validationLeaf res
                    if x.Equals res then
                        foundOK <- true
                    else
                        any <- true
                    res <- x
                | _ -> ()

            let inline tryLeafList (items: NewRule list) =
                let mutable cur = items
                while not foundOK && not cur.IsEmpty do
                    tryLeafRule cur.Head
                    cur <- cur.Tail

            let inline tryLeafArr (arr: NewRule array) =
                let mutable i = 0
                while not foundOK && i < arr.Length do
                    tryLeafRule arr.[i]
                    i <- i + 1

            let inline tryLeafBucketSpec (b: RulesMemoize.CompiledRuleBucket) =
                let mutable spec = Unchecked.defaultof<_>
                if b.LeafSpecific.TryGetValue(keyIds.lower, &spec) then
                    tryLeafList spec

            match compiledRules.SingleBucket with
            | Some b ->
                tryLeafBucketSpec b
                if not foundOK then tryLeafArr b.LeafRules
            | None ->
                let baseAliases = compiledRules.BaseAliases
                let subtypedAliases = compiledRules.SubtypedAliases
                let mutable i = baseAliases.Length - 1
                while not foundOK && i >= 0 do
                    tryLeafBucketSpec baseAliases.[i]
                    i <- i - 1
                if not foundOK then tryLeafBucketSpec compiledRules.Own
                let mutable j = subtypedAliases.Length - 1
                while not foundOK && j >= 0 do
                    tryLeafBucketSpec subtypedAliases.[j]
                    j <- j - 1
                let mutable k = 0
                while not foundOK && k < subtypedAliases.Length do
                    tryLeafArr subtypedAliases.[k].LeafRules
                    k <- k + 1
                if not foundOK then tryLeafArr compiledRules.Own.LeafRules
                let mutable m = 0
                while not foundOK && m < baseAliases.Length do
                    tryLeafArr baseAliases.[m].LeafRules
                    m <- m + 1

            if foundOK then innerErrors
            elif not any then createDefault ()
            else
                (merger innerErrors res)
                |> Option.map (fun e -> e <&&&> innerErrors)
                |> Option.defaultValue innerErrors

        let tryAliasParameterRules (parameterRules: NewRule array) =
            let isAliasParameterComparisonValueRule ((ruleType, _): NewRule) =
                let isComparisonKey (key: StringTokens) =
                    match stringManager.GetStringForID key.normal with
                    | "percentage"
                    | "amount"
                    | "distance"
                    | "count"
                    | "steps"
                    | "value" -> true
                    | _ -> false

                match ruleType with
                | LeafRule(SpecificField(SpecificValue key), _)
                | NodeRule(SpecificField(SpecificValue key), _) -> isComparisonKey key
                | _ -> false

            let rec collectMarkers ((ruleType, _): NewRule) =
                seq {
                    match ruleType with
                    | LeafValueRule(AliasParamsField(aliasName, selectorField)) -> yield aliasName, selectorField
                    | LeafRule(AliasParamsField(aliasName, selectorField), _)
                    | LeafRule(_, AliasParamsField(aliasName, selectorField))
                    | NodeRule(AliasParamsField(aliasName, selectorField), _) ->
                        yield aliasName, selectorField
                    | NodeRule(_, rules)
                    | ValueClauseRule rules
                    | SubtypeRule(_, _, rules) ->
                        yield! rules |> Seq.collect collectMarkers
                    | _ -> ()
                }

            let trySelectedAliasRules aliasName selectedAlias =
                rootRules.Aliases.TryFind aliasName
                |> Option.bind (fun rules ->
                    let inheritAliasContextOptions (aliasOptions: Options) ((ruleType, options): NewRule) =
                        ruleType,
                        { options with
                            pushScope = options.pushScope |> Option.orElse aliasOptions.pushScope
                            replaceScopes = options.replaceScopes |> Option.orElse aliasOptions.replaceScopes }

                    let selectedRules =
                        rules
                        |> Array.choose (function
                            | NodeRule(SpecificField(SpecificValue key), rules), options when
                                String.Equals(
                                    stringManager.GetStringForID key.normal,
                                    selectedAlias,
                                    StringComparison.OrdinalIgnoreCase
                                )
                                ->
                                Some(rules |> Array.map (inheritAliasContextOptions options))
                            | _ -> None)
                        |> Array.collect id
                        |> Array.filter (isAliasParameterComparisonValueRule >> not)

                    if selectedRules.Length = 0 then None else Some selectedRules)

            parameterRules
            |> Seq.collect collectMarkers
            |> Seq.tryPick (fun (aliasName, selectorField) ->
                let selectedAlias = startNode.TagText selectorField

                if String.IsNullOrWhiteSpace selectedAlias then
                    None
                else
                    trySelectedAliasRules aliasName selectedAlias)

        let inline nodeFun innerErrors (node: Node) =
            let key = node.Key
            let keyIds = node.KeyId

            let key, keyIds =
                let metadata = (stringManager.GetMetadataForID keyIds.lower)
                if metadata.startsWithSquareBracket && key.StartsWith("[[", StringComparison.Ordinal) && key.IndexOf(']') >= 0 then
                    let prefixEnd = key.IndexOf(']')
                    if prefixEnd >= 0 && prefixEnd + 1 < key.Length then
                        let real = key.Substring(prefixEnd + 1)
                        real, stringManager.InternIdentifierToken real
                    else
                        key, keyIds
                else
                    key, keyIds

            let createDefault () =
                // 跳过 key 中包含 $...$ 参数模式的条目（如 inline_script 模板中的参数化键）
                // 同样跳过展开的代码块或被替换为空字符串的参数
                let isExpandedSnippet = key = "" || key.Contains('=') || key.Contains('{') || key.Contains('}')
                if enforceCardinality && not hasMacro
                   && not isExpandedSnippet
                   && not (stringManager.GetMetadataForID keyIds.lower).containsDoubleDollar then
                    let suggestion =
                        compiledRules.NodeSpecificKeys
                        |> Seq.map (fun id -> stringManager.GetStringForID id)
                        |> NameSuggestion.didYouMeanCached compiledRules.NodeSuggestionCacheKey key

                    inv
                        (ErrorCodes.ConfigRulesUnexpectedPropertyLeaf
                            $"%s{key} is unexpected in %s{startNode.Key}%s{suggestion}"
                            severity)
                        node
                    <&&&> innerErrors
                else
                    innerErrors

            let mutable foundOK = false
            let mutable any = false
            let mutable res = innerErrors
            let quoted = node.KeyId.quoted
            let isParametersNode = String.Equals(node.Key, "parameters", StringComparison.OrdinalIgnoreCase)

            let inline tryNodeRule (rule: NewRule) =
                match rule with
                | NodeRule(l, r), o when
                    checkQuotes quoted o.keyRequiredQuotes
                    && FieldValidators.checkLeftField p Severity.Error ctx l keyIds ->
                    let effectiveRules =
                        if isParametersNode then
                            tryAliasParameterRules r
                            |> Option.map (fun aliasRules -> Array.append aliasRules r)
                            |> Option.defaultValue r
                        else
                            r

                    let x = applyNodeRule enforceCardinality ctx o l effectiveRules node res
                    if x.Equals res then
                        foundOK <- true
                    else
                        any <- true
                    res <- x
                | _ -> ()

            let inline tryNodeList (items: NewRule list) =
                let mutable cur = items
                while not foundOK && not cur.IsEmpty do
                    tryNodeRule cur.Head
                    cur <- cur.Tail

            let inline tryNodeArr (arr: NewRule array) =
                let mutable i = 0
                while not foundOK && i < arr.Length do
                    tryNodeRule arr.[i]
                    i <- i + 1

            let inline tryNodeBucketSpec (b: RulesMemoize.CompiledRuleBucket) =
                let mutable spec = Unchecked.defaultof<_>
                if b.NodeSpecific.TryGetValue(keyIds.lower, &spec) then
                    tryNodeList spec

            match compiledRules.SingleBucket with
            | Some b ->
                tryNodeBucketSpec b
                if not foundOK then tryNodeArr b.NodeRules
            | None ->
                let baseAliases = compiledRules.BaseAliases
                let subtypedAliases = compiledRules.SubtypedAliases
                let mutable i = baseAliases.Length - 1
                while not foundOK && i >= 0 do
                    tryNodeBucketSpec baseAliases.[i]
                    i <- i - 1
                if not foundOK then tryNodeBucketSpec compiledRules.Own
                let mutable j = subtypedAliases.Length - 1
                while not foundOK && j >= 0 do
                    tryNodeBucketSpec subtypedAliases.[j]
                    j <- j - 1
                let mutable k = 0
                while not foundOK && k < subtypedAliases.Length do
                    tryNodeArr subtypedAliases.[k].NodeRules
                    k <- k + 1
                if not foundOK then tryNodeArr compiledRules.Own.NodeRules
                let mutable m = 0
                while not foundOK && m < baseAliases.Length do
                    tryNodeArr baseAliases.[m].NodeRules
                    m <- m + 1

            if foundOK then innerErrors
            elif not any then createDefault ()
            else res

        let inline leafValueFun innerErrors (leafvalue: LeafValue) =
            let createDefault () =
                // 当通过 inline_script 参数展开复杂代码块（如 A = "give_specimen = { key = tallboy }"）时，
                // 该代码块在 AST 中会被当作普通字符串（LeafValue）保存，而不是被重新解析为 Node。
                // 此时，文本中包含 "=" 或 "{"，或者被替换为空字符串，我们应该跳过它是 "unexpected in xx" 的报错。
                let valText = leafvalue.ValueText
                let isExpandedSnippet = valText = "" || valText.Contains('=') || valText.Contains('{') || valText.Contains('}')
                
                if
                    enforceCardinality
                    && not hasMacro
                    && not isExpandedSnippet
                    && not (stringManager.GetMetadataForID leafvalue.ValueId.lower).startsWithSquareBracket
                then
                    inv
                        (ErrorCodes.ConfigRulesUnexpectedPropertyLeafValue
                            $"%s{leafvalue.Key} is unexpected in %s{startNode.Key}"
                            severity)
                        leafvalue
                    <&&&> innerErrors
                else
                    innerErrors

            compiledRules.LeafValueRules
            |> Seq.filter (function
                | LeafValueRule l, o -> FieldValidators.checkLeftField p Severity.Error ctx l leafvalue.ValueId
                | _ -> false)
            |> (fun rs ->
                lazyErrorMerge
                    rs
                    (function
                    | (LeafValueRule l, o) -> applyLeafValueRule ctx o l leafvalue
                    | _ -> failwith "Unexpected")
                    createDefault
                    innerErrors
                    true)

        let inline valueClauseFun innerErrors (valueclause: ValueClause) =
            let createDefault () =
                if enforceCardinality && not hasMacro then
                    inv
                        (ErrorCodes.ConfigRulesUnexpectedPropertyValueClause
                            $"Unexpected clause in %s{startNode.Key}"
                            severity)
                        valueclause
                    <&&&> innerErrors
                else
                    innerErrors

            compiledRules.ValueClauseRules
            |> (fun rs ->
                lazyErrorMerge
                    rs
                    (function
                    | (ValueClauseRule r, o) -> applyValueClauseRule enforceCardinality ctx o r valueclause
                    | _ -> failwith "Unexpected")
                    createDefault
                    innerErrors
                    true)

        let countUnmatchedTypeFieldCandidates childKind =
            let mutable count = 0

            for i = 0 to childCount - 1 do
                let mutable keyIds = Unchecked.defaultof<StringTokens>
                let mutable matchesKind = false

                match childKind, allChildren.[i] with
                | 0, NodeC child ->
                    keyIds <- child.KeyId
                    matchesKind <- true
                | 1, LeafC leaf ->
                    keyIds <- leaf.KeyId
                    matchesKind <- true
                | 2, LeafValueC leafValue ->
                    keyIds <- leafValue.ValueId
                    matchesKind <- true
                | _ -> ()

                if matchesKind then
                    let mutable matchedAnyRule = false
                    let mutable ruleIndex = 0

                    while not matchedAnyRule && ruleIndex < rules.Length do
                        match childKind, rules.[ruleIndex] with
                        | 0, (NodeRule(l, _), _)
                        | 1, (LeafRule(l, _), _)
                        | 2, (LeafValueRule(l), _) ->
                            matchedAnyRule <- FieldValidators.checkLeftField p Severity.Error ctx l keyIds
                        | _ -> ()

                        ruleIndex <- ruleIndex + 1

                    if not matchedAnyRule then
                        count <- count + 1

            count

        let shouldReportMissing field total minimum childKind =
            match field with
            | TypeField typeType ->
                let hasDifferentTypeField =
                    rules
                    |> Array.exists (fun rule ->
                        match rule with
                        | NodeRule(TypeField other, _), _
                        | LeafRule(TypeField other, _), _
                        | LeafValueRule(TypeField other), _ -> other <> typeType
                        | _ -> false)

                // Only variants of one TypeField share unmatched candidates; different required types still report missing.
                // The unmatched key retains its own diagnostic instead of also reporting that TypeField as absent.
                hasDifferentTypeField
                || minimum > total + countUnmatchedTypeFieldCandidates childKind
            | _ -> true

        let inline checkCardinality (clause: IClause) innerErrors (rule: NewRule) =
            let _, ruleOpts = rule
            if ruleOpts.min <= 0 && ruleOpts.max >= childCount then
                innerErrors
            else
            match rule with
            | NodeRule(SpecificField(SpecificValue key), _), opts
            | LeafRule(SpecificField(SpecificValue key), _), opts ->
                let mutable total = 0
                let targetLower = key.lower
                for i = 0 to childCount - 1 do
                    match allChildren.[i] with
                    | LeafC leaf when leaf.KeyId.lower = targetLower -> total <- total + 1
                    | NodeC child when child.KeyId.lower = targetLower -> total <- total + 1
                    | _ -> ()

                if opts.min > total && not hasMacro then
                    let minSeverity =
                        if opts.strictMin then
                            (opts.severity |> Option.defaultValue severity)
                        else
                            Severity.Warning

                    inv
                        (ErrorCodes.ConfigRulesWrongNumber
                            $"Missing %s{StringResource.stringManager.GetStringForID key.normal}, expecting at least %i{opts.min}"
                            minSeverity)
                        clause
                    <&&&> innerErrors
                else if opts.max < total && not hasConditionalBranch then
                    inv
                        (ErrorCodes.ConfigRulesWrongNumber
                            $"Too many %s{stringManager.GetStringForID key.normal}, expecting at most %i{opts.max}"
                            Severity.Warning)
                        clause
                    <&&&> innerErrors
                else
                    innerErrors
            | NodeRule(AliasField _, _), _
            | LeafRule(AliasField _, _), _
            | LeafValueRule(AliasField _), _
            | LeafValueRule(AliasParamsField _), _ -> innerErrors
            | NodeRule(l, _), opts ->
                let total =
                    clause.Nodes
                    |> Seq.sumBy (fun child ->
                        if FieldValidators.checkLeftField p Severity.Error ctx l child.KeyId then
                            1
                        else
                            0)

                if opts.min > total && not hasMacro && shouldReportMissing l total opts.min 0 then
                    let minSeverity =
                        if opts.strictMin then
                            (opts.severity |> Option.defaultValue severity)
                        else
                            Severity.Warning

                    inv
                        (ErrorCodes.ConfigRulesWrongNumber $"Missing {l}, expecting at least %i{opts.min}" minSeverity)
                        clause
                    <&&&> innerErrors
                else if opts.max < total && not hasConditionalBranch then
                    inv
                        (ErrorCodes.ConfigRulesWrongNumber
                            $"Too many n {l}, expecting at most %i{opts.max}"
                            Severity.Warning)
                        clause
                    <&&&> innerErrors
                else
                    innerErrors
            | LeafRule(l, r), opts ->
                let total =
                    clause.Leaves
                    |> Seq.sumBy (fun leaf ->
                        if FieldValidators.checkLeftField p Severity.Error ctx l leaf.KeyId then
                            1
                        else
                            0)

                if opts.min > total && not hasMacro && shouldReportMissing l total opts.min 1 then
                    let minSeverity =
                        if opts.strictMin then
                            (opts.severity |> Option.defaultValue severity)
                        else
                            Severity.Warning

                    inv
                        (ErrorCodes.ConfigRulesWrongNumber $"Missing {l}, expecting at least %i{opts.min}" minSeverity)
                        clause
                    <&&&> innerErrors
                else if opts.max < total && not hasConditionalBranch then
                    inv
                        (ErrorCodes.ConfigRulesWrongNumber
                            $"Too many l {l} {r}, expecting at most %i{opts.max}"
                            Severity.Warning)
                        clause
                    <&&&> innerErrors
                else
                    innerErrors
            | LeafValueRule(l), opts ->
                let total =
                    clause.LeafValues
                    |> Seq.sumBy (fun leafValue ->
                        if FieldValidators.checkLeftField p Severity.Error ctx l leafValue.ValueId then
                            1
                        else
                            0)

                if opts.min > total && not hasMacro && shouldReportMissing l total opts.min 2 then
                    let minSeverity =
                        if opts.strictMin then
                            (opts.severity |> Option.defaultValue severity)
                        else
                            Severity.Warning

                    inv
                        (ErrorCodes.ConfigRulesWrongNumber $"Missing {l}, expecting at least %i{opts.min}" minSeverity)
                        clause
                    <&&&> innerErrors
                else if opts.max < total && not hasConditionalBranch then
                    inv
                        (ErrorCodes.ConfigRulesWrongNumber
                            $"Too many lv {l}, expecting at most %i{opts.max}"
                            Severity.Warning)
                        clause
                    <&&&> innerErrors
                else
                    innerErrors
            | ValueClauseRule _, opts ->
                let total = clause.ValueClauses |> Seq.length

                if opts.min > total && not hasMacro then
                    let minSeverity =
                        if opts.strictMin then
                            (opts.severity |> Option.defaultValue severity)
                        else
                            Severity.Warning

                    inv
                        (ErrorCodes.ConfigRulesWrongNumber
                            $"Missing clause, expecting at least %i{opts.min}"
                            minSeverity)
                        clause
                    <&&&> innerErrors
                else if opts.max < total && not hasConditionalBranch then
                    inv
                        (ErrorCodes.ConfigRulesWrongNumber
                            $"Too many clauses, expecting at most %i{opts.max}"
                            Severity.Warning)
                        clause
                    <&&&> innerErrors
                else
                    innerErrors
            | _ -> innerErrors

        let mutable accErrors = errors
        let mutable keepGoing = not (validationCancelled ())
        let mutable i = 0
        while keepGoing && i < childCount do
            match allChildren.[i] with
            | LeafC l ->
                accErrors <- valueFun accErrors l
                keepGoing <- not (validationCancelled ())
            | _ -> ()
            i <- i + 1
        i <- 0
        while keepGoing && i < childCount do
            match allChildren.[i] with
            | NodeC n ->
                accErrors <- nodeFun accErrors n
                keepGoing <- not (validationCancelled ())
            | _ -> ()
            i <- i + 1
        i <- 0
        while keepGoing && i < childCount do
            match allChildren.[i] with
            | LeafValueC lv ->
                accErrors <- leafValueFun accErrors lv
                keepGoing <- not (validationCancelled ())
            | _ -> ()
            i <- i + 1
        i <- 0
        while keepGoing && i < childCount do
            match allChildren.[i] with
            | ValueClauseC vc ->
                accErrors <- valueClauseFun accErrors vc
                keepGoing <- not (validationCancelled ())
            | _ -> ()
            i <- i + 1
        i <- 0
        while keepGoing && i < rules.Length do
            accErrors <- checkCardinality startNode accErrors rules.[i]
            keepGoing <- not (validationCancelled ())
            i <- i + 1
        accErrors

    and applyValueField severity (vt: CWTools.Rules.ValueType) (leaf: Leaf) =
        FieldValidators.checkValidValue varMap enumsMap localisation severity vt leaf.ValueId leaf

    and applyLeafValueRule (ctx: RuleContext) (options: Options) (rule: NewField) (leafvalue: LeafValue) errors =
        let severity =
            options.severity
            |> Option.defaultValue (if ctx.warningOnly then Severity.Warning else Severity.Error)
        // let errors = OK
        (match rule with
         | FilepathField(prefix, extension) when options.fileExtensions.Length > 0 ->
             FieldValidators.checkFilepathField
                 p.files
                 leafvalue.ValueId
                 prefix
                 extension
                 options.fileExtensions
                 leafvalue
                 severity
                 errors
         | _ -> FieldValidators.checkField p severity ctx rule leafvalue.ValueId leafvalue errors)
        <&&> (if checkQuotes leafvalue.ValueId.quoted options.valueRequiredQuotes then
                  OK
              else
                  Invalid(
                      nextInvalidId (),
                      [ inv (ErrorCodes.CustomError "This value is expected to be quoted" Severity.Error) leafvalue ]
                  ))
        <&&> checkForbiddenQuotedValues severity options leafvalue.ValueId leafvalue

    and applyLeafRule
        (parent: IClause)
        (ctx: RuleContext)
        (options: Options)
        (leftRule: NewField)
        (rightRule: NewField)
        (leaf: Leaf)
        errors
        =
        ((FieldValidators.checkField p Severity.Error ctx leftRule leaf.KeyId leaf OK)
         <&%&> (let severity =
                    options.severity
                    |> Option.defaultValue (if ctx.warningOnly then Severity.Warning else Severity.Error)
                // let errors = OK
                (match options.requiredScopes with
                 | [] -> OK
                 | xs ->
                     match ctx.scopes.CurrentScope with
                     | x when x = anyScope -> OK
                     | s ->
                         if List.exists (fun x -> s.IsOfScope x) xs then
                             OK
                         else
                             Invalid(
                                 nextInvalidId (),
                                 [ inv
                                       (ErrorCodes.ConfigRulesRuleWrongScope
                                           (s.ToString())
                                           (xs |> List.map (fun f -> f.ToString()) |> String.concat ", ")
                                           leaf.Key)
                                       leaf ]
                             ))
                <&&> (if checkQuotes leaf.ValueId.quoted options.valueRequiredQuotes then
                          OK
                      else
                          Invalid(
                              nextInvalidId (),
                              [ inv (ErrorCodes.CustomError "This value is expected to be quoted" Severity.Error) leaf ]
                          ))
                <&&> checkForbiddenQuotedValues severity options leaf.ValueId leaf
                <&&> (if options.errorIfOnlyMatch.IsSome then
                          let res =
                              checkFieldWithDynamicTypeOptions ctx options rightRule leaf.ValueId leaf parent severity

                          if res = OK then
                              inv (ErrorCodes.FromRulesCustomError options.errorIfOnlyMatch.Value severity) leaf
                              <&&&> OK
                          else
                              res
                      else
                          checkFieldWithDynamicTypeOptions ctx options rightRule leaf.ValueId leaf parent severity)))
        <&&> errors

    and applyNodeRule
        (enforceCardinality: bool)
        (ctx: RuleContext)
        (options: Options)
        (rule: NewField)
        (rules: NewRule array)
        (node: IClause)
        errors
        =
        let severity =
            options.severity
            |> Option.defaultValue (if ctx.warningOnly then Severity.Warning else Severity.Error)

        let newCtx =
            match options.pushScope with
            | Some ps ->
                { ctx with
                    scopes = ctx.scopes.PushScopeReset ps }
            | None ->
                match options.replaceScopes with
                | Some rs ->
                    let prevctx =
                        match rs.prevs with
                        | Some prevs ->
                            { ctx with
                                scopes = { ctx.scopes with Scopes = prevs } }
                        | None -> ctx

                    let newctx =
                        match rs.this, rs.froms with
                        | Some this, Some froms ->
                            { prevctx with
                                scopes =
                                    { prevctx.scopes with
                                        Scopes = this :: prevctx.scopes.PopScope
                                        From = froms
                                        FromDepth = FromPath.FixedSlots
                                        FromDepthStack = [] } }
                        | Some this, None ->
                            { prevctx with
                                scopes =
                                    { prevctx.scopes with
                                        Scopes = this :: prevctx.scopes.PopScope } }
                        | None, Some froms ->
                            { prevctx with
                                scopes =
                                    { prevctx.scopes with
                                        From = froms
                                        FromDepth = FromPath.FixedSlots
                                        FromDepthStack = [] } }
                        | None, None -> prevctx

                    match rs.root with
                    | Some root ->
                        { newctx with
                            scopes = { newctx.scopes with Root = root } }
                    | None -> newctx
                | None -> ctx

        let oldErrors = errors
        let errors = OK

        // When node key contains $PARAM$ parameters (e.g., $KEY$ = { hostile = yes }
        // or random_ground_combat_$SIDE_B$ = { limit = { ... } }),
        // don't enforce cardinality on children — we can't statically know the resolved target
        let enforceCardinality =
            if (node.Key.Length > 2 && node.Key.[0] = '$' && node.Key.[node.Key.Length - 1] = '$')
               || (stringManager.GetMetadataForID node.KeyId.lower).containsDoubleDollar then
                false
            else
                enforceCardinality

        let childRules = inheritForbiddenQuotedRules options.forbiddenQuotedValues rules

        let newErrors =
            (match options.requiredScopes with
             | [] -> OK
             | xs ->
                 match ctx.scopes.CurrentScope with
                 | x when x = anyScope -> OK
                 | s ->
                     if List.exists (fun x -> s.IsOfScope x) xs then
                         OK
                     else
                         Invalid(
                             nextInvalidId (),
                             [ inv
                                   (ErrorCodes.ConfigRulesRuleWrongScope
                                       (s.ToString())
                                       (xs |> List.map (fun f -> f.ToString()) |> String.concat ", ")
                                       node.Key)
                                   node ]
                         ))
            <&&> (match options.errorIfOnlyMatch with
                  | Some msg ->
                      inv (ErrorCodes.FromRulesCustomError msg severity) node
                      <&&&> OK
                  | None -> OK)
            <&&> match rule with
                 | IgnoreField _ -> OK
                 | ScopeField s ->
                     let scope = newCtx.scopes
                     let key = node.Key.AsSpan().Trim('"')

                     match
                         changeScope.Invoke(false, true, linkMap, valueTriggerMap, wildCardLinks, varSet, key, scope),
                         (let m = stringManager.GetMetadataForID node.KeyId.lower
                          m.containsDoubleDollar || m.startsWithSquareBracket)
                     with
                     | _, true ->
                         let newCtx =
                             { newCtx with
                                scopes =
                                    applyScopeContextOverride node
                                        (newCtx.scopes.PushScopeReset anyScope) }

                         applyClauseField enforceCardinality options.severity newCtx childRules node errors
                     | NewScope(newScopes, _, _), _ ->
                         let newCtx =
                             { newCtx with
                                 scopes = applyScopeContextOverride node newScopes }
                         applyClauseField enforceCardinality options.severity newCtx childRules node errors
                     | NotFound, _ ->
                         inv (ErrorCodes.ConfigRulesInvalidScopeCommand(key.ToString())) node
                         <&&&> errors
                     | WrongScope(command, prevscope, expected, _), _ ->
                         inv (ErrorCodes.ConfigRulesErrorInTarget command (prevscope.ToString()) $"%A{expected}") node
                         <&&&> errors
                     | VarFound, _ ->
                         let newCtx =
                             { newCtx with
                                scopes =
                                    applyScopeContextOverride node
                                        (newCtx.scopes.PushScopeReset anyScope) }

                         applyClauseField enforceCardinality options.severity newCtx childRules node errors
                     | VarNotFound v, _ ->
                         inv (ErrorCodes.CustomError $"The variable %s{v} has not been set" Severity.Error) node
                         <&&&> errors
                     | _ ->
                         inv (ErrorCodes.CustomError "Something went wrong with this scope change" Severity.Hint) node
                         <&&&> errors
                 | _ ->
                     let newCtx =
                         { newCtx with
                             scopes = applyScopeContextOverride node newCtx.scopes }

                     applyClauseField enforceCardinality options.severity newCtx childRules node errors

        match newErrors, node.Trivia |> Option.bind (_.originalSource) with
        | OK, _ -> oldErrors
        | newErrors, None -> oldErrors <&&> newErrors
        | Invalid(guid, cwErrors), Some source ->
            let sourceRelated = { location = source; message = "Related source" }
            let markerMessage = (ErrorCodes.InlineScriptResultsInError severity).Message

            let updatedErrors =
                cwErrors
                |> List.map (fun e ->
                    let mergedRelated =
                        (e.relatedErrors |> Option.defaultValue []) @ [ sourceRelated ]
                        |> List.distinctBy (fun r -> r.location, r.message)
                    { e with relatedErrors = Some mergedRelated })

            let actualSeverity =
                match cwErrors with
                | [] -> severity
                | _ -> cwErrors |> List.map (fun e -> e.severity) |> List.min

            let markerError =
                invManual (ErrorCodes.InlineScriptResultsInError actualSeverity) source "inline_script" None

            let outerRelated =
                cwErrors
                |> List.collect (fun x ->
                    if x.code = "CW274" then
                        let nested =
                            x.relatedErrors
                            |> Option.defaultValue []
                            |> List.filter (fun r ->
                                r.message <> "Related source" && r.message <> markerMessage)
                        if List.isEmpty nested then
                            [ { location = x.range; message = x.message } ]
                        else
                            nested
                    else
                        [ { location = x.range; message = x.message } ])
                |> List.distinctBy (fun r -> r.location, r.message)

            let markerError = { markerError with relatedErrors = Some outerRelated }

            oldErrors <&&> Invalid(nextInvalidId (), markerError :: updatedErrors)

    and applyValueClauseRule
        (enforceCardinality: bool)
        (ctx: RuleContext)
        (options: Options)
        (rules: NewRule array)
        (valueclause: ValueClause)
        errors
        =
        let severity =
            options.severity
            |> Option.defaultValue (if ctx.warningOnly then Severity.Warning else Severity.Error)

        let newCtx =
            match options.pushScope with
            | Some ps ->
                { ctx with
                    scopes = ctx.scopes.PushScopeReset ps }
            | None ->
                match options.replaceScopes with
                | Some rs ->
                    let prevctx =
                        match rs.prevs with
                        | Some prevs ->
                            { ctx with
                                scopes = { ctx.scopes with Scopes = prevs } }
                        | None -> ctx

                    let newctx =
                        match rs.this, rs.froms with
                        | Some this, Some froms ->
                            { prevctx with
                                scopes =
                                    { prevctx.scopes with
                                        Scopes = this :: prevctx.scopes.PopScope
                                        From = froms
                                        FromDepth = FromPath.FixedSlots
                                        FromDepthStack = [] } }
                        | Some this, None ->
                            { prevctx with
                                scopes =
                                    { prevctx.scopes with
                                        Scopes = this :: prevctx.scopes.PopScope } }
                        | None, Some froms ->
                            { prevctx with
                                scopes =
                                    { prevctx.scopes with
                                        From = froms
                                        FromDepth = FromPath.FixedSlots
                                        FromDepthStack = [] } }
                        | None, None -> prevctx

                    match rs.root with
                    | Some root ->
                        { newctx with
                            scopes = { newctx.scopes with Root = root } }
                    | None -> newctx
                | None -> ctx

        (match options.requiredScopes with
         | [] -> OK
         | xs ->
             match ctx.scopes.CurrentScope with
             | x when x = anyScope -> OK
             | s ->
                 if List.exists (fun x -> s.IsOfScope x) xs then
                     OK
                 else
                     Invalid(
                         nextInvalidId (),
                         [ inv
                               (ErrorCodes.ConfigRulesRuleWrongScope
                                   (s.ToString())
                                   (xs |> List.map (fun f -> f.ToString()) |> String.concat ", ")
                                   "")
                               valueclause ]
                     ))
        <&&> (let childRules = inheritForbiddenQuotedRules options.forbiddenQuotedValues rules

             applyClauseField enforceCardinality options.severity newCtx childRules valueclause errors)

    let testSubtype (subtypes: SubTypeDefinition list) (node: IClause) =
        let results =
            subtypes
            |> List.filter (fun st ->
                st.typeKeyField
                |> function
                    | Some tkf -> tkf == node.Key
                    | None -> true)
            |> List.filter (fun st ->
                st.startsWith
                |> function
                    | Some sw -> node.Key.StartsWith(sw, StringComparison.OrdinalIgnoreCase)
                    | None -> true)
            |> List.map (fun s ->
                s,
                if s.rules.Length = 0 then
                    OK
                else
                    applyClauseField
                        false
                        None
                        { subtypes = []
                          scopes = defaultContext
                          warningOnly = false }
                        s.rules
                        node
                        OK)

        let res =
            results
            |> List.choose (fun (s, res) ->
                res
                |> function
                    | Invalid _ -> None
                    | OK -> Some s)

        let allSubtypes = res |> List.map (fun s -> s.name)

        let checkOnlyNotIf (s: SubTypeDefinition) =
            s.onlyIfNot |> List.exists (fun s2 -> List.contains s2 allSubtypes) |> not

        let res = res |> List.filter checkOnlyNotIf
        let firstScope =
            res
            |> List.tryPick (fun s ->
                match s.replaceScopes, s.pushScope with
                | Some scopes, _ -> Some(SubTypeReplaceScopes scopes)
                | None, Some scope -> Some(SubTypePushScope scope)
                | None, None -> None)

        firstScope, res |> List.map (fun s -> s.name)

    let rootId = stringManager.InternIdentifierToken "root"

    let applyNodeRuleRoot (typedef: TypeDefinition) (rules: NewRule array) (options: Options) (node: IClause) =
        let subtypeScope, subtypes = testSubtype typedef.subtypes node

        let startingScopeContext =
            match subtypeScope, options.pushScope, options.replaceScopes with
            | Some(SubTypePushScope ps), _, _ ->
                { Root = ps
                  From = []
                  FromDepth = 0
                  FromDepthStack = []
                  Scopes = [ ps ] }
            | Some(SubTypeReplaceScopes rs), _, _
            | None, _, Some rs ->
                let replaceContext =
                    { Root = rs.root |> Option.orElse rs.this |> Option.defaultValue anyScope
                      From = rs.froms |> Option.defaultValue []
                      FromDepth = 0
                      FromDepthStack = []
                      Scopes = rs.prevs |> Option.defaultValue [] }

                if rs.this |> Option.isSome then
                    { replaceContext with
                        Scopes = rs.this.Value :: replaceContext.Scopes }
                else
                    replaceContext
            | None, Some ps, _ ->
                { Root = ps
                  From = []
                  FromDepth = 0
                  FromDepthStack = []
                  Scopes = [ ps ] }
            | None, None, None -> defaultContext

        let startingScopeContext = applyScopeContextOverride node startingScopeContext

        let context =
            { subtypes = subtypes
              scopes = startingScopeContext
              warningOnly = typedef.warningOnly }

        applyNodeRule true context options (SpecificField(SpecificValue rootId)) rules node OK

    let typeRulesFor (typedef: TypeDefinition) =
        match Map.tryFind (typedef.name.ToLowerInvariant()) typeRulesByName with
        | Some rules -> rules
        | None -> [||]

    // Resolve each definition's type rules once at service construction. The
    // per-node validator otherwise repeated ToLowerInvariant plus a Map lookup
    // for every root clause.
    let rootTypeDefs =
        typedefs
        |> List.filter (fun td -> td.type_per_file)
        |> List.map (fun td -> td, typeRulesFor td)

    let normalTypeDefs =
        typedefs
        |> List.filter (fun td -> td.type_per_file |> not)
        |> List.map (fun td -> td, typeRulesFor td)

    let validate ((path, root): string * Node) =
        let skiprootkey (skipRootKey: SkipRootKey) (n: IClause) =
            match skipRootKey with
            | SpecificKey key -> n.Key == key
            | AnyKey -> true
            | MultipleKeys(keys, shouldMatch) -> (keys |> List.exists ((==) n.Key)) <> (not shouldMatch)

        let inner (typedefs: (TypeDefinition * _) list) (node: IClause) =
            let validateType ((typedef: TypeDefinition), typerules) (n: IClause) =
                let filterKey =
                    match n with
                    | :? ValueClause as vc -> vc.FirstKey |> Option.defaultValue "clause"
                    | _ -> n.Key

                let prefixKey =
                    match n with
                    | :? Node as n -> n.KeyPrefix
                    | _ -> None

                match typerules |> Seq.tryHead with
                | Some(NodeRule(SpecificField(SpecificValue x), rs), o) when
                    (stringManager.GetStringForID x.normal) == typedef.name
                    ->
                    if FieldValidators.typekeyfilter typedef filterKey prefixKey then
                        let unknownKeyError =
                            match typedef.obsoleteKeys.TryFind(filterKey.ToLowerInvariant()) with
                            | Some message ->
                                let severity =
                                    match typedef.unknownKeyHandling with
                                    | UnknownKeyError when not typedef.warningOnly -> Severity.Error
                                    | _ -> Severity.Warning

                                Invalid(
                                    nextInvalidId (),
                                    [ inv
                                          (ErrorCodes.ObsoleteTypeKey
                                              $"%s{filterKey} is an obsolete %s{typedef.name} key: %s{message}"
                                              severity)
                                          (n :> IKeyPos) ]
                                )
                            | None ->
                                if typedef.unknownKeyHandling = UnknownKeyIgnore then
                                    OK
                                else
                                    let knownKeys = typedef.subtypes |> List.choose (fun st -> st.typeKeyField)

                                    if
                                        knownKeys.IsEmpty
                                        || knownKeys |> List.exists (fun k -> k == filterKey)
                                    then
                                        OK
                                    else
                                        match typedef.unknownKeyHandling with
                                        | UnknownKeyError ->
                                            let suggestion = NameSuggestion.didYouMean filterKey knownKeys

                                            let severity =
                                                if typedef.warningOnly then
                                                    Severity.Warning
                                                else
                                                    Severity.Error

                                            Invalid(
                                                nextInvalidId (),
                                                [ inv
                                                      (ErrorCodes.ConfigRulesUnknownTypeKey
                                                          $"%s{filterKey} is not a known %s{typedef.name} key; this definition will never be used by the game%s{suggestion}"
                                                          severity)
                                                      (n :> IKeyPos) ]
                                            )
                                        | UnknownKeySuggest ->
                                            // Open key set: custom keys are legal, so only
                                            // surface near-misses of known keys, as hints.
                                            match NameSuggestion.suggestClosest filterKey knownKeys with
                                            | Some closest ->
                                                Invalid(
                                                    nextInvalidId (),
                                                    [ inv
                                                          (ErrorCodes.ConfigRulesUnknownTypeKey
                                                              $"%s{filterKey} is not a known %s{typedef.name} key (did you mean '%s{closest}'?)"
                                                              Severity.Information)
                                                          (n :> IKeyPos) ]
                                                )
                                            | None -> OK
                                        | UnknownKeyIgnore -> OK

                        unknownKeyError <&&> applyNodeRuleRoot typedef rs o n
                    else
                        OK
                | _ -> OK

            let rec validateTypeSkipRoot ((t: TypeDefinition), typerules) (skipRootKeyStack: SkipRootKey list) (n: IClause) =
                let prefixKey =
                    match n with
                    | :? Node as n -> n.KeyPrefix
                    | _ -> None

                match skipRootKeyStack with
                | [] ->
                    if FieldValidators.typekeyfilter t n.Key prefixKey then
                        validateType (t, typerules) n
                    else
                        OK
                | head :: tail ->
                    if skiprootkey head n then
                        n.Clauses <&!&> validateTypeSkipRoot (t, typerules) tail
                    else
                        OK

            typedefs <&!&> (fun ((t, typerules)) -> validateTypeSkipRoot (t, typerules) t.skipRootKey node)

        // The logical path is fixed for one entity. Compute the two filtered
        // typedef lists once instead of re-filtering every root clause.
        let normalPathTypes =
            normalTypeDefs
            |> List.filter (fun (t, _) -> FieldValidatorsHelper.CheckPathDir(t.pathOptions, path))

        let rootPathTypes =
            rootTypeDefs
            |> List.filter (fun (t, _) -> FieldValidatorsHelper.CheckPathDir(t.pathOptions, path))

        let res = (root.Clauses <&!&> inner normalPathTypes)
        let rootres = (inner rootPathTypes root)
        res <&&> rootres


    member this.ApplyNodeRule(rule, node) =
        applyNodeRule
            true
            { subtypes = []
              scopes = defaultContext
              warningOnly = false }
            CWTools.Rules.RulesParser.defaultOptions
            (SpecificField(SpecificValue rootId))
            rule
            node
            OK

    member this.TestSubType(subtypes, node) = testSubtype subtypes node

    member this.RuleValidate() =
        (fun _ (es: EntitySet<_>) ->
            es.Raw |> List.map (fun struct (e, _) -> e.logicalpath, e.entity)
            <&!!&> validate)

    member this.RuleValidateEntity = (fun e -> validate (e.logicalpath, e.entity))

    /// Validate one entity against an exact caller snapshot. The predicate is
    /// sampled between clauses/rules; a cancelled run returns no partial result.
    member this.RuleValidateEntityCancellable(entity, shouldCancel: unit -> bool) =
        let previous = cancellationCheck.Value
        cancellationCheck.Value <- shouldCancel

        try
            if shouldCancel () then
                None
            else
                let result = validate (entity.logicalpath, entity.entity)
                if shouldCancel () then None else Some result
        finally
            cancellationCheck.Value <- previous

    member this.ManualRuleValidate = validate
