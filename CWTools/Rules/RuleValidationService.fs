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
            metadata.startsWithSquareBracket && key.StartsWith("[[") && key.Contains("]")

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
                    Guid.NewGuid(),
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
        // TODO: Memoize expanded rules depending  on ctx.subtypes ad rules?
        let noderules, leafrules, leafvaluerules, valueclauserules, nodeSpecificDict, leafSpecificDict =
            memoizeRules rules ctx.subtypes

        // 检查当前节点的子元素中是否包含宏/参数模式
        // 包括完整的 $PARAM$ 键和嵌入式参数（如 event_target:wg_crisis$CURRENT$_country）
        let hasConditionalBranch =
            startNode.LeafValues |> Seq.exists (fun lv ->
                let text = lv.ValueText
                text.StartsWith("[[") || text.StartsWith("\\["))
            || startNode.Nodes |> Seq.exists (fun n ->
                (stringManager.GetMetadataForID n.KeyId.lower).startsWithSquareBracket && n.Key.StartsWith("[["))
            || startNode.Leaves |> Seq.exists (fun l ->
                (stringManager.GetMetadataForID l.KeyId.lower).startsWithSquareBracket && l.Key.StartsWith("[["))

        let hasMacro =
            hasConditionalBranch
            || (stringManager.GetMetadataForID startNode.KeyId.lower).containsDoubleDollar
            || startNode.LeafValues |> Seq.exists (fun lv ->
                let text = lv.ValueText
                text.StartsWith("$") ||
                text = "=" || text = "<" || text = ">" || text = "<=" || text = ">=" || text = "!=" || text = "==" || text = "?="
            )
            || startNode.Nodes |> Seq.exists (fun n ->
                (stringManager.GetMetadataForID n.KeyId.lower).containsDoubleDollar)
            || startNode.Leaves |> Seq.exists (fun l ->
                (stringManager.GetMetadataForID l.KeyId.lower).containsDoubleDollar)

        // 在合取语义的触发器块中，若显式使用 `is_scope_type = <scope>` 进行运行时类型守卫，
        // 则将当前块的校验作用域窄化为对应具体作用域，避免多态 from/target 产生误报。
        let ctx =
            if not hasConditionalBranch
               && leafSpecificDict.ContainsKey isScopeTypeId.lower
               && not (isNonConjunctiveBlock startNode.Key) then
                let mutable matchedScope: Scope option = None
                let mutable matchedCount = 0

                for leaf in startNode.Leaves do
                    if leaf.Operator = CWTools.Parser.Types.Operator.Equals then
                        let _, keyIds, validationLeaf = RuleValidationHelpers.normalizeConditionalLeaf leaf

                        if keyIds.lower = isScopeTypeId.lower then
                            matchedCount <- matchedCount + 1

                            if matchedCount = 1 then
                                let token = validationLeaf.ValueText.Trim('"')

                                match scopeManager.TryParseScope token with
                                | Some s when s <> anyScope && s <> scopeManager.InvalidScope ->
                                    matchedScope <- Some s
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
                        leafSpecificDict.Keys
                        |> Seq.map (fun id -> stringManager.GetStringForID id)
                        |> NameSuggestion.didYouMean key

                    inv
                        (ErrorCodes.ConfigRulesUnexpectedPropertyNode
                            $"%s{key} is unexpected in %s{startNode.Key}%s{suggestion}"
                            severity)
                        leaf
                    <&&&> innerErrors

                else
                    innerErrors

            let found, value = leafSpecificDict.TryGetValue keyIds.lower

            let rs =
                if found then
                    seq {
                        yield! value
                        yield! leafrules
                    }
                else
                    upcast leafrules

            rs
            |> Seq.filter (function
                | LeafRule(l, _), o ->
                    checkQuotes leaf.KeyId.quoted o.keyRequiredQuotes
                    && FieldValidators.checkLeftField p Severity.Error ctx l keyIds
                | _ -> false)
            |> (fun rs ->
                lazyErrorMerge
                    rs
                    (function
                    | (LeafRule(l, r), o) -> applyLeafRule startNode ctx o l r validationLeaf
                    | _ -> failwith "Unexpected")
                    createDefault
                    innerErrors
                    true)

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
                if metadata.startsWithSquareBracket && key.StartsWith("[[") && key.Contains("]") then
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
                        nodeSpecificDict.Keys
                        |> Seq.map (fun id -> stringManager.GetStringForID id)
                        |> NameSuggestion.didYouMean key

                    inv
                        (ErrorCodes.ConfigRulesUnexpectedPropertyLeaf
                            $"%s{key} is unexpected in %s{startNode.Key}%s{suggestion}"
                            severity)
                        node
                    <&&&> innerErrors
                else
                    innerErrors

            let found, value = nodeSpecificDict.TryGetValue keyIds.lower

            let rs =
                if found then
                    seq {
                        yield! value
                        yield! noderules
                    }
                else
                    upcast noderules

            rs
            |> Seq.filter (function
                | NodeRule(l, rs), o ->
                    checkQuotes node.KeyId.quoted o.keyRequiredQuotes
                    && FieldValidators.checkLeftField p Severity.Error ctx l keyIds
                | _ -> false)
            |> (fun rs ->
                lazyErrorMerge
                    rs
                    (function
                    | (NodeRule(l, r), o) ->
                        let rules =
                            if String.Equals(node.Key, "parameters", StringComparison.OrdinalIgnoreCase) then
                                tryAliasParameterRules r
                                |> Option.map (fun aliasRules -> Array.append aliasRules r)
                                |> Option.defaultValue r
                            else
                                r

                        applyNodeRule enforceCardinality ctx o l rules node
                    | _ -> failwith "Unexpected")
                    createDefault
                    innerErrors
                    false)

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

            leafvaluerules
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

            valueclauserules
            |> (fun rs ->
                lazyErrorMerge
                    rs
                    (function
                    | (ValueClauseRule r, o) -> applyValueClauseRule enforceCardinality ctx o r valueclause
                    | _ -> failwith "Unexpected")
                    createDefault
                    innerErrors
                    true)

        let inline checkCardinality (clause: IClause) innerErrors (rule: NewRule) =
            match rule with
            | NodeRule(SpecificField(SpecificValue key), _), opts
            | LeafRule(SpecificField(SpecificValue key), _), opts ->
                let leafcount =
                    clause.Leaves
                    |> Seq.sumBy (fun leaf -> if leaf.KeyId.lower = key.lower then 1 else 0)

                let childcount =
                    clause.Nodes
                    |> Seq.sumBy (fun child -> if child.KeyId.lower = key.lower then 1 else 0)

                let total = leafcount + childcount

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

                if opts.min > total && not hasMacro then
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

                if opts.min > total && not hasMacro then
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

                if opts.min > total && not hasMacro then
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

        (foldUntilCancelled valueFun errors startNode.Leaves)
        |> (fun current -> foldUntilCancelled nodeFun current startNode.Nodes)
        |> (fun current -> foldUntilCancelled leafValueFun current startNode.LeafValues)
        |> (fun current -> foldUntilCancelled valueClauseFun current startNode.ValueClauses)
        |> (fun current -> foldUntilCancelled (checkCardinality startNode) current rules)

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
                      Guid.NewGuid(),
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
                                 Guid.NewGuid(),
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
                              Guid.NewGuid(),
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
            if (node.Key.StartsWith("$") && node.Key.EndsWith("$") && node.Key.Length > 2)
               || (stringManager.GetMetadataForID node.KeyId.lower).containsDoubleDollar then
                false
            else
                enforceCardinality

        let childRules =
            if options.forbiddenQuotedValues.IsEmpty then
                rules
            else
                rules |> Array.map (inheritForbiddenQuotedValues options.forbiddenQuotedValues)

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
                             Guid.NewGuid(),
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
            let updatedErrors =
                cwErrors
                |> List.map (fun e ->
                    { e with
                        relatedErrors =
                            Some
                                [ { location = source
                                    message = "Related source" } ] })

            let actualSeverity =
                match cwErrors with
                | [] -> severity
                | _ -> cwErrors |> List.map (fun e -> e.severity) |> List.min

            let markerError =
                invManual (ErrorCodes.InlineScriptResultsInError actualSeverity) source "inline_script" None

            let markerError =
                { markerError with
                    relatedErrors =
                        Some(
                            updatedErrors
                            |> List.map (fun x ->
                                { location = x.range
                                  message = x.message })
                        ) }

            oldErrors <&&> Invalid(Guid.NewGuid(), markerError :: updatedErrors)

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
                         Guid.NewGuid(),
                         [ inv
                               (ErrorCodes.ConfigRulesRuleWrongScope
                                   (s.ToString())
                                   (xs |> List.map (fun f -> f.ToString()) |> String.concat ", ")
                                   "")
                               valueclause ]
                     ))
        <&&> (let childRules =
                 if options.forbiddenQuotedValues.IsEmpty then
                     rules
                 else
                     rules |> Array.map (inheritForbiddenQuotedValues options.forbiddenQuotedValues)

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
                                    Guid.NewGuid(),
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
                                                Guid.NewGuid(),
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
                                                    Guid.NewGuid(),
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
