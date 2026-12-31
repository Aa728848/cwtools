namespace CWTools.Games

open System
open System.Globalization
open System.Text.RegularExpressions
open CWTools.Rules
open CWTools.Utilities.Position
open CWTools.Utilities.StringResource

/// Interprets the declarative Stellaris Shader field schema published in
/// `config/shader/state_constraints.cwt`. Field names, enum members and scalar
/// kinds live in CWT data; this module only compiles that AST, checks literals,
/// and exposes the same values to completion. Unknown fields, macros and
/// compile-time expressions are intentionally left to the engine.
module PdxShaderSemantics =

    type ShaderSemanticDiagnostic =
        { code: string
          message: string
          span: PdxShaderSyntax.TextSpan }

    type private ShaderValueRule =
        | BooleanRule
        | IntegerRule
        | FloatRule
        | LiteralRule of allowed: string list
        | PatternRule of pattern: Regex

    type private ShaderPropertyRule =
        { valueRule: ShaderValueRule
          completionValues: string list }

    type private ShaderSchema = Map<PdxShaderSyntax.ShaderNodeKind, Map<string, ShaderPropertyRule>>

    let private schemaLock = obj ()
    let mutable private schemas: ShaderSchema = Map.empty

    let private schemaSnapshot () = lock schemaLock (fun () -> schemas)

    let private stateKinds =
        [ "BlendState", PdxShaderSyntax.BlendState
          "DepthStencilState", PdxShaderSyntax.DepthStencilState
          "RasterizerState", PdxShaderSyntax.RasterizerState
          "Sampler", PdxShaderSyntax.Sampler ]

    let private stateKindByName = stateKinds |> Map.ofList

    let private fieldName =
        function
        | SpecificField(SpecificValue value) -> Some(stringManager.GetStringForID value.normal)
        | _ -> None

    /// CWT declarations for non-game schemas use `alias[<group>:<name>]`; the group
    /// is the validation namespace and `shader` is reserved for this data block.
    let private shaderRuleNodes (rules: RootRule array) =
        let rec findStateContainer (rule: RuleType) =
            match rule with
            | NodeRule(_, children) ->
                let directlyContainsStates =
                    children
                    |> Array.exists (fun (child, _) ->
                        match child with
                        | NodeRule(left, _) ->
                            fieldName left
                            |> Option.exists (fun name -> stateKindByName.ContainsKey name)
                        | _ -> false)

                if directlyContainsStates then
                    Some children
                else
                    children |> Array.tryPick (fun (child, _) -> findStateContainer child)
            | SubtypeRule(_, _, children)
            | ValueClauseRule children ->
                children |> Array.tryPick (fun (child, _) -> findStateContainer child)
            | LeafRule _
            | LeafValueRule _ -> None

        rules
        |> Array.tryPick (function
            | AliasRule("shader", (rule, _)) -> findStateContainer rule
            | _ -> None)

    /// Compile the CWT `enums` block and `alias[shader:state_rules]` data. A missing
    /// or malformed schema returns diagnostics and preserves the last-known-good
    /// schema; it never falls back to hard-coded values.
    let configureFromRules
        (rules: RootRule array)
        (enumDefs: Map<string, string * (string * range option) array>)
        : string list
        =
        let diagnostics = ResizeArray<string>()
        let enumValues name =
            enumDefs
            |> Map.tryFind name
            |> Option.map (fun (_, values) -> values |> Array.map fst |> Array.toList)

        let addMissing token = diagnostics.Add(sprintf "Shader CWT %s" token)

        let parseProperty (field: string) (options: Options) (rule: NewField) =
            let enumCompletion enumName = enumValues enumName |> Option.defaultValue []

            match rule with
            | ValueField ValueType.Bool ->
                Some
                    { valueRule = BooleanRule
                      completionValues = [ "yes"; "no"; "true"; "false" ] }
            | ValueField(ValueType.Int _) ->
                Some { valueRule = IntegerRule; completionValues = [] }
            | ValueField(ValueType.Float _) ->
                Some { valueRule = FloatRule; completionValues = [] }
            | ValueField(ValueType.Enum enumName) ->
                match enumValues enumName with
                | Some(values) when not values.IsEmpty ->
                    Some { valueRule = LiteralRule values; completionValues = values }
                | _ ->
                    addMissing (sprintf "field %s references undefined/empty enum[%s]" field enumName)
                    None
            | PatternField(RegexPattern, pattern, ignoreCase) ->
                try
                    let regexOptions =
                        RegexOptions.CultureInvariant
                        ||| (if ignoreCase then RegexOptions.IgnoreCase else RegexOptions.None)

                    let regex = Regex(pattern, regexOptions, TimeSpan.FromMilliseconds 100.0)
                    let completion = options.completionType |> Option.map enumCompletion |> Option.defaultValue []
                    Some { valueRule = PatternRule regex; completionValues = completion }
                with ex ->
                    addMissing (sprintf "field %s has invalid regex: %s" field ex.Message)
                    None
            | _ ->
                addMissing (sprintf "field %s uses an unsupported CWT value kind" field)
                None

        let compiled =
            shaderRuleNodes rules
            |> Option.map (fun nodes ->
                let stateMap =
                    nodes
                    |> Array.choose (fun (rule, _) ->
                        match rule with
                        | NodeRule(left, fields) ->
                            match fieldName left |> Option.bind (fun name -> stateKindByName.TryFind name) with
                            | Some kind ->
                                let propertyMap =
                                    fields
                                    |> Array.choose (fun (fieldRule, options) ->
                                        match fieldRule with
                                        | LeafRule(left, right) ->
                                            match fieldName left with
                                            | Some field ->
                                                parseProperty field options right
                                                |> Option.map (fun compiled -> field, compiled)
                                            | None ->
                                                addMissing "leaf has no field name"
                                                None
                                        | _ ->
                                            addMissing "state entries must be scalar leaf rules"
                                            None)
                                    |> Map.ofArray

                                Some(kind, propertyMap)
                            | None -> None
                        | _ -> None)
                    |> Map.ofArray

                stateMap)

        match compiled with
        | None -> diagnostics.Add("Shader CWT is missing alias[shader:state_rules] with state fields")
        | Some _ -> ()

        if diagnostics.Count = 0 then
            match compiled with
            | Some schema ->
                lock schemaLock (fun () -> schemas <- schema)
                []
            | None -> diagnostics |> Seq.toList
        else
            diagnostics |> Seq.toList

    let private findProperty (schema: ShaderSchema) kind property =
        match kind with
        | PdxShaderSyntax.Samplers -> schema.TryFind PdxShaderSyntax.Sampler
        | _ -> schema.TryFind kind
        |> Option.bind (fun fields ->
            fields
            |> Map.toList
            |> List.tryFind (fun (field, _) -> field.Equals(property, StringComparison.OrdinalIgnoreCase))
            |> Option.map snd)

    let fieldsForKind kind =
        let schema = schemaSnapshot ()

        match kind with
        | PdxShaderSyntax.Samplers -> schema.TryFind PdxShaderSyntax.Sampler
        | _ -> schema.TryFind kind
        |> Option.map (fun fields -> fields |> Map.toList |> List.map fst)
        |> Option.defaultValue []

    let private isQuoted (value: string) =
        value.Length >= 2
        && ((value[0] = '"' && value[value.Length - 1] = '"')
            || (value[0] = '\'' && value[value.Length - 1] = '\''))

    let private stripQuotes (value: string) =
        if isQuoted value then value.Substring(1, value.Length - 2).Trim() else value.Trim()

    let private containsCaseInsensitive (allowed: string list) (value: string) =
        allowed |> List.exists (fun item -> item.Equals(value, StringComparison.OrdinalIgnoreCase))

    let private validateValue rule (value: string) =
        let scalar = stripQuotes value

        // Compile-time expressions and macro substitutions are intentionally left
        // to the engine. A literal-only check must never flag them as malformed.
        if scalar |> Seq.exists (fun character -> "@$[]{}();=".IndexOf character >= 0) then
            None
        else
            match rule with
            | BooleanRule ->
                if containsCaseInsensitive [ "yes"; "no"; "true"; "false" ] scalar then None
                else Some("CWFX404", sprintf "Invalid boolean value \"%s\"; expected yes/no or true/false." value)
            | IntegerRule ->
                match Int64.TryParse(scalar, NumberStyles.Integer, CultureInfo.InvariantCulture) with
                | true, _ -> None
                | _ -> Some("CWFX404", sprintf "Invalid integer value \"%s\"." value)
            | FloatRule ->
                match Double.TryParse(scalar, NumberStyles.Float, CultureInfo.InvariantCulture) with
                | true, parsed when not (Double.IsNaN parsed || Double.IsInfinity parsed) -> None
                | _ -> Some("CWFX404", sprintf "Invalid floating-point value \"%s\"." value)
            | LiteralRule allowed ->
                if containsCaseInsensitive allowed scalar then None
                else Some("CWFX401", sprintf "Invalid value \"%s\"; expected one of: %s." value (String.concat ", " allowed))
            | PatternRule pattern ->
                try
                    if pattern.IsMatch scalar then None
                    else Some("CWFX401", sprintf "Invalid value \"%s\"; expected a literal matching %s." value (pattern.ToString()))
                with :? RegexMatchTimeoutException -> None

    let private isTrivia kind =
        match kind with
        | PdxShaderSyntax.Whitespace
        | PdxShaderSyntax.NewLine
        | PdxShaderSyntax.LineComment
        | PdxShaderSyntax.BlockComment -> true
        | _ -> false

    let private propertyValue (tree: PdxShaderSyntax.ShaderSyntaxTree) (node: PdxShaderSyntax.ShaderSyntaxNode) =
        let tokens = tree.tokens
        let mutable equalsIndex = -1

        for index in node.tokenStart .. node.tokenEnd do
            if equalsIndex < 0 && tokens[index].kind = PdxShaderSyntax.Equals then equalsIndex <- index

        if equalsIndex < 0 then
            None
        else
            let mutable first = equalsIndex + 1

            while first <= node.tokenEnd && isTrivia tokens[first].kind do
                first <- first + 1

            let mutable last = node.tokenEnd

            while
                last >= first
                && (isTrivia tokens[last].kind || tokens[last].kind = PdxShaderSyntax.Semicolon)
                do
                last <- last - 1

            if first > last then
                None
            else
                Some(tokens[first].span.startOffset, tokens[last].span.endOffset)

    let validate (tree: PdxShaderSyntax.ShaderSyntaxTree) =
        let diagnostics = ResizeArray<ShaderSemanticDiagnostic>()
        let schema = schemaSnapshot ()

        let rec visit (context: PdxShaderSyntax.ShaderNodeKind option) (node: PdxShaderSyntax.ShaderSyntaxNode) =
            let nextContext =
                match node.kind with
                | PdxShaderSyntax.BlendState
                | PdxShaderSyntax.DepthStencilState
                | PdxShaderSyntax.RasterizerState
                | PdxShaderSyntax.Sampler
                | PdxShaderSyntax.Samplers -> Some node.kind
                | _ -> context

            match node.kind, node.name, nextContext with
            | PdxShaderSyntax.Property, Some property, Some owner ->
                match findProperty schema owner property, propertyValue tree node with
                | Some compiled, Some(valueStart, valueEnd) ->
                    let value = tree.text.Substring(valueStart, valueEnd - valueStart)

                    match validateValue compiled.valueRule value with
                    | Some(code, message) ->
                        diagnostics.Add
                            { code = code
                              message =
                                  sprintf
                                      "%s.%s: %s"
                                      (sprintf "%A" (if owner = PdxShaderSyntax.Samplers then PdxShaderSyntax.Sampler else owner))
                                      property
                                      message
                              span =
                                  { startOffset = valueStart
                                    endOffset = valueEnd } }
                    | None -> ()
                | _ -> ()
            | _ -> ()

            node.children |> List.iter (visit nextContext)

        visit None tree.root
        diagnostics |> Seq.toList

    let completionValuesForKind kind property =
        findProperty (schemaSnapshot ()) kind property
        |> Option.map _.completionValues
        |> Option.defaultValue []

    /// Completion is context-free at this point, so resolve the property across every
    /// loaded CWT state schema. Property names are unique enough that this cannot invent
    /// a value for another state; unknown names return an empty list.
    let completionValues property =
        schemaSnapshot ()
        |> Map.toList
        |> List.tryPick (fun (_, fields) ->
            fields
            |> Map.toList
            |> List.tryFind (fun (field, _) -> field.Equals(property, StringComparison.OrdinalIgnoreCase)))
        |> Option.map (fun (_, compiled) -> compiled.completionValues)
        |> Option.defaultValue []
