namespace CWTools.Validation.Stellaris

open CWTools.Validation
open CWTools.Validation.ValidationCore
open CWTools.Process
open CWTools.Process.ProcessCore
open CWTools.Parser.Types
open CWTools.Common
open CWTools.Common.STLConstants
open CWTools.Games
open CWTools.Utilities.Utils
open System


module STLValidation =
    type S = Severity

    /// Check if a string is an arithmetic expression (@[ or @\[ syntax)
    let isArithmeticExpr = ScriptedVariableResolution.isArithmeticExpr

    let getDefinedVariableValues (node: Node) =
        let fNode =
            (fun (x: Node) acc ->
                x.Leaves
                |> Seq.fold
                    (fun a n ->
                        if n.Key.StartsWith('@') && not (isArithmeticExpr n.Key) then
                            (n.Key, n.Value.ToRawString()) :: a
                        else
                            a)
                    acc)

        node |> (foldNode7 fNode)

    let getDefinedVariables (node: Node) =
        node |> getDefinedVariableValues |> List.map fst

    /// Convert a parameterized variable name pattern to a regex pattern
    /// e.g., "@ra_fleet_base_$RESOURCE$_cost_$COUNTRY_TYPE$_country" -> "^@ra_fleet_base_[^_$@ ]+_cost_[^_$@ ]+_country$"
    let varPatternToRegex (pattern: string) =
        let parts = pattern.Split('$')
        let processed =
            parts
            |> Array.mapi (fun i part ->
                if i % 2 = 0 then
                    // Literal part - escape it
                    System.Text.RegularExpressions.Regex.Escape(part)
                else
                    // Parameter name - replace with wildcard that matches typical parameter values
                    "[^_$@ ]+")
            |> Array.filter (fun s -> s <> "")
        "^" + (String.Concat(processed)) + "$"

    /// Check if a used variable matches any defined variable (including parameterized patterns)
    let matchesAnyDefined (usedVar: string) (definedVars: string list) =
        // Direct match
        if definedVars |> List.contains usedVar then
            true
        elif usedVar.Contains("$") then
            // Used variable contains parameters (still a template)
            // Skip validation - it will be validated when parameters are passed in
            true
        else
            false

    let private undefinedVariableError (variable: string) (leaf: Leaf) =
        let error = inv (ErrorCodes.UndefinedVariable variable) leaf

        match leaf.Trivia |> Option.bind (_.originalSource) with
        | Some source ->
            { error with
                relatedErrors =
                    Some
                        [ { location = source
                            message = "Related source" } ] }
        | None -> error

    let private nonGlobalInlineVariableError (variable: string) (definedIn: string) (leaf: Leaf) =
        let error = inv (ErrorCodes.InlineScriptNonGlobalVariable variable definedIn) leaf

        match leaf.Trivia |> Option.bind (_.originalSource) with
        | Some source ->
            { error with
                relatedErrors =
                    Some
                        [ { location = source
                            message = "Related source" } ] }
        | None -> error

    let private checkUsedVariablesWithIsolation
        (node: Node)
        (resolveContext: Leaf -> Set<string> * Map<string, string> * (string -> string option))
        =
        let fNode =
            (fun (x: Node) children ->
                let values =
                    x.Values
                    |> List.choose (fun v ->
                        match v.Value with
                        | String s when s.GetMetadata().startsWithAmp -> Some v
                        | _ -> None)

                match values with
                | [] -> children
                | x ->
                    x
                    |> List.map (
                        (fun f -> f, f.Value.ToString())
                        >> (fun (l, v) ->
                            let variables, variableValues, tryFindNonGlobalSource = resolveContext l

                            let emitMissing (varName: string) =
                                match tryFindNonGlobalSource varName with
                                | Some definedIn ->
                                    Invalid(Guid.NewGuid(), [ nonGlobalInlineVariableError varName definedIn l ])
                                | None ->
                                    Invalid(Guid.NewGuid(), [ undefinedVariableError varName l ])

                            // Handle @[ or @\[ expression ] syntax
                            if isArithmeticExpr v && v.EndsWith(']') then
                                // Extract expression content - skip @[ or @\[
                                let prefixLen = if v.StartsWith(@"@\[") then 3 else 2
                                let exprContent = v.Substring(prefixLen, v.Length - prefixLen - 1).Trim()

                                // In @[ expr ], variables are written WITHOUT @ prefix
                                // Pattern: identifier (letter/underscore start, may contain $PARAM$)
                                let varPattern = System.Text.RegularExpressions.Regex(@"(?<![A-Za-z0-9_$])([A-Za-z_][A-Za-z0-9_$]*)(?![A-Za-z0-9_$])")
                                let matches = varPattern.Matches(exprContent)

                                let errors =
                                    matches
                                    |> Seq.cast<System.Text.RegularExpressions.Match>
                                    |> Seq.map (fun m -> m.Groups.[1].Value)
                                    |> Seq.filter (fun name ->
                                        // Skip if it's a number-like token (shouldn't happen but be safe)
                                        not (System.Char.IsDigit(name.[0])))
                                    |> Seq.map (fun name -> "@" + name)  // Add @ for lookup
                                    |> Seq.filter (fun varName ->
                                        // Skip validation if variable contains $PARAM$ placeholders
                                        if varName.Contains("$") then
                                            false
                                        else
                                            not (ScriptedVariableResolution.isKnownVariable variables variableValues varName))
                                    |> Seq.map emitMissing
                                    |> Seq.fold (<&&>) OK

                                errors <&&> children
                            // If variable still contains $PARAM$ placeholders, skip validation
                            // Parameters will be substituted when the scripted effect is called
                            elif v.Contains("$") then
                                OK
                            elif ScriptedVariableResolution.isKnownVariable variables variableValues v then
                                OK
                            else
                                emitMissing v)
                    )
                    |> List.fold (<&&>) children)

        let fCombine = (<&&>)
        node |> (foldNode2 fNode fCombine OK)

    let checkUsedVariables
        (node: Node)
        (variables: Set<string>)
        (variableValues: Map<string, string>)
        =
        checkUsedVariablesWithIsolation node (fun _ -> variables, variableValues, fun _ -> None)

    let private normalizeInlineScriptRef (scriptName: string) =
        let normalized =
            scriptName.Trim().Trim('"').Replace('\\', '/').TrimStart('/')

        let inlinePath = "common/inline_scripts/"
        let inlineIdx = normalized.IndexOf(inlinePath, StringComparison.OrdinalIgnoreCase)

        let normalized =
            if inlineIdx >= 0 then
                normalized.Substring(inlineIdx + inlinePath.Length)
            else
                normalized

        if normalized.EndsWith(".txt", StringComparison.OrdinalIgnoreCase) then
            normalized.Substring(0, normalized.Length - 4)
        else
            normalized

    let private tryGetInlineScriptName (filePath: string) =
        let normalized = filePath.Replace('\\', '/')
        let inlinePath = "common/inline_scripts/"
        let inlineIdx = normalized.IndexOf(inlinePath, StringComparison.OrdinalIgnoreCase)

        if inlineIdx >= 0 then
            Some(normalizeInlineScriptRef (normalized.Substring(inlineIdx + inlinePath.Length)))
        else
            None

    let private isInlineScriptFile filePath =
        tryGetInlineScriptName filePath |> Option.isSome

    let private inlineScriptPatternToRegex (pattern: string) =
        pattern.Split('$')
        |> Array.mapi (fun i part ->
            if i % 2 = 0 then
                System.Text.RegularExpressions.Regex.Escape(part)
            else
                ".+")
        |> String.Concat
        |> fun pattern -> "^" + pattern + "$"

    let private collectInlineScriptRefs (node: Node) =
        let isInlineScriptKey (key: string) =
            key.Equals("inline_script", StringComparison.OrdinalIgnoreCase)

        let fNode =
            fun (x: Node) acc ->
                let acc =
                    if isInlineScriptKey x.Key then
                        let scriptName = x.TagText "script"

                        if String.IsNullOrWhiteSpace scriptName then
                            acc
                        else
                            scriptName :: acc
                    else
                        acc

                x.Leaves
                |> Seq.fold
                    (fun acc leaf ->
                        if isInlineScriptKey leaf.Key then
                            leaf.ValueText :: acc
                        else
                            acc)
                    acc

        node |> foldNode7 fNode |> List.distinct

    let private isFromExpandedInlineScript (leaf: Leaf) =
        leaf.Trivia |> Option.bind (_.originalSource) |> Option.isSome

    let private isScriptedVariablesPath (filePath: string) =
        filePath.Replace('\\', '/').Contains("common/scripted_variables/", StringComparison.OrdinalIgnoreCase)

    let private collectExpandedInlineInfo (node: Node) =
        let hasExpanded = ref false
        let templateScripts = System.Collections.Generic.HashSet<string>(StringComparer.OrdinalIgnoreCase)
        let hostPairs = ResizeArray<string * string>()
        let expandedVarSources = System.Collections.Generic.Dictionary<string, string>(StringComparer.Ordinal)

        let rec walk (x: Node) =
            for leaf in x.Leaves do
                let expanded = isFromExpandedInlineScript leaf
                if expanded then
                    hasExpanded.Value <- true
                    match tryGetInlineScriptName leaf.Position.FileName with
                    | Some scriptName -> templateScripts.Add(scriptName.ToLowerInvariant()) |> ignore
                    | None -> ()
                if leaf.Key.StartsWith('@') && not (isArithmeticExpr leaf.Key) then
                    if expanded then
                        if not (expandedVarSources.ContainsKey leaf.Key) then
                            let src =
                                match tryGetInlineScriptName leaf.Position.FileName with
                                | Some scriptName -> "common/inline_scripts/" + scriptName + ".txt"
                                | None -> leaf.Position.FileName.Replace('\\', '/')
                            expandedVarSources.[leaf.Key] <- src
                    else
                        hostPairs.Add(leaf.Key, leaf.Value.ToRawString())
            for child in x.Nodes do
                walk child

        walk node
        hasExpanded.Value, templateScripts, List.ofSeq hostPairs, expandedVarSources

    let private arithmeticVariablePattern =
        System.Text.RegularExpressions.Regex(
            @"(?<![A-Za-z0-9_$])@?([A-Za-z_][A-Za-z0-9_$]*)(?![A-Za-z0-9_$])",
            System.Text.RegularExpressions.RegexOptions.Compiled
        )

    let sameFileScriptedVariableArithmeticErrors (node: Node) =
        if not (node.Position.FileName.Replace('\\', '/').Contains("common/scripted_variables/", StringComparison.OrdinalIgnoreCase)) then
            OK
        else
            let definitions =
                node.Leaves
                |> Seq.choose (fun leaf ->
                    if leaf.Key.StartsWith("@", StringComparison.Ordinal)
                       && not (isArithmeticExpr leaf.Key) then
                        Some(leaf.Key, leaf)
                    else
                        None)
                |> Seq.toArray
            let sameFileNames = definitions |> Seq.map fst |> Set.ofSeq

            definitions
            |> Seq.collect (fun (name, leaf) ->
                let value = leaf.Value.ToRawString().Trim().Trim('\"')
                if isArithmeticExpr value && value.EndsWith("]", StringComparison.Ordinal) then
                    let prefixLength = if value.StartsWith(@"@\[", StringComparison.Ordinal) then 3 else 2
                    let expression = value.Substring(prefixLength, value.Length - prefixLength - 1)
                    arithmeticVariablePattern.Matches(expression)
                    |> Seq.cast<System.Text.RegularExpressions.Match>
                    |> Seq.map (fun matched -> "@" + matched.Groups[1].Value)
                    |> Seq.distinct
                    |> Seq.filter sameFileNames.Contains
                    |> Seq.map (fun dependency ->
                        inv (ErrorCodes.SameFileScriptedVariableArithmetic name dependency) leaf)
                else
                    Seq.empty)
            |> Seq.toList
            |> function
                | [] -> OK
                | errors -> Invalid(Guid.NewGuid(), errors)

    let validateVariables: STLStructureValidator =
        fun os es ->
            let globalVarPairsFromEntities =
                os.GlobMatch("**/common/scripted_variables/*.txt")
                @ es.GlobMatch("**/common/scripted_variables/*.txt")
                |> List.map getDefinedVariableValues
                |> List.collect id

            // These collections are shared by every entity in the validation pass. Rebuilding
            // their balanced trees per entity dominates allocation in large workspaces.
            let globalVars =
                globalVarPairsFromEntities
                |> Seq.map fst
                |> Set.ofSeq

            let globalVarValues =
                globalVarPairsFromEntities
                |> Seq.distinctBy fst
                |> Map.ofSeq

            let nodes = es.All

            // Scan expanded nodes once per non-inline file so files without inline_script
            // expansions stay on the fast path, and collect every referenced inline template.
            let nodeInfos =
                nodes
                |> List.map (fun node ->
                    match tryGetInlineScriptName node.Position.FileName with
                    | Some scriptName ->
                        node, Some(scriptName.ToLowerInvariant()), false, System.Collections.Generic.HashSet<string>(), [], System.Collections.Generic.Dictionary<string, string>()
                    | None ->
                        let hasExpanded, referencedTemplates, hostPairs, expandedVarSources = collectExpandedInlineInfo node
                        node, None, hasExpanded, referencedTemplates, hostPairs, expandedVarSources)

            let inlineScriptsToValidate =
                let scripts = System.Collections.Generic.HashSet<string>(StringComparer.OrdinalIgnoreCase)
                for (_, selfScriptOpt, _, referencedTemplates, _, _) in nodeInfos do
                    match selfScriptOpt with
                    | Some s -> scripts.Add s |> ignore
                    | None -> ()
                    for s in referencedTemplates do
                        scripts.Add s |> ignore
                List.ofSeq scripts

            let allEntitiesByKey, logicalPathByFile =
                if List.isEmpty inlineScriptsToValidate then
                    [], Map.empty
                else
                    let allEntities =
                        os.Raw @ es.Raw
                        |> List.fold (fun acc struct (e, _) -> Map.add e.filepath e acc) Map.empty
                        |> Map.toList
                        |> List.map snd

                    let logicalByFile =
                        allEntities
                        |> List.fold (fun acc e -> Map.add (e.filepath.Replace('\\', '/')) (e.logicalpath.Replace('\\', '/')) acc) Map.empty

                    allEntities, logicalByFile

            // Stellaris 4.6 CreateInlineScriptReader creates an isolated CReader whose local
            // variable list starts empty; it never inherits parent or caller local @variables.
            // Own template definitions stay visible only inside that same template file.
            let inlineTemplateVarsByScript, callerNonGlobalVarSourcesByScript =
                if List.isEmpty inlineScriptsToValidate then
                    Map.empty, Map.empty
                else
                    let exactCallers = System.Collections.Generic.Dictionary<string, ResizeArray<Entity>>(StringComparer.OrdinalIgnoreCase)
                    let suffixCallers = System.Collections.Generic.Dictionary<string, ResizeArray<Entity>>(StringComparer.OrdinalIgnoreCase)
                    let patternCallers = ResizeArray<Entity * System.Text.RegularExpressions.Regex>()
                    let addTo (dict: System.Collections.Generic.Dictionary<string, ResizeArray<Entity>>) (key: string) (e: Entity) =
                        let mutable bucket = Unchecked.defaultof<_>
                        if not (dict.TryGetValue(key, &bucket)) then
                            bucket <- ResizeArray<Entity>()
                            dict.[key] <- bucket
                        if bucket.Count = 0 || not (obj.ReferenceEquals(bucket.[bucket.Count - 1], e)) then
                            bucket.Add(e)

                    let templateVars = System.Collections.Generic.Dictionary<string, Set<string> * Map<string, string>>(StringComparer.OrdinalIgnoreCase)
                    let ownVarPairsCache = System.Collections.Generic.Dictionary<string, (string * string) list>(StringComparer.Ordinal)

                    let getOwnVarPairs (caller: Entity) =
                        let mutable pairs = Unchecked.defaultof<_>
                        if not (ownVarPairsCache.TryGetValue(caller.filepath, &pairs)) then
                            pairs <-
                                if isScriptedVariablesPath caller.logicalpath then
                                    []
                                else
                                    getDefinedVariableValues caller.rawEntity
                            ownVarPairsCache.[caller.filepath] <- pairs
                        pairs

                    for e in allEntitiesByKey do
                        match tryGetInlineScriptName e.logicalpath with
                        | Some scriptName ->
                            let pairs = getOwnVarPairs e
                            let vars =
                                pairs
                                |> List.fold (fun acc (name, _) -> Set.add name acc) globalVars
                            let values =
                                (pairs, globalVarValues)
                                ||> List.foldBack (fun (name, value) acc -> Map.add name value acc)
                            templateVars.[scriptName.ToLowerInvariant()] <- (vars, values)
                        | None -> ()

                        let refs = collectInlineScriptRefs e.rawEntity
                        for rawRef in refs do
                            let norm = normalizeInlineScriptRef rawRef
                            if norm.IndexOf('$') >= 0 then
                                let rx =
                                    System.Text.RegularExpressions.Regex(
                                        inlineScriptPatternToRegex norm,
                                        System.Text.RegularExpressions.RegexOptions.IgnoreCase
                                    )
                                patternCallers.Add(e, rx)
                            else
                                addTo exactCallers norm e
                                let mutable slash = norm.IndexOf('/')
                                while slash >= 0 && slash + 1 < norm.Length do
                                    addTo suffixCallers (norm.Substring(slash + 1)) e
                                    slash <- norm.IndexOf('/', slash + 1)

                    let findCallers (target: string) =
                        let seen = System.Collections.Generic.HashSet<string>(StringComparer.Ordinal)
                        let result = ResizeArray<Entity>()
                        let inline add (e: Entity) =
                            if seen.Add(e.filepath) then result.Add(e)

                        let mutable bucket = Unchecked.defaultof<_>
                        if exactCallers.TryGetValue(target, &bucket) then
                            for i = 0 to bucket.Count - 1 do add bucket.[i]
                        if suffixCallers.TryGetValue(target, &bucket) then
                            for i = 0 to bucket.Count - 1 do add bucket.[i]
                        let mutable slash = target.IndexOf('/')
                        while slash >= 0 && slash + 1 < target.Length do
                            let suffix = target.Substring(slash + 1)
                            if exactCallers.TryGetValue(suffix, &bucket) then
                                for i = 0 to bucket.Count - 1 do add bucket.[i]
                            slash <- target.IndexOf('/', slash + 1)
                        for i = 0 to patternCallers.Count - 1 do
                            let e, rx = patternCallers.[i]
                            if not (seen.Contains e.filepath) && rx.IsMatch(target) then
                                add e
                        result

                    let sourcesMemo = System.Collections.Generic.Dictionary<string, Map<string, string>>(StringComparer.OrdinalIgnoreCase)

                    let rec collectCallerSources (targetScript: string) (visited: Set<string>) : Map<string, string> * bool =
                        let target = (normalizeInlineScriptRef targetScript).ToLowerInvariant()

                        if visited.Contains target then
                            Map.empty, true
                        elif visited.IsEmpty && sourcesMemo.ContainsKey target then
                            sourcesMemo.[target], false
                        else
                            let nextVisited = visited.Add target
                            let callers = findCallers target
                            let mutable merged = Map.empty<string, string>
                            let mutable sawCycle = false

                            for i = 0 to callers.Count - 1 do
                                let caller = callers.[i]
                                let callerPath = caller.logicalpath.Replace('\\', '/')
                                for (name, _) in getOwnVarPairs caller do
                                    if not (Map.containsKey name merged) then
                                        merged <- Map.add name callerPath merged

                                match tryGetInlineScriptName caller.logicalpath with
                                | Some callerScript ->
                                    let parentSources, parentCycle = collectCallerSources callerScript nextVisited
                                    if parentCycle then sawCycle <- true
                                    for kv in parentSources do
                                        if not (Map.containsKey kv.Key merged) then
                                            merged <- Map.add kv.Key kv.Value merged
                                | None -> ()

                            if visited.IsEmpty && not sawCycle then
                                sourcesMemo.[target] <- merged
                            merged, sawCycle

                    let templateVarsMap =
                        templateVars
                        |> Seq.map (fun kv -> kv.Key, kv.Value)
                        |> Map.ofSeq

                    let callerSourcesMap =
                        inlineScriptsToValidate
                        |> List.map (fun scriptName ->
                            let key = scriptName.ToLowerInvariant()
                            let sources, _ = collectCallerSources key Set.empty
                            key, sources)
                        |> Map.ofList

                    templateVarsMap, callerSourcesMap

            nodeInfos
            <&!!&>
            (fun (node, selfScriptOpt, hasExpanded, _, hostPairsFromScan, expandedVarSources) ->
                match selfScriptOpt with
                | Some scriptKey ->
                    let definedPairs = getDefinedVariableValues node
                    let defined = definedPairs |> List.map fst
                    let variables =
                        defined
                        |> List.fold (fun acc variable -> Set.add variable acc) globalVars
                    let variableValues =
                        (definedPairs, globalVarValues)
                        ||> List.foldBack (fun (name, value) values -> Map.add name value values)
                    let callerSources =
                        callerNonGlobalVarSourcesByScript
                        |> Map.tryFind scriptKey
                        |> Option.defaultValue Map.empty

                    checkUsedVariablesWithIsolation node (fun _ ->
                        variables, variableValues, fun varName -> Map.tryFind varName callerSources)
                    <&&> sameFileScriptedVariableArithmeticErrors node
                | None when not hasExpanded ->
                    let definedPairs = getDefinedVariableValues node
                    let defined = definedPairs |> List.map fst
                    let variables =
                        defined
                        |> List.fold (fun acc variable -> Set.add variable acc) globalVars
                    let variableValues =
                        (definedPairs, globalVarValues)
                        ||> List.foldBack (fun (name, value) values -> Map.add name value values)

                    checkUsedVariables node variables variableValues
                    <&&> sameFileScriptedVariableArithmeticErrors node
                | None ->
                    let hostDefinedNames =
                        hostPairsFromScan
                        |> List.fold (fun acc (name, _) -> Set.add name acc) Set.empty
                    let hostVars =
                        Set.union globalVars hostDefinedNames
                    let hostVarValues =
                        (hostPairsFromScan, globalVarValues)
                        ||> List.foldBack (fun (name, value) values -> Map.add name value values)
                    let normalizedNodePath = node.Position.FileName.Replace('\\', '/')
                    let hostLogicalPath =
                        logicalPathByFile
                        |> Map.tryFind normalizedNodePath
                        |> Option.defaultValue normalizedNodePath

                    let resolveLeaf (leaf: Leaf) =
                        if not (isFromExpandedInlineScript leaf) then
                            hostVars, hostVarValues, fun varName ->
                                match expandedVarSources.TryGetValue varName with
                                | true, src -> Some src
                                | false, _ -> None
                        else
                            let templateKeyOpt =
                                tryGetInlineScriptName leaf.Position.FileName
                                |> Option.map (fun s -> s.ToLowerInvariant())
                            let tplVars, tplVarValues =
                                match templateKeyOpt |> Option.bind (fun k -> Map.tryFind k inlineTemplateVarsByScript) with
                                | Some pair -> pair
                                | None -> globalVars, globalVarValues
                            let callerSources =
                                match templateKeyOpt |> Option.bind (fun k -> Map.tryFind k callerNonGlobalVarSourcesByScript) with
                                | Some m -> m
                                | None -> Map.empty
                            tplVars, tplVarValues, fun varName ->
                                if hostDefinedNames.Contains varName then
                                    Some hostLogicalPath
                                else
                                    Map.tryFind varName callerSources

                    checkUsedVariablesWithIsolation node resolveLeaf
                    <&&> sameFileScriptedVariableArithmeticErrors node)
    //x |> List.fold (<&&>) OK

    /// Make sure an event either has a mean_time_to_happen or is stopped from checking all the time
    /// Not mandatory, but performance reasons, suggested by Caligula
    /// Check "mean_time_to_happen", "is_triggered_only", "fire_only_once", "is_test_event",
    /// and "trigger = { always = no }".
    /// Create issue if none are true
    let validateEventValsInternal (event: Node) =
        let isMTTH = event.Has "mean_time_to_happen"
        let isTrig = event.Has "is_triggered_only"
        let isOnce = event.Has "fire_only_once"
        let isTest = event.Has "is_test_event"
        let isInherited = event.Has "base"

        let isAlwaysNo =
            match event.Child "trigger" with
            | Some t ->
                match t.Tag "always" with
                | Some(Bool b) when b = false -> true
                | _ -> false
            | None -> false

        let e =
            match isMTTH || isTrig || isOnce || isTest || isAlwaysNo || isInherited with
            | false -> Invalid(Guid.NewGuid(), [ inv ErrorCodes.EventEveryTick event ])
            | true -> OK

        e

    let validateEvents: STLStructureValidator =
        fun _ es ->
            let ships =
                es.AllOfTypeChildren EntityType.Events
                |> List.filter (fun e -> not (isInlineScriptFile e.Position.FileName))

            ships <&!&> (fun s -> validateEventValsInternal s)

    let private scriptedActionScopeOrderError =
        ErrorCodes.CustomError
            "In scripted_action, user_scope must be the first entry and scope must be the second entry"
            Severity.Error

    let validateScriptedActionScopeOrder: STLStructureValidator =
        fun _ es ->
            let entryOfChild child =
                match child with
                | LeafC leaf -> Some(leaf.Key, leaf.Position)
                | NodeC node -> Some(node.Key, node.Position)
                | LeafValueC leafValue -> Some(leafValue.Key, leafValue.Position)
                | ValueClauseC valueClause -> Some((valueClause :> IKeyPos).Key, valueClause.Position)
                | CommentC _ -> None

            let validateAction (action: Node) =
                let entries = action.AllArray |> Array.choose entryOfChild

                let firstOrderingError =
                    if entries.Length > 0 && not (fst entries.[0] == "user_scope") then
                        Some entries.[0]
                    elif entries.Length > 1 && not (fst entries.[1] == "scope") then
                        Some entries.[1]
                    else
                        None

                match firstOrderingError with
                | Some(key, position) ->
                    Invalid(Guid.NewGuid(), [ invManual scriptedActionScopeOrderError position key None ])
                | _ -> OK

            es.GlobMatchChildren("**/common/scripted_actions/*.txt") <&!&> validateAction

    let stellarisEventPreTriggers =
        [| "has_owner"
           "is_homeworld"
           "original_owner"
           "is_ai"
           "has_ground_combat"
           "is_capital"
           "is_occupied_flag" |]

    let stellarisPopJobPreTriggers =
        [| "has_owner"
           "is_enslaved"
           "is_being_purged"
           "is_being_assimilated"
           "has_planet"
           "is_sapient"
           "is_robotic" |]

    let private eventPreTriggersForType (eventKey: string) =
        match eventKey.ToLowerInvariant() with
        | "planet_event"
        | "colony_event"
        | "carrier_event" -> Some stellarisEventPreTriggers
        | "country_event" -> Some [| "is_ai" |]
        | "pop_event"
        | "pop_group_event" -> Some stellarisPopJobPreTriggers
        | "system_event" -> Some [| "has_owner"; "is_capital"; "is_occupied_flag" |]
        | "starbase_event" -> Some [| "has_owner"; "is_occupied_flag" |]
        | "leader_event" -> Some [| "has_owner"; "is_idle" |]
        | "situation_event" -> Some [| "has_owner" |]
        | _ -> None

    let validatePreTriggers: STLStructureValidator =
        fun _ es ->
            let events =
                es.AllOfTypeChildren EntityType.Events
                |> List.filter (fun e -> not (isInlineScriptFile e.Position.FileName))
                |> List.choose (fun e -> eventPreTriggersForType e.Key |> Option.map (fun pts -> e, pts))

            let eventToErrors (event: Node, allowedPreTriggers: string array) =
                match event.Child "trigger" with
                | None -> OK
                | Some trigger ->
                    trigger.Leaves
                    <&!&> (fun l ->
                        if Array.contains l.Key allowedPreTriggers then
                            Invalid(Guid.NewGuid(), [ inv (ErrorCodes.PossiblePretrigger l.Key) l ])
                        else
                            OK)

            let popjobs = es.GlobMatchChildren "**/common/pop_jobs/*.txt"

            let popjobToError (popjob: Node) =
                match popjob.Child "possible" with
                | None -> OK
                | Some possible ->
                    possible.Leaves
                    <&!&> (fun l ->
                        if Array.contains l.Key stellarisPopJobPreTriggers then
                            Invalid(Guid.NewGuid(), [ inv (ErrorCodes.PossiblePretrigger l.Key) l ])
                        else
                            OK)

            (events <&!&> eventToErrors) <&&> (popjobs <&!&> popjobToError)

    let valResearchLeader (area: string) (cat: string option) (node: Node) =
        let fNode =
            (fun (x: Node) children ->
                let results =
                    match x.Key with
                    | "research_leader" ->
                        match x.TagText "area" with
                        | "" -> Invalid(Guid.NewGuid(), [ inv ErrorCodes.ResearchLeaderArea x ])
                        | area2 when area <> area2 ->
                            Invalid(Guid.NewGuid(), [ inv (ErrorCodes.ResearchLeaderTech area area2) x ])
                        | _ -> OK
                    /// These aren't really required
                    // <&&>
                    // match cat, x.TagText "has_trait" with
                    // | None, _ -> OK
                    // | _, "" -> Invalid (Guid.NewGuid(), [inv S.Error x "This research_leader is missing required \"has_trait\""])
                    // | Some c, t when ("leader_trait_expertise_" + c) <> t -> Invalid (Guid.NewGuid(), [inv S.Warning x "This research_leader has the wrong expertise"])
                    // | _ -> OK
                    | _ -> OK

                results <&&> children)

        let fCombine = (<&&>)
        node |> (foldNode2 fNode fCombine OK)

    let valTechnology: STLStructureValidator =
        fun _ es ->
            let techs = es.GlobMatchChildren("**/common/technology/*.txt")

            let inner =
                fun (node: Node) ->
                    let area = node.TagText "area"

                    let cat =
                        node.Child "category"
                        |> Option.bind (fun c ->
                            c.AllArray
                            |> Array.tryPick (function
                                | LeafValueC lv -> Some(lv.Value.ToString())
                                | _ -> None))

                    let catres =
                        match cat with
                        | None -> Invalid(Guid.NewGuid(), [ inv ErrorCodes.TechCatMissing node ])
                        | Some _ -> OK

                    catres <&&> valResearchLeader area cat node

            techs <&!&> inner
    //techs |> List.map inner |> List.fold (<&&>) OK

    let addGeneratedModifiers (modifiers: ActualModifier list) (es: STLEntitySet) : ActualModifier list =
        let ships = es.GlobMatchChildren("**/common/ship_sizes/*.txt")
        let shipKeys = ships |> List.map (fun f -> f.Key)

        let shipModifierCreate =
            (fun k ->
                [ { ActualModifier.tag = "shipsize_" + k + "_build_speed_mult"
                    category = modifierCategoryManager.ParseModifier () "Starbases" }
                  // {tag = "shipsize_"+k+"_build_cost_mult"; category = modifierCategoryManager.ParseModifier() "Starbase" }
                  { tag = "shipsize_" + k + "_hull_mult"
                    category = modifierCategoryManager.ParseModifier () "Ships" }
                  { tag = "shipsize_" + k + "_hull_add"
                    category = modifierCategoryManager.ParseModifier () "Ships" }
                  { tag = "shipsize_" + k + "_evasion_mult"
                    category = modifierCategoryManager.ParseModifier () "Ships" }
                  { tag = "shipsize_" + k + "_disengage_chance_mult"
                    category = modifierCategoryManager.ParseModifier () "Ships" }
                  { tag = "shipsize_" + k + "_tracking_mult"
                    category = modifierCategoryManager.ParseModifier () "Ships" }
                  // {tag = "shipsize_"+k+"_damage_mult"; category = modifierCategoryManager.ParseModifier() "Ship" }
                  // {tag = "shipsize_"+k+"_evasion_addt"; category = modifierCategoryManager.ParseModifier() "Ship" }
                  // {tag = "shipsize_"+k+"_disengage_mult"; category = modifierCategoryManager.ParseModifier() "Ship" }
                  ])

        let shipModifiers = shipKeys |> List.collect shipModifierCreate

        let weaponTags =
            es.GlobMatch("**/common/component_tags/*.txt")
            |> List.collect (fun f -> f.LeafValues |> List.ofSeq)

        let weaponTagsModifierCreate =
            (fun k ->
                [ { ActualModifier.tag = k + "_weapon_damage_mult"
                    category = modifierCategoryManager.ParseModifier () "Ships" }
                  { tag = k + "_weapon_fire_rate_mult"
                    category = modifierCategoryManager.ParseModifier () "Ships" }
                  { tag = k + "_speed_mult"
                    category = modifierCategoryManager.ParseModifier () "Ships" } ])

        let weaponModifiers =
            weaponTags
            |> List.map (fun l -> l.Value.ToRawString())
            |> List.collect weaponTagsModifierCreate

        let econCategoryTriggeredModifierCreate (modType: string) (res: string) (node: Node) =
            let triggeredCat = node.TagText "key"

            seq {
                match node.Child "modifier_types" with
                | Some mt ->
                    if mt.LeafValues |> Seq.exists (fun lv -> lv.Key == "mult") then
                        yield
                            { ActualModifier.tag = triggeredCat + res + modType + "_mult"
                              category = modifierCategoryManager.ParseModifier () "Economic Units" }
                    else
                        ()

                    if mt.LeafValues |> Seq.exists (fun lv -> lv.Key == "add") then
                        yield
                            { ActualModifier.tag = triggeredCat + res + modType + "_add"
                              category = modifierCategoryManager.ParseModifier () "Economic Units" }
                    else
                        ()
                | None -> ()
            }

        let econCategoryModifierCreateGenerator (node: Node) =
            let econCat = node.Key

            (fun res ->
                [ match node.Child "generate_mult_modifiers" with
                  | Some gen ->
                      if gen.LeafValues |> Seq.exists (fun lv -> lv.Key == "cost") then
                          yield
                              { ActualModifier.tag = econCat + res + "_cost_mult"
                                category = modifierCategoryManager.ParseModifier () "Economic Units" }
                      else
                          ()

                      if gen.LeafValues |> Seq.exists (fun lv -> lv.Key == "produces") then
                          yield
                              { tag = econCat + res + "_produces_mult"
                                category = modifierCategoryManager.ParseModifier () "Economic Units" }
                      else
                          ()

                      if gen.LeafValues |> Seq.exists (fun lv -> lv.Key == "upkeep") then
                          yield
                              { tag = econCat + res + "_upkeep_mult"
                                category = modifierCategoryManager.ParseModifier () "Economic Units" }
                      else
                          ()
                  | None -> ()
                  match node.Child "generate_add_modifiers" with
                  | Some gen ->
                      if gen.LeafValues |> Seq.exists (fun lv -> lv.Key == "cost") then
                          yield
                              { ActualModifier.tag = econCat + res + "_cost_add"
                                category = modifierCategoryManager.ParseModifier () "Economic Units" }
                      else
                          ()

                      if gen.LeafValues |> Seq.exists (fun lv -> lv.Key == "produces") then
                          yield
                              { ActualModifier.tag = econCat + res + "_produces_add"
                                category = modifierCategoryManager.ParseModifier () "Economic Units" }
                      else
                          ()

                      if gen.LeafValues |> Seq.exists (fun lv -> lv.Key == "upkeep") then
                          yield
                              { ActualModifier.tag = econCat + res + "_upkeep_add"
                                category = modifierCategoryManager.ParseModifier () "Economic Units" }
                      else
                          ()
                  | None -> ()
                  yield!
                      (node.Childs "triggered_upkeep_modifier"
                       |> Seq.collect (econCategoryTriggeredModifierCreate "_upkeep" res))
                  yield!
                      (node.Childs "triggered_cost_modifier"
                       |> Seq.collect (econCategoryTriggeredModifierCreate "_cost" res))
                  yield!
                      (node.Childs "triggered_produces_modifier"
                       |> Seq.collect (econCategoryTriggeredModifierCreate "_produces" res)) ])

        let economicCategories = es.GlobMatchChildren("**/common/economic_categories/*.txt")

        let baseEconCategoryModifiersCreates =
            economicCategories |> List.map econCategoryModifierCreateGenerator

        let stratres = es.GlobMatchChildren("**/common/strategic_resources/*.txt")
        let srKeys = stratres |> List.map (fun f -> f.Key)

        let srModifierCreate =
            (fun k ->
                [ yield
                      { ActualModifier.tag = "country_resource_max_" + k + "_add"
                        category = modifierCategoryManager.ParseModifier () "Countries" }
                  // yield! (baseEconCategoryModifiersCreates |> List.collect (fun f -> f k))
                  yield! (baseEconCategoryModifiersCreates |> List.collect (fun f -> f ("_" + k))) ])

        let srModifiers =
            (baseEconCategoryModifiersCreates |> List.collect (fun f -> f ""))
            @ (srKeys |> List.collect srModifierCreate)

        let pop_cats =
            es.GlobMatchChildren("**/common/pop_categories/*.txt")
            |> List.map (fun f -> f.Key)

        let popCatModifierCreate =
            (fun k ->
                [ { ActualModifier.tag = "pop_cat_" + k + "_happiness"
                    category = modifierCategoryManager.ParseModifier () "Pops" }
                  { tag = "pop_cat_" + k + "_political_power"
                    category = modifierCategoryManager.ParseModifier () "Pops" } ])

        let popCatModifiers = pop_cats |> List.collect popCatModifierCreate

        let jobs =
            es.GlobMatchChildren("**/common/pop_jobs/*.txt") |> List.map (fun f -> f.Key)

        let jobModifierCreate =
            (fun k ->
                [ { ActualModifier.tag = "job_" + k + "_add"
                    category = modifierCategoryManager.ParseModifier () "Planets" }
                  { tag = "job_" + k + "_per_pop"
                    category = modifierCategoryManager.ParseModifier () "Planets" }
                  { tag = "job_" + k + "_per_crime"
                    category = modifierCategoryManager.ParseModifier () "Planets" } ])

        let jobModifiers = jobs |> List.collect jobModifierCreate

        let planetclasses = es.GlobMatchChildren("**/common/planet_classes/*.txt")
        let pcKeys = planetclasses |> List.map (fun f -> f.Key)

        let pcModifiers =
            pcKeys
            |> List.map (fun k ->
                { ActualModifier.tag = k + "_habitability"
                  category = modifierCategoryManager.ParseModifier () "Habitability" })

        let operationTags =
            es.GlobMatchChildren("**/common/espionage_operation_types/*.txt")
            |> List.map (fun o -> o.Key)

        let operationCatTags =
            es.GlobMatchChildren("**/common/espionage_operation_categories/*.txt")
            |> List.map (fun o -> o.Key)

        let operationTagModifierCreate =
            (fun k ->
                [ { ActualModifier.tag = k + "_speed_mult"
                    category = modifierCategoryManager.ParseModifier () "Espionage" }
                  { ActualModifier.tag = k + "_difficulty_add"
                    category = modifierCategoryManager.ParseModifier () "Espionage" }
                  { ActualModifier.tag = "hostile_" + k + "_difficulty_add"
                    category = modifierCategoryManager.ParseModifier () "Espionage" }
                  { ActualModifier.tag = "hostile_" + k + "_difficulty_mult"
                    category = modifierCategoryManager.ParseModifier () "Espionage" }
                  { ActualModifier.tag = k + "_skill_add"
                    category = modifierCategoryManager.ParseModifier () "Espionage" }
                  { ActualModifier.tag = k + "_skill_mult"
                    category = modifierCategoryManager.ParseModifier () "Espionage" } ])

        let operationModifiers =
            (operationTags @ operationCatTags) |> List.collect operationTagModifierCreate

        let buildingTags =
            es.GlobMatch("**/common/building_tags/*.txt")
            |> List.collect (fun f -> f.LeafValues |> List.ofSeq)

        let buildingTagModifierCreate =
            (fun k ->
                [ { ActualModifier.tag = k + "_construction_speed_mult"
                    category = modifierCategoryManager.ParseModifier () "Planets" }
                  { tag = k + "_build_cost_mult"
                    category = modifierCategoryManager.ParseModifier () "Planets" } ])

        let buildingModifiers =
            buildingTags
            |> List.map (fun l -> l.Value.ToRawString())
            |> List.collect buildingTagModifierCreate

        let buildingWithModCap =
            es.GlobMatchChildren("**/common/buildings/*.txt")
            |> List.filter (fun n -> n.TagText "is_capped_by_modifier" == "yes")

        let buildingWithModCapCreate =
            (fun k ->
                [ { ActualModifier.tag = k + "_max"
                    category = modifierCategoryManager.ParseModifier () "Planets" } ])

        let buildingWithModCapModifiers =
            buildingWithModCap
            |> List.map (fun n -> n.Key)
            |> List.collect buildingWithModCapCreate

        let countryTypeKeys =
            es.GlobMatchChildren("**/common/country_types/*.txt")
            |> List.map (fun f -> f.Key)

        let countryTypeModifiers =
            countryTypeKeys
            |> List.map (fun k ->
                { ActualModifier.tag = "damage_vs_country_type_" + k + "_mult"
                  category = modifierCategoryManager.ParseModifier () "Ships" })

        let speciesKeys =
            es.GlobMatchChildren("**/common/species_archetypes/*.txt")
            |> List.filter (fun s -> not (s.Has "uses_modifiers"))
            |> List.map (fun s -> s.Has "robotic", s.Key)

        let speciesModifiersCreate =
            (fun (robotic: bool, k) ->
                [ yield
                      { ActualModifier.tag = k + "_species_trait_points_add"
                        category = modifierCategoryManager.ParseModifier () "Countries" }
                  yield
                      { ActualModifier.tag = k + "_pop_happiness"
                        category = modifierCategoryManager.ParseModifier () "Pops" }
                  if not robotic then
                      yield!
                          [ { ActualModifier.tag = k + "_pop_growth_speed"
                              category = modifierCategoryManager.ParseModifier () "Planets" }
                            { ActualModifier.tag = k + "_pop_growth_from_immigration"
                              category = modifierCategoryManager.ParseModifier () "Planets" }
                            { ActualModifier.tag = k + "_pop_growth_reduction"
                              category = modifierCategoryManager.ParseModifier () "Planets" } ]

                  ])

        let speciesModifiers = speciesKeys |> List.collect speciesModifiersCreate

        let districts =
            es.GlobMatchChildren("**/common/districts/*.txt")
            |> List.filter (fun d -> not (d.TagText "is_capped_by_modifier" == "no"))

        let districtModifiers =
            districts
            |> List.map (fun k ->
                { ActualModifier.tag = k.Key + "_max"
                  category = modifierCategoryManager.ParseModifier () "Planets" })

        let popEthicKeys =
            es.GlobMatchChildren("**/common/ethics/*.txt") |> List.map (fun s -> s.Key)

        let popEthicModifiers =
            popEthicKeys
            |> List.map (fun k ->
                { ActualModifier.tag = "pop_" + k + "_attraction_mult"
                  category = modifierCategoryManager.ParseModifier () "Pops" })

        let techCategoryKeys =
            es.GlobMatchChildren("**/common/technology/category/*.txt")
            |> List.map (fun s -> s.Key)

        let techCatModifiers =
            techCategoryKeys
            |> List.map (fun k ->
                { ActualModifier.tag = "category_" + k + "_research_speed_mult"
                  category = modifierCategoryManager.ParseModifier () "Countries" })

        shipModifiers
        @ weaponModifiers
        @ srModifiers
        @ popCatModifiers
        @ jobModifiers
        @ pcModifiers
        @ buildingModifiers
        @ countryTypeModifiers
        @ speciesModifiers
        @ modifiers
        @ buildingWithModCapModifiers
        @ districtModifiers
        @ popEthicModifiers
        @ techCatModifiers
        @ operationModifiers

    let getTechnologies (es: STLEntitySet) =
        let techs = es.AllOfTypeChildren EntityType.Technology

        let inner =
            fun (t: Node) ->
                let name = t.Key

                let prereqs =
                    t.Child "prerequisites"
                    |> Option.map (fun c -> c.LeafValues |> Seq.toList |> List.map (fun v -> v.Value.ToRawString()))
                    |> Option.defaultValue []

                name, prereqs

        techs |> List.map inner



    let validateTechnologies: STLFileValidator =
        fun resourceAPI es ->
            let os = resourceAPI.AllEntities() |> EntitySet
            // let timer = new System.Diagnostics.Stopwatch()
            // timer.Start()
            let getPrereqs (b: Node) : obj list =
                match b.Child "prerequisites" with
                | None -> []
                | Some p -> p.LeafValues |> List.ofSeq |> List.map (fun lv -> upcast lv.Value.ToRawString())
            // let getPrereqsPar lists = lists |> PSeq.collect (fun ns -> List.collect getPrereqs ns) |> List.ofSeq
            let getPrereqGen (e: Entity) : obj list =
                if
                    List.contains
                        e.entityType
                        [ EntityType.Buildings
                          EntityType.ShipSizes
                          EntityType.SectionTemplates
                          EntityType.ComponentTemplates
                          EntityType.StrategicResources
                          EntityType.Armies
                          EntityType.Edicts
                          EntityType.TileBlockers
                          EntityType.Deposits
                          EntityType.Decisions
                          EntityType.Traits ]
                then
                    List.collect getPrereqs e.entity.Children
                else
                    []

            // let buildingPrereqs = os.AllOfTypeChildren EntityType.Buildings @ es.AllOfTypeChildren EntityType.Buildings// |> List.collect getPrereqs
            // let shipsizePrereqs = os.AllOfTypeChildren EntityType.ShipSizes @ es.AllOfTypeChildren EntityType.ShipSizes// |> List.collect getPrereqs
            // let sectPrereqs = os.AllOfTypeChildren EntityType.SectionTemplates @ es.AllOfTypeChildren EntityType.SectionTemplates// |> List.collect getPrereqs
            // let compPrereqs = os.AllOfTypeChildren EntityType.ComponentTemplates @ es.AllOfTypeChildren EntityType.ComponentTemplates// |> List.collect getPrereqs
            // let stratResPrereqs = os.AllOfTypeChildren EntityType.StrategicResources @ es.AllOfTypeChildren EntityType.StrategicResources// |> List.collect getPrereqs
            // let armyPrereqs = os.AllOfTypeChildren EntityType.Armies @ es.AllOfTypeChildren EntityType.Armies// |> List.collect getPrereqs
            // let edictPrereqs = os.AllOfTypeChildren EntityType.Edicts @ es.AllOfTypeChildren EntityType.Edicts// |> List.collect getPrereqs
            // let tileBlockPrereqs = os.AllOfTypeChildren EntityType.TileBlockers @ es.AllOfTypeChildren EntityType.TileBlockers// |> List.collect getPrereqs
            // let allPrereqs = getPrereqsPar [buildingPrereqs; shipsizePrereqs;sectPrereqs; compPrereqs; stratResPrereqs; armyPrereqs; edictPrereqs; tileBlockPrereqs; ] |> Set.ofList
            // log "Tech validator time: %i" timer.ElapsedMilliseconds; timer.Restart()
            let allPrereqs =
                os.AddOrGetCached "techprereqs" getPrereqGen
                |> List.map (fun s -> s :?> string)
                |> Set.ofList

            let hastechs =
                resourceAPI.AllEntities()
                |> Seq.collect (fun struct (a, b) ->
                    b.Force().Referencedtypes
                    |> Option.bind (Map.tryFind "technology")
                    |> Option.defaultValue [])
                |> Seq.map (fun x -> x.name.GetString())

            // let hastechs =
            // (es.AllWithData |> List.collect (fun (_, d) -> d.Force().Hastechs))
            // @ (os.AllWithData |> List.collect (fun (_, d) -> d.Force().Hastechs))
            // log "Tech validator time: %i" timer.ElapsedMilliseconds; timer.Restart()
            let allPrereqs =
                hastechs
                |> Seq.fold (fun (set: Collections.Set<string>) key -> set.Add key) allPrereqs
            //let allPrereqs = buildingPrereqs @ shipsizePrereqs @ sectPrereqs @ compPrereqs @ stratResPrereqs @ armyPrereqs @ edictPrereqs @ tileBlockPrereqs @ getAllTechPreqreqs os @ getAllTechPreqreqs es |> Set.ofList
            let techList = getTechnologies os @ getTechnologies es
            // log "Tech validator time: %i" timer.ElapsedMilliseconds; timer.Restart()
            let techPrereqs = techList |> List.collect snd |> Set.ofList
            // log "Tech validator time: %i" timer.ElapsedMilliseconds; timer.Restart()
            let techChildren =
                techList
                |> List.map (fun (name, _) -> name, Set.contains name techPrereqs)
                // let techChildren = getTechnologies os @ getTechnologies es
                //                     |> (fun l -> l |> List.map (fun (name, _) -> name, l |> List.exists (fun (_, ts2) -> ts2 |> List.contains name)))
                |> List.filter snd
                |> List.map fst
                |> Set.ofList

            // log "Tech validator time: %i" timer.ElapsedMilliseconds; timer.Restart()
            let techs = es.AllOfTypeChildren EntityType.Technology
            // log "Tech validator time: %i" timer.ElapsedMilliseconds; timer.Restart()
            let inner (t: Node) =
                let isPreReq = t.Has "prereqfor_desc"
                let isMod = t.Has "modifier"
                let hasChildren = techChildren |> Set.contains t.Key
                let isUsedElsewhere = allPrereqs |> Set.contains t.Key

                let isWeightZero =
                    t.Tag "weight"
                    |> (function
                    | Some(Value.Int 0L) -> true
                    | _ -> false)

                let isWeightFactorZero =
                    t.Child "weight_modifier"
                    |> Option.map (fun wm ->
                        wm.Tag "factor"
                        |> (function
                        | Some(Value.Float 0.00m) -> true
                        | _ -> false))
                    |> Option.defaultValue false

                let hasFeatureFlag = t.Has "feature_flags"

                if
                    isPreReq
                    || isMod
                    || hasChildren
                    || isUsedElsewhere
                    || isWeightZero
                    || isWeightFactorZero
                    || hasFeatureFlag
                then
                    OK
                else
                    Invalid(Guid.NewGuid(), [ inv (ErrorCodes.UnusedTech t.Key) t ])

            let res = techs <&!&> inner
            // log "Tech validator time: %i" timer.ElapsedMilliseconds; timer.Restart()
            res



    let validateShipDesigns: STLStructureValidator =
        fun os es ->
            let ship_designs = es.AllOfTypeChildren EntityType.GlobalShipDesigns

            let section_templates =
                os.AllOfTypeChildren EntityType.SectionTemplates
                @ es.AllOfTypeChildren EntityType.SectionTemplates

            let weapons =
                os.AllOfTypeChildren EntityType.ComponentTemplates
                @ es.AllOfTypeChildren EntityType.ComponentTemplates

            let getWeaponInfo (w: Node) =
                match w.Key with
                | "weapon_component_template" -> Some(w.TagText "key", ("weapon", w.TagText "size"))
                | "strike_craft_component_template" -> Some(w.TagText "key", ("strike_craft", w.TagText "size"))
                | "utility_component_template" -> Some(w.TagText "key", ("utility", w.TagText "size"))
                | _ -> None

            let weaponInfo = weapons |> List.choose getWeaponInfo |> Map.ofList

            let getSectionInfo (s: Node) =
                match s.Key with
                | "ship_section_template" ->
                    let inner (n: Node) =
                        n.TagText "name", (n.TagText "slot_type", n.TagText "slot_size")

                    let component_slots = s.Childs "component_slot" |> List.ofSeq |> List.map inner

                    let createUtilSlot (prefix: string) (size: string) (i: int64) =
                        if i < 0L || i > 10_000L then []
                        else List.init (int i) (fun index -> prefix + sprintf "%i" (index + 1), ("utility", size))

                    let smalls =
                        s.Tag "small_utility_slots"
                        |> (function
                        | Some(Value.Int i) -> createUtilSlot "SMALL_UTILITY_" "small" i
                        | _ -> [])

                    let med =
                        s.Tag "medium_utility_slots"
                        |> (function
                        | Some(Value.Int i) -> createUtilSlot "MEDIUM_UTILITY_" "medium" i
                        | _ -> [])

                    let large =
                        s.Tag "large_utility_slots"
                        |> (function
                        | Some(Value.Int i) -> createUtilSlot "LARGE_UTILITY_" "large" i
                        | _ -> [])

                    let aux =
                        s.Tag "aux_utility_slots"
                        |> (function
                        | Some(Value.Int i) -> createUtilSlot "AUX_UTILITY_" "aux" i
                        | _ -> [])

                    let all = (component_slots @ smalls @ med @ large @ aux) |> Map.ofList
                    Some(s.TagText "key", all)
                | _ -> None

            let sectionInfo = section_templates |> List.choose getSectionInfo |> Map.ofList

            let validateComponent (section: string) (sectionMap: Collections.Map<string, string * string>) (c: Node) =
                let slot = c.TagText "slot"
                let slotFound = sectionMap |> Map.tryFind slot

                match slotFound, c.Tag "template" with
                | None, _ -> Invalid(Guid.NewGuid(), [ inv (ErrorCodes.MissingSectionSlot section slot) c ])
                | Some _, None -> OK
                | Some _, Some _ ->
                    let template = c.TagText "template"
                    match weaponInfo |> Map.tryFind template with
                    | None -> Invalid(Guid.NewGuid(), [ inv (ErrorCodes.UnknownComponentTemplate template) c ])
                    | Some _ -> OK
            // TODO: Rewrite this
            // if sType == tType && sSize == tSize then OK else Invalid (Guid.NewGuid(), [inv (ErrorCodes.MismatchedComponentAndSlot slot sSize template tSize) c])

            let defaultTemplates =
                [ "DEFAULT_COLONIZATION_SECTION"
                  "DEFAULT_COLONIZATION_SECTION2"
                  "DEFAULT_CONSTRUCTION_SECTION"
                  "DEFAULT_SCIENCESHIP_SECTION"
                  "DEFAULT_TRANSPORT_SECTION" ]

            let validateSection (s: Node) =
                let section = s.TagText "template"

                if defaultTemplates |> List.contains section then
                    OK
                else
                    let sectionFound = sectionInfo |> Map.tryFind section

                    match sectionFound with
                    | None -> Invalid(Guid.NewGuid(), [ inv (ErrorCodes.UnknownSectionTemplate section) s ])
                    | Some smap -> s.Childs "component" <&!&> validateComponent section smap

            let validateDesign (d: Node) =
                d.Childs "section" <&!&> validateSection

            ship_designs <&!&> validateDesign


    let validatePlanetKillers: STLStructureValidator =
        fun os es ->
            let planetkillers =
                es.AllOfTypeChildren EntityType.ComponentTemplates
                |> List.filter (fun ct -> ct.TagText "type" = "planet_killer")

            let onactions =
                (os.AllOfTypeChildren EntityType.OnActions
                 @ es.AllOfTypeChildren EntityType.OnActions)
                |> List.map (fun c -> c.Key)

            let scriptedtriggers =
                (os.AllOfTypeChildren EntityType.ScriptedTriggers
                 @ es.AllOfTypeChildren EntityType.ScriptedTriggers)
                |> List.map (fun c -> c.Key)

            let inner (node: Node) =
                let key = node.TagText "key"
                let on_action = "on_destroy_planet_with_" + key
                let trigger = "can_destroy_planet_with_" + key

                (if List.exists ((==) on_action) onactions then
                     OK
                 else
                     Invalid(
                         Guid.NewGuid(),
                         [ inv
                               (ErrorCodes.PlanetKillerMissing(
                                   sprintf "Planet killer %s is missing on_action %s" key on_action
                               ))
                               node ]
                     ))
                <&&> (if List.exists ((==) trigger) scriptedtriggers then
                          OK
                      else
                          Invalid(
                              Guid.NewGuid(),
                              [ inv
                                    (ErrorCodes.PlanetKillerMissing(
                                        sprintf "Planet killer %s is missing scripted trigger %s" key trigger
                                    ))
                                    node ]
                          ))

            planetkillers <&!&> inner


    let validateIfElse: STLStructureValidator =
        fun _ es ->
            let codeBlocks = es.AllEffects

            let fNode =
                (fun (x: Node) children ->
                    if x.Key == "if" && x.Has "else" && not (x.Has "if") then
                        children
                    else
                        let nodes =
                            x.Children
                            |> List.map (fun n -> n.Key)
                            |> List.filter (fun n -> n == "if" || n == "else" || n == "else_if")

                        let checkNext (prevWasIf: bool) (key: string) =
                            match prevWasIf with
                            | true -> (key == "if" || key == "else_if"), None
                            | false ->
                                match key with
                                | y when y == "if" -> true, None
                                | y when y == "else" || y == "else_if" ->
                                    false, Some(Invalid(Guid.NewGuid(), [ inv ErrorCodes.IfElseOrder x ]))
                                | _ -> false, None

                        let _, res =
                            nodes
                            |> List.fold
                                (fun (s, r: ValidationResult option) n -> if r.IsSome then s, r else checkNext s n)
                                (false, None)

                        match res with
                        | None -> children
                        | Some r -> r <&&> children)

            codeBlocks <&!&> (foldNode2 fNode (<&&>) OK)


    let validateDeprecatedSetName: STLStructureValidator =
        fun _ es ->
            let effects = es.AllEffects

            let fNode =
                fun (x: Node) children ->
                    if x.Key == "set_empire_name" || x.Key == "set_planet_name" then
                        Invalid(Guid.NewGuid(), [ inv ErrorCodes.DeprecatedSetName x ]) <&&> children
                    else
                        children

            effects <&!&> (foldNode2 fNode (<&&>) OK)

    let validateEconomicCatAIBudget: LookupValidator<_> =
        fun lu os es ->
            let budgets =
                (os.GlobMatchChildren("**/ai_budget/*.txt")
                 @ es.GlobMatchChildren("**/ai_budget/*.txt"))
                |> List.map (fun b -> b.TagText "category")
                |> Set.ofList

            let econs = es.GlobMatchChildren("**/economic_categories/*.txt")

            let econWithParent =
                (os.GlobMatchChildren("**/economic_categories/*.txt") @ econs)
                |> List.choose (fun e ->
                    if e.Has "parent" then
                        Some(e.Key, e.TagText "parent")
                    else
                        None)
                |> Map.ofList

            let rec checkKey (key: string) =
                if Set.contains key budgets then
                    true
                else
                    match econWithParent |> Map.tryFind key with
                    | Some k -> checkKey k
                    | None -> false

            let checkEcon (econ: Node) =
                let key = econ.Key

                if checkKey key then
                    OK
                else
                    Invalid(
                        Guid.NewGuid(),
                        [ inv
                              ((ErrorCodes.CustomError(
                                  sprintf "Economic category %s nor any of its parents have an ai_budget" econ.Key
                              ))
                                  Severity.Warning)
                              econ ]
                    )

            econs <&!&> checkEcon

    /// Cost classes considered expensive enough to flag inside blocks the engine
    /// evaluates frequently. The per-command fact table lives in the rule files as
    /// `## cost` metadata (consumed via engineCostMap); this set is only the
    /// classification of those facts.
    let hotContextExpensiveCosts =
        Set.ofList [ "o(n)_galaxy"; "o(n^2)"; "combat"; "script_eval" ]

    let private aliasCommandName (rule: CWTools.Rules.NewRule) =
        match fst rule with
        | CWTools.Rules.NodeRule(CWTools.Rules.SpecificField(CWTools.Rules.SpecificValue tokens), _)
        | CWTools.Rules.LeafRule(CWTools.Rules.SpecificField(CWTools.Rules.SpecificValue tokens), _) ->
            Some(CWTools.Utilities.StringResource.stringManager.GetStringForIDs tokens)
        | _ -> None

    /// Map of trigger/effect command name to normalised (lowercase) cost class,
    /// built from `## cost` metadata on alias rules. Empty when no loaded rule
    /// declares a cost.
    let engineCostMap (configRules: CWTools.Rules.RootRule array) =
        configRules
        |> Array.choose (function
            | CWTools.Rules.AliasRule(("trigger" | "effect"), rule) ->
                match (snd rule).cost with
                | Some cost ->
                    aliasCommandName rule
                    |> Option.map (fun name -> name.ToLowerInvariant(), cost.Trim().ToLowerInvariant())
                | None -> None
            | _ -> None)
        |> Map.ofArray

    let private expensiveCommandErrors (costMap: Map<string, string>) (context: string) (block: Node) =
        let check (key: string) pos =
            match costMap |> Map.tryFind (key.ToLowerInvariant()) with
            | Some cost when hotContextExpensiveCosts.Contains cost ->
                Some(invManual (ErrorCodes.HotContextCost key cost context) pos key None)
            | _ -> None

        let rec walk (node: Node) acc =
            let acc =
                match check node.Key node.Position with
                | Some e -> e :: acc
                | None -> acc

            let acc =
                node.Leaves
                |> Seq.fold
                    (fun acc (leaf: Leaf) ->
                        match check leaf.Key leaf.Position with
                        | Some e -> e :: acc
                        | None -> acc)
                    acc

            node.Children |> List.fold (fun acc child -> walk child acc) acc

        walk block []

    let collectHotBlocks (es: EntitySet<_>) : (string * Node) list =
        let notInline (node: Node) = not (isInlineScriptFile node.Position.FileName)

        let hotBlocksByName (names: string list) (label: string) (entity: Node) =
            entity.Children
            |> List.choose (fun c ->
                if names |> List.exists (fun n -> c.Key == n) then
                    Some(label + " " + c.Key, c)
                else
                    None)

        let fileHotBlocks (pattern: string) (collect: Node -> (string * Node) list) : (string * Node) list =
            es.GlobMatchChildren(pattern) |> List.filter notInline |> List.collect collect

        let triggeredBlocks (entity: Node) : (string * Node) list =
            entity
            |> foldNode7 (fun (node: Node) (acc: (string * Node) list) ->
                if node.Key.StartsWith("triggered_", StringComparison.OrdinalIgnoreCase)
                   && node.Has "trigger" then
                    ("triggered modifier", node) :: acc
                else
                    acc)

        let eventHotBlocks (event: Node) =
            match event.Child "mean_time_to_happen" with
            | Some mtth ->
                mtth.Childs "modifier"
                |> Seq.map (fun m -> "mean_time_to_happen modifier", m)
                |> List.ofSeq
            | None -> []

        List.concat
            [ fileHotBlocks "**/common/jobs/*.txt" (hotBlocksByName [ "weight"; "possible" ] "job")
              fileHotBlocks "**/common/pop_jobs/*.txt" (fun entity ->
                  hotBlocksByName [ "weight"; "possible" ] "job" entity @ triggeredBlocks entity)
              fileHotBlocks "**/common/decisions/*.txt" (hotBlocksByName [ "potential"; "allow" ] "decision")
              fileHotBlocks "**/common/casus_belli/*.txt" (hotBlocksByName [ "potential" ] "casus belli")
              fileHotBlocks "**/common/buildings/*.txt" triggeredBlocks
              fileHotBlocks "**/common/districts/*.txt" triggeredBlocks
              fileHotBlocks "**/common/zones/*.txt" triggeredBlocks
              fileHotBlocks "**/common/factions/*.txt" (hotBlocksByName [ "can_join_faction"; "is_potential"; "can_pop_group_join_factions" ] "faction")
              fileHotBlocks "**/common/pop_faction_types/*.txt" (hotBlocksByName [ "can_join_faction"; "is_potential"; "can_pop_group_join_factions" ] "faction")
              fileHotBlocks "**/common/edicts/*.txt" (hotBlocksByName [ "potential"; "allow" ] "edict")
              fileHotBlocks "**/common/special_projects/*.txt" (hotBlocksByName [ "abort_trigger"; "fail_trigger" ] "special project")
              fileHotBlocks "**/common/situations/*.txt" (hotBlocksByName [ "abort_trigger"; "fail_trigger"; "can_progress" ] "situation")
              fileHotBlocks "**/common/archaeological_site_types/*.txt" (hotBlocksByName [ "visible" ] "archaeological site")
              fileHotBlocks "**/common/technology/*.txt" (hotBlocksByName [ "weight_modifier"; "potential" ] "technology")
              fileHotBlocks "**/common/colony_automation/*.txt" (hotBlocksByName [ "available"; "potential" ] "colony automation")
              fileHotBlocks "**/common/game_rules/*.txt" (fun entity -> entity.Children |> List.map (fun c -> "game_rule", c))
              es.AllOfTypeChildren EntityType.Events
              |> List.filter notInline
              |> List.collect eventHotBlocks ]

    let validateHotContextCost: LookupValidator<_> =
        fun lu _ es ->
            let costMap = engineCostMap lu.configRules

            if costMap.IsEmpty then
                OK
            else
                let hotBlocks = collectHotBlocks es

                let errors =
                    hotBlocks
                    |> Seq.collect (fun (label, block) -> expensiveCommandErrors costMap label block)
                    |> List.ofSeq

                match errors with
                | [] -> OK
                | errors -> Invalid(Guid.NewGuid(), errors)

    let syncEffectMap (configRules: CWTools.Rules.RootRule array) =
        configRules
        |> Array.choose (function
            | CWTools.Rules.AliasRule("effect", rule) ->
                match (snd rule).syncEffect with
                | Some sync ->
                    aliasCommandName rule
                    |> Option.map (fun name -> name.ToLowerInvariant(), sync.Trim().ToLowerInvariant())
                | None -> None
            | _ -> None)
        |> Map.ofArray

    let private isLoopBlock (key: string) =
        key.StartsWith("every_", StringComparison.OrdinalIgnoreCase)
        || key.StartsWith("for_each_", StringComparison.OrdinalIgnoreCase)
        || key == "while"

    let validateSyncEffectsInLoop: LookupValidator<_> =
        fun lu _ es ->
            let syncMap = syncEffectMap lu.configRules

            if syncMap.IsEmpty then
                OK
            else
                let rec checkNode (currentLoop: string option) (loopDepth: int) (node: Node) : CWError list =
                    let isLoop = isLoopBlock node.Key
                    let activeLoop = if isLoop then Some node.Key else currentLoop
                    let activeDepth = if isLoop then loopDepth + 1 else loopDepth

                    let errorsFromNodeKey =
                        match currentLoop with
                        | Some loopKey ->
                            match syncMap |> Map.tryFind (node.Key.ToLowerInvariant()) with
                            | Some "pop_jobs" ->
                                [ invManual (ErrorCodes.PopJobSyncEffectInLoop node.Key loopKey) node.Position node.Key None ]
                            | Some "heavy" ->
                                [ invManual (ErrorCodes.CreateCountryInLoop loopKey (loopDepth >= 2)) node.Position node.Key None ]
                            | _ -> []
                        | None -> []

                    let errorsFromLeaves =
                        match activeLoop with
                        | Some loopKey ->
                            node.Leaves
                            |> Seq.choose (fun leaf ->
                                match syncMap |> Map.tryFind (leaf.Key.ToLowerInvariant()) with
                                | Some "pop_jobs" ->
                                    Some(invManual (ErrorCodes.PopJobSyncEffectInLoop leaf.Key loopKey) leaf.Position leaf.Key None)
                                | Some "heavy" ->
                                    Some(invManual (ErrorCodes.CreateCountryInLoop loopKey (activeDepth >= 2)) leaf.Position leaf.Key None)
                                | _ -> None)
                            |> List.ofSeq
                        | None -> []

                    let childErrors =
                        node.Children |> List.collect (checkNode activeLoop activeDepth)

                    errorsFromNodeKey @ errorsFromLeaves @ childErrors

                let notInline (node: Node) = not (isInlineScriptFile node.Position.FileName)
                let errors =
                    es.All
                    |> List.filter notInline
                    |> List.collect (checkNode None 0)

                match errors with
                | [] -> OK
                | errors -> Invalid(Guid.NewGuid(), errors)

    let private isContainerIterator (key: string) =
        let k = key.ToLowerInvariant()
        (k.StartsWith("every_", StringComparison.Ordinal) || k.StartsWith("any_", StringComparison.Ordinal) || k.StartsWith("count_", StringComparison.Ordinal))
        && (k.Contains("pop_group") || k.Contains("pop_job") || k.Contains("planet") || k.Contains("colony") || k.Contains("ship"))

    let private isUpwardScopeHop (key: string) =
        match key.ToLowerInvariant().TrimEnd('?') with
        | "owner"
        | "space_owner"
        | "overlord"
        | "from"
        | "prev"
        | "root" -> true
        | _ -> false

    let validateNestedScopeIteration: STLStructureValidator =
        fun _ es ->
            let notInline (node: Node) = not (isInlineScriptFile node.Position.FileName)

            let rec walk (outerIter: string option) (hop: string option) (node: Node) : CWError list =
                let k = node.Key
                let isIter = isContainerIterator k
                let isHop = isUpwardScopeHop k

                let selfError =
                    match outerIter, hop with
                    | Some outer, Some h when isIter ->
                        [ invManual (ErrorCodes.NestedScopeIteration k outer h) node.Position k None ]
                    | _ -> []

                let nextOuter =
                    if isIter && outerIter.IsNone then Some k else outerIter

                let nextHop =
                    if nextOuter.IsSome && isHop then Some k else hop

                let childErrors =
                    node.Children |> List.collect (walk nextOuter nextHop)

                selfError @ childErrors

            let errors =
                es.All
                |> List.filter notInline
                |> List.collect (walk None None)

            match errors with
            | [] -> OK
            | errors -> Invalid(Guid.NewGuid(), errors)

    let private isWeightBlock (key: string) =
        match key.ToLowerInvariant() with
        | "weight"
        | "weight_modifier"
        | "ai_weight"
        | "drop_weight"
        | "random_weight" -> true
        | _ -> false

    let validateZeroFactorInWeightModifier: STLStructureValidator =
        fun _ es ->
            let notInline (node: Node) = not (isInlineScriptFile node.Position.FileName)

            let isZeroLeaf (leaf: Leaf) =
                let k = leaf.Key.ToLowerInvariant()
                if k == "factor" || k == "mult" then
                    let v = leaf.Value.ToRawString().Trim()
                    v == "0" || v == "0.0" || v == "0.00"
                else
                    false

            let rec checkWeightNode (inWeight: bool) (node: Node) : CWError list =
                let nowInWeight = inWeight || isWeightBlock node.Key

                let errors =
                    if nowInWeight && node.Key == "modifier" then
                        node.Leaves
                        |> Seq.filter isZeroLeaf
                        |> Seq.map (fun leaf -> inv ErrorCodes.ZeroFactorInWeightModifier leaf)
                        |> List.ofSeq
                    else
                        []

                let childErrors = node.Children |> List.collect (checkWeightNode nowInWeight)
                errors @ childErrors

            let errors =
                es.All
                |> List.filter notInline
                |> List.collect (checkWeightNode false)

            match errors with
            | [] -> OK
            | errors -> Invalid(Guid.NewGuid(), errors)

    let validateCrossScopeVariableInLoop: STLStructureValidator =
        fun _ es ->
            let notInline (node: Node) = not (isInlineScriptFile node.Position.FileName)

            let isCrossScopeVar (s: string) =
                let trimmed = s.Trim()
                match trimmed.IndexOf('.') with
                | dot when dot > 0 ->
                    let prefix = trimmed.Substring(0, dot).ToLowerInvariant()
                    match prefix with
                    | "owner" | "root" | "from" | "prev" | "space_owner" | "solar_system" | "capital_scope"
                    | "overlord" | "controller" | "starbase" | "sector" | "federation" | "ideology" -> true
                    | _ -> false
                | _ -> false

            let rec walkLoop (currentLoop: string option) (node: Node) : CWError list =
                let isLoop = isLoopBlock node.Key
                let nextLoop = if isLoop then Some node.Key else currentLoop

                let leafErrors =
                    match nextLoop with
                    | Some loopKey ->
                        node.Leaves
                        |> Seq.choose (fun leaf ->
                            let k = leaf.Key
                            let v = leaf.Value.ToRawString()
                            if isCrossScopeVar k then
                                Some(invManual (ErrorCodes.CrossScopeVariableInLoop k loopKey) leaf.Position k None)
                            elif (k == "which" || k == "value" || k == "variable") && isCrossScopeVar v then
                                Some(invManual (ErrorCodes.CrossScopeVariableInLoop v loopKey) leaf.Position v None)
                            else
                                None)
                        |> List.ofSeq
                    | None -> []

                let childErrors = node.Children |> List.collect (walkLoop nextLoop)
                leafErrors @ childErrors

            let errors =
                es.All
                |> List.filter notInline
                |> List.collect (walkLoop None)

            match errors with
            | [] -> OK
            | errors -> Invalid(Guid.NewGuid(), errors)

    let validateDuplicateScopeChaining: STLStructureValidator =
        fun _ es ->
            let notInline (node: Node) = not (isInlineScriptFile node.Position.FileName)

            let isScopeChain (key: string) =
                if key.Contains "." then
                    let parts = key.Split('.')
                    parts.Length >= 2 && parts |> Array.forall (fun p ->
                        match p.ToLowerInvariant().TrimEnd('?') with
                        | "prev" | "from" | "root" | "this" | "owner" | "space_owner" | "capital_scope" | "solar_system"
                        | "overlord" | "controller" | "starbase" | "sector" | "federation" | "ideology" -> true
                        | _ -> false)
                else
                    false

            let rec walkNode (node: Node) : CWError list =
                let duplicates =
                    node.Children
                    |> List.filter (fun c -> isScopeChain c.Key)
                    |> List.groupBy (fun c -> c.Key.ToLowerInvariant())
                    |> List.filter (fun (_, group) -> group.Length >= 2)
                    |> List.collect (fun (_, group) ->
                        group
                        |> List.skip 1
                        |> List.map (fun child ->
                            invManual (ErrorCodes.DuplicateScopeChaining child.Key group.Length) child.Position child.Key None))

                let childErrors = node.Children |> List.collect walkNode
                duplicates @ childErrors

            let errors =
                es.All
                |> List.filter notInline
                |> List.collect walkNode

            match errors with
            | [] -> OK
            | errors -> Invalid(Guid.NewGuid(), errors)

    let private unsafeScopeTargets =
        Set.ofList [ "owner"; "space_owner"; "overlord"; "capital_scope"; "controller"; "starbase"; "sector"; "federation"; "ideology"; "from"; "prev" ]

    let validateUnsafeScopeSwitchInHotContext: LookupValidator<_> =
        fun _ _ es ->
            let hotBlocks = collectHotBlocks es

            let checkBlock (context: string) (root: Node) : CWError list =
                let rec walk (node: Node) =
                    let selfError =
                        let k = node.Key.ToLowerInvariant()
                        if unsafeScopeTargets.Contains k && not (node.Key.EndsWith('?')) then
                            [ invManual (ErrorCodes.UnsafeScopeSwitchInHotContext node.Key context) node.Position node.Key None ]
                        else
                            []

                    let childErrors = node.Children |> List.collect walk
                    selfError @ childErrors

                root.Children |> List.collect walk

            let errors =
                hotBlocks
                |> List.collect (fun (label, block) -> checkBlock label block)

            match errors with
            | [] -> OK
            | errors -> Invalid(Guid.NewGuid(), errors)

    let validateInlineScriptHighUsage: STLStructureValidator =
        fun _ es ->
            let notInline (node: Node) = not (isInlineScriptFile node.Position.FileName)

            let collectUsage (node: Node) : (string * CWTools.Utilities.Position.range) list =
                let fromLeaves =
                    node.Leaves
                    |> Seq.choose (fun l ->
                        if l.Key.StartsWith("inline_script", StringComparison.OrdinalIgnoreCase) then
                            Some(l.Value.ToRawString().Trim().Trim('"'), l.Position)
                        else
                            None)
                    |> List.ofSeq

                let fromNodes =
                    node.Children
                    |> List.choose (fun c ->
                        if c.Key.StartsWith("inline_script", StringComparison.OrdinalIgnoreCase) then
                            match c.Leafs "script" |> Seq.tryHead with
                            | Some s -> Some(s.Value.ToRawString().Trim().Trim('"'), c.Position)
                            | None -> None
                        else
                            None)

                fromLeaves @ fromNodes

            let allUsages =
                es.All
                |> List.filter notInline
                |> List.collect (fun entity ->
                    let acc = ResizeArray<string * CWTools.Utilities.Position.range>()
                    let rec walk (n: Node) =
                        for item in collectUsage n do acc.Add item
                        for child in n.Children do walk child
                    walk entity
                    acc |> List.ofSeq)

            let grouped =
                allUsages
                |> List.groupBy fst
                |> List.filter (fun (_, occurrences) -> occurrences.Length > 20)

            let errors =
                grouped
                |> List.collect (fun (path, occurrences) ->
                    occurrences
                    |> List.map (fun (_, pos) ->
                        invManual (ErrorCodes.InlineScriptHighUsage path occurrences.Length) pos path None))

            match errors with
            | [] -> OK
            | errors -> Invalid(Guid.NewGuid(), errors)

    let validateMtthWithModifier: STLStructureValidator =
        fun _ es ->
            let eventToErrors (event: Node) =
                match event.Child "mean_time_to_happen" with
                | Some mtth when mtth.Childs "modifier" |> Seq.isEmpty |> not ->
                    Invalid(Guid.NewGuid(), [ inv ErrorCodes.MtthWithModifier mtth ])
                | _ -> OK

            es.AllOfTypeChildren EntityType.Events
            |> List.filter (fun e -> not (isInlineScriptFile e.Position.FileName))
            <&!&> eventToErrors

    let private dynamicNameDirectKey (key: string) =
        key.EndsWith("_flag", StringComparison.OrdinalIgnoreCase)
        || key.IndexOf("event_target", StringComparison.OrdinalIgnoreCase) >= 0
        || key == "save_scope_as"
        || key.EndsWith("_variable", StringComparison.OrdinalIgnoreCase)
        || key == "is_variable_set"
        || key.EndsWith("_point_of_interest", StringComparison.OrdinalIgnoreCase)

    let private isVariableDynamicBlock (parentKey: string) =
        parentKey.EndsWith("_variable", StringComparison.OrdinalIgnoreCase)
        || parentKey.EndsWith("_to_variable", StringComparison.OrdinalIgnoreCase)
        || parentKey == "check_variable"
        || parentKey == "check_variable_arithmetic"
        || parentKey == "round_variable_to_closest"
        || parentKey == "set_variable_to_random_value"
        || parentKey == "get_galaxy_setup_value"

    let private dynamicNameLeafApplies (parentKey: string) (leafKey: string) =
        dynamicNameDirectKey leafKey
        || (leafKey == "flag" && parentKey.EndsWith("_flag", StringComparison.OrdinalIgnoreCase))
        || (leafKey == "key" && parentKey == "set_saved_date")
        || (leafKey == "id" && parentKey == "create_point_of_interest")
        || ((leafKey == "which" || leafKey == "variable") && isVariableDynamicBlock parentKey)

    let private dynamicNameDigitSuffixError (leaf: Leaf) =
        let value = leaf.Value.ToRawString()

        match value.IndexOf('@') with
        | at when at > 0 ->
            let baseName = value.Substring(0, at)
            let last = baseName.[baseName.Length - 1]

            if last >= '0' && last <= '9' then
                Some(inv (ErrorCodes.DynamicNameDigitSuffix value) leaf)
            else
                None
        | _ -> None

    let validateDynamicNameDigitSuffix: STLStructureValidator =
        fun _ es ->
            let entityToErrors =
                foldNode7 (fun (node: Node) acc ->
                    node.Leaves
                    |> Seq.fold
                        (fun acc (leaf: Leaf) ->
                            if dynamicNameLeafApplies node.Key leaf.Key then
                                match dynamicNameDigitSuffixError leaf with
                                | Some e -> e :: acc
                                | None -> acc
                            else
                                acc)
                        acc)

            let errors =
                es.All
                |> List.filter (fun e -> not (isInlineScriptFile e.Position.FileName))
                |> List.collect entityToErrors

            match errors with
            | [] -> OK
            | errors -> Invalid(Guid.NewGuid(), errors)

    /// Stellaris 4.6 script folders whose root-level CReader loop does not check token 0x438
    /// (inline_script) / call CreateInlineScriptReader. Verified against the 4.6 decompilation.
    /// Nested inline_script inside definition blocks in these folders still expands normally.
    let unsupportedTopLevelInlineScriptDirs =
        [| "common/solar_system_initializers"
           "common/start_screen_messages"
           "common/component_templates"
           "common/global_ship_designs"
           "common/scripted_variables"
           "common/random_names/base"
           "common/section_templates"
           "common/component_sets"
           "common/species_names"
           "common/random_names"
           "common/scripted_loc"
           "common/game_rules"
           "common/on_actions"
           "common/defines"
           "common/colors" |]

    let private tryMatchUnsupportedTopLevelInlineDir (logicalPath: string) =
        let normalized = logicalPath.Replace('\\', '/').TrimStart('/')
        unsupportedTopLevelInlineScriptDirs
        |> Array.tryFind (fun dir ->
            normalized.StartsWith(dir + "/", StringComparison.OrdinalIgnoreCase))

    let validateTopLevelInlineScriptUnsupported: STLStructureValidator =
        fun _ es ->
            let errors =
                es.Raw
                |> List.collect (fun struct (entity, _) ->
                    if isInlineScriptFile entity.logicalpath then
                        []
                    else
                        match tryMatchUnsupportedTopLevelInlineDir entity.logicalpath with
                        | None -> []
                        | Some folder ->
                            let rawRoot = entity.rawEntity
                            rawRoot.AllArray
                            |> Array.choose (function
                                | NodeC n when n.Key.Equals("inline_script", StringComparison.OrdinalIgnoreCase) ->
                                    Some(invManual (ErrorCodes.TopLevelInlineScriptUnsupported folder) n.Position "inline_script" None)
                                | LeafC l when l.Key.Equals("inline_script", StringComparison.OrdinalIgnoreCase) ->
                                    Some(invManual (ErrorCodes.TopLevelInlineScriptUnsupported folder) l.Position "inline_script" None)
                                | _ -> None)
                            |> Array.toList)

            match errors with
            | [] -> OK
            | errors -> Invalid(Guid.NewGuid(), errors)

    /// Stellaris 4.6 string-list fields parsed by CReader::ReadUniform<CString> or CDistrictType::ReadMember
    /// convert_to loop, neither of which checks token 0x438 (inline_script) / CreateInlineScriptReader.
    /// Replacing the entire field block from its parent definition via inline_script remains valid.
    let inlineScriptUnsupportedListKeys =
        System.Collections.Generic.HashSet<string>(
            [| "convert_to"
               "building_sets"
               "upgrades"
               "prerequisites"
               "zone_slots"
               "size_restriction"
               "class_restriction"
               "tags"
               "ai_tags"
               "point_defence_targets" |],
            StringComparer.OrdinalIgnoreCase
        )

    let validateInlineScriptInsideStringList: STLStructureValidator =
        let rec collectErrors (node: Node) (acc: CWError list) =
            let isListNode = inlineScriptUnsupportedListKeys.Contains node.Key
            let mutable current = acc

            for child in node.AllArray do
                match child with
                | NodeC n ->
                    if isListNode && n.Key.Equals("inline_script", StringComparison.OrdinalIgnoreCase) then
                        current <-
                            invManual (ErrorCodes.InlineScriptInsideStringListUnsupported node.Key) n.Position "inline_script" None
                            :: current
                    current <- collectErrors n current
                | LeafC l ->
                    if isListNode && l.Key.Equals("inline_script", StringComparison.OrdinalIgnoreCase) then
                        current <-
                            invManual (ErrorCodes.InlineScriptInsideStringListUnsupported node.Key) l.Position "inline_script" None
                            :: current
                | _ -> ()

            current

        fun _ es ->
            let errors =
                es.Raw
                |> List.collect (fun struct (entity, _) ->
                    match collectErrors entity.rawEntity [] with
                    | [] -> []
                    | list -> list |> List.rev)

            match errors with
            | [] -> OK
            | errors -> Invalid(Guid.NewGuid(), errors)

    let private quotedAtVarRefRegex =
        System.Text.RegularExpressions.Regex(@"^@(?:[A-Za-z_][A-Za-z0-9_]*|\$[A-Za-z0-9_]+\$)$", System.Text.RegularExpressions.RegexOptions.Compiled)

    let private scriptedVarDefKeyRegex =
        System.Text.RegularExpressions.Regex(@"^@[A-Za-z][A-Za-z0-9_]*$", System.Text.RegularExpressions.RegexOptions.Compiled)

    let private numericLiteralRegex =
        System.Text.RegularExpressions.Regex(@"^-?(?:\d+(?:\.\d+)?|\.\d+)$", System.Text.RegularExpressions.RegexOptions.Compiled)

    let private pureMacroParamRegex =
        System.Text.RegularExpressions.Regex(@"^\$[A-Za-z_][A-Za-z0-9_]*(?:\|[^$]*)?\$$", System.Text.RegularExpressions.RegexOptions.Compiled)

    let private scriptValuePipeRegex =
        System.Text.RegularExpressions.Regex(@"(?:^|[^A-Za-z0-9_])value:([A-Za-z_][A-Za-z0-9_]*)\|((?:[^|\r\n]*\|)+)", System.Text.RegularExpressions.RegexOptions.Compiled)

    let private unquotedOpenPipeRegex =
        System.Text.RegularExpressions.Regex(@"(?:^|[^A-Za-z0-9_])value:[A-Za-z_][A-Za-z0-9_]*\|((?:[^|\r\n]*\|)+)$", System.Text.RegularExpressions.RegexOptions.Compiled)

    let private scriptValueCallRegex =
        System.Text.RegularExpressions.Regex(@"(?:^|[^A-Za-z0-9_])value:([A-Za-z_][A-Za-z0-9_]*)", System.Text.RegularExpressions.RegexOptions.Compiled)

    /// Fields whose values are user-facing text, logs, or nullable display strings where
    /// quotes may intentionally hold spaces, empty strings, or literal '@' characters.
    let private textOrNullableParamKeys =
        System.Collections.Generic.HashSet<string>(
            [| "log"
               "desc"
               "title"
               "text"
               "custom_tooltip"
               "name"
               "localization"
               "localisation"
               "fail_text"
               "success_text"
               "response_text"
               "variable_string"
               "tooltip"
               "description"
               "set_name"
               "message"
               "event_name"
               "desc_override"
               "loc_key"
               "localized_name"
               "flavor"
               "header"
               "button_text"
               "summary"
               "custom_text"
               "first_name"
               "second_name"
               "last_name"
               "full_names"
               "regnal_first_names"
               "regnal_second_names"
               "prefix"
               "suffix"
               "plural"
               "adj"
               "adjective"
               "ship_name"
               "fleet_name"
               "planet_name"
               "system_name"
               "empire_name"
               "ruler_title" |],
            StringComparer.OrdinalIgnoreCase
        )

    let private atRefExcludedKeys =
        System.Collections.Generic.HashSet<string>(
            Seq.append textOrNullableParamKeys [ "key"; "custom_gui"; "picture" ],
            StringComparer.OrdinalIgnoreCase
        )

    let private isQuotedParamTemplateFile (logicalPath: string) =
        let normalized = logicalPath.Replace('\\', '/').TrimStart('/')
        normalized.EndsWith(".txt", StringComparison.OrdinalIgnoreCase)
        && (normalized.StartsWith("common/inline_scripts/", StringComparison.OrdinalIgnoreCase)
            || normalized.StartsWith("common/scripted_effects/", StringComparison.OrdinalIgnoreCase)
            || normalized.StartsWith("common/scripted_triggers/", StringComparison.OrdinalIgnoreCase)
            || normalized.StartsWith("common/script_values/", StringComparison.OrdinalIgnoreCase))

    let private checkScriptValuePipeQuotedArgs (rawText: string) (pos: CWTools.Utilities.Position.range) (key: string) (acc: CWError list) =
        if not (rawText.Contains("value:", StringComparison.OrdinalIgnoreCase) && rawText.Contains('|')) then
            acc
        else
            let mutable current = acc
            for m in scriptValuePipeRegex.Matches rawText do
                let argsSegment = m.Groups.[2].Value
                let parts = argsSegment.Split('|')
                let pairCount = (parts.Length - 1) / 2
                for i in 0 .. pairCount - 1 do
                    let argVal = parts.[i * 2 + 1].Trim()
                    if argVal.Length >= 2 && argVal.StartsWith("\"") && argVal.EndsWith("\"") then
                        current <-
                            invManual (ErrorCodes.QuotedScriptValuePipeArg argVal) pos key None
                            :: current
            current

    let private isWaitingForPipeArgValue (rawText: string) =
        if not (rawText.Contains("value:", StringComparison.OrdinalIgnoreCase) && rawText.EndsWith("|", StringComparison.Ordinal)) then
            false
        else
            let m = unquotedOpenPipeRegex.Match rawText
            if not m.Success then
                false
            else
                let mutable pipeCount = 0
                for ch in m.Groups.[1].Value do
                    if ch = '|' then
                        pipeCount <- pipeCount + 1
                pipeCount % 2 = 1

    /// CW294 — Stellaris 4.6 quote errors verified from decompilation:
    /// 1) Quoted "@[...]" or "@var" (isQuoted=1 skipped by ParseAdvancedStatementWithVariables)
    /// 2) Quoted numeric "@var = \"123\"" (stored as token 0xf instead of 0xc by RegisterVariableInList)
    /// 3) Quoted inner values inside script_value pipe syntax value:fn|ARG|"val"| (unquoted splits token; outer-quoted keeps literal quotes in ReadTriggerModifierOrScriptValue)
    let validateQuotedParameterBreaksEvaluation: STLStructureValidator =
        let rec findNextNonComment (arr: Child array) (startIdx: int) =
            let mutable i = startIdx
            let mutable found = -1
            while i < arr.Length && found = -1 do
                match arr.[i] with
                | CommentC _ -> i <- i + 1
                | _ -> found <- i
            found

        let rec collectErrors (node: Node) (acc: CWError list) =
            let mutable current = acc
            let children = node.AllArray
            for idx in 0 .. children.Length - 1 do
                match children.[idx] with
                | NodeC n ->
                    current <- collectErrors n current
                | LeafC l ->
                    let rawVal = l.Value.ToRawString()
                    let trimmed = rawVal.Trim()
                    let isQuotedVal =
                        match l.Value with
                        | Value.QString _ -> true
                        | _ -> false
                    if isQuotedVal then
                        if trimmed.StartsWith("@[", StringComparison.Ordinal)
                           && trimmed.EndsWith("]", StringComparison.Ordinal)
                           && not (l.Key.Equals("log", StringComparison.OrdinalIgnoreCase)) then
                            current <-
                                invManual (ErrorCodes.QuotedInlineArithmetic trimmed) l.Position l.Key None
                                :: current
                        elif scriptedVarDefKeyRegex.IsMatch l.Key && numericLiteralRegex.IsMatch trimmed then
                            current <-
                                invManual (ErrorCodes.QuotedNumericScriptedVar l.Key trimmed) l.Position l.Key None
                                :: current
                        elif quotedAtVarRefRegex.IsMatch trimmed && not (atRefExcludedKeys.Contains l.Key) then
                            current <-
                                invManual (ErrorCodes.QuotedScriptedVarRef trimmed) l.Position l.Key None
                                :: current

                    if not (textOrNullableParamKeys.Contains l.Key) then
                        current <- checkScriptValuePipeQuotedArgs rawVal l.Position l.Key current
                        if not isQuotedVal && isWaitingForPipeArgValue trimmed then
                            let nextIdx = findNextNonComment children (idx + 1)
                            if nextIdx <> -1 then
                                match children.[nextIdx] with
                                | LeafValueC nextLv ->
                                    match nextLv.Value with
                                    | Value.QString _ ->
                                        let quotedArg = sprintf "\"%s\"" (nextLv.Value.ToRawString())
                                        current <-
                                            invManual (ErrorCodes.QuotedScriptValuePipeArg quotedArg) nextLv.Position l.Key None
                                            :: current
                                    | _ -> ()
                                | _ -> ()
                | LeafValueC lv ->
                    let rawVal = lv.Value.ToRawString()
                    let trimmed = rawVal.Trim()
                    let isQuotedVal =
                        match lv.Value with
                        | Value.QString _ -> true
                        | _ -> false
                    if isQuotedVal then
                        if trimmed.StartsWith("@[", StringComparison.Ordinal)
                           && trimmed.EndsWith("]", StringComparison.Ordinal) then
                            current <-
                                invManual (ErrorCodes.QuotedInlineArithmetic trimmed) lv.Position trimmed None
                                :: current
                        elif quotedAtVarRefRegex.IsMatch trimmed then
                            current <-
                                invManual (ErrorCodes.QuotedScriptedVarRef trimmed) lv.Position trimmed None
                                :: current

                    current <- checkScriptValuePipeQuotedArgs rawVal lv.Position trimmed current
                    if not isQuotedVal && isWaitingForPipeArgValue trimmed then
                        let nextIdx = findNextNonComment children (idx + 1)
                        if nextIdx <> -1 then
                            match children.[nextIdx] with
                            | LeafValueC nextLv ->
                                match nextLv.Value with
                                | Value.QString _ ->
                                    let quotedArg = sprintf "\"%s\"" (nextLv.Value.ToRawString())
                                    current <-
                                        invManual (ErrorCodes.QuotedScriptValuePipeArg quotedArg) nextLv.Position trimmed None
                                        :: current
                                | _ -> ()
                            | _ -> ()
                | _ -> ()
            current

        fun _ es ->
            let errors =
                es.Raw
                |> List.collect (fun struct (entity, _) ->
                    let normalized = entity.logicalpath.Replace('\\', '/')
                    if not (normalized.EndsWith(".txt", StringComparison.OrdinalIgnoreCase)) then
                        []
                    else
                        match collectErrors entity.rawEntity [] with
                        | [] -> []
                        | list -> list |> List.rev)

            match errors with
            | [] -> OK
            | errors -> Invalid(Guid.NewGuid(), errors)

    /// CW295 — Informational hint for pure quoted macro parameters ("$PARAM$") inside
    /// inline_script, scripted_effect, scripted_trigger, and script_value templates where
    /// the surrounding field is not known to hold spaced/empty/literal text.
    let validateRedundantQuotedParameter: STLStructureValidator =
        let rec collectErrors (node: Node) (acc: CWError list) =
            let mutable current = acc
            for child in node.AllArray do
                match child with
                | NodeC n ->
                    current <- collectErrors n current
                | LeafC l ->
                    match l.Value with
                    | Value.QString _ when not (textOrNullableParamKeys.Contains l.Key) ->
                        let trimmed = l.Value.ToRawString().Trim()
                        if pureMacroParamRegex.IsMatch trimmed then
                            current <-
                                invManual (ErrorCodes.RedundantQuotedParameter trimmed) l.Position l.Key None
                                :: current
                    | _ -> ()
                | LeafValueC lv ->
                    match lv.Value with
                    | Value.QString _ ->
                        let trimmed = lv.Value.ToRawString().Trim()
                        if pureMacroParamRegex.IsMatch trimmed then
                            current <-
                                invManual (ErrorCodes.RedundantQuotedParameter trimmed) lv.Position trimmed None
                                :: current
                    | _ -> ()
                | _ -> ()
            current

        fun _ es ->
            let errors =
                es.Raw
                |> List.collect (fun struct (entity, _) ->
                    if not (isQuotedParamTemplateFile entity.logicalpath) then
                        []
                    else
                        match collectErrors entity.rawEntity [] with
                        | [] -> []
                        | list -> list |> List.rev)

            match errors with
            | [] -> OK
            | errors -> Invalid(Guid.NewGuid(), errors)

    /// CW296 — Stellaris 4.6 PostInit recursion depth limits verified from decompilation:
    ///   common/scripted_effects  : 5  (CEffectDatabase::PostInit, effect.cpp:0x49)
    ///   common/scripted_triggers : 10 (CTriggerDatabase::PostInit, trigger.cpp:0x62)
    ///   common/script_values     : 10 (CScriptableLookupValueDatabase::PostInit, scriptvalue.cpp:0xe6)
    /// Note: inline_script expands at parse time (CreateInlineScriptReader) with no hardcoded
    /// engine depth cap and does not consume PostInit depth.
    let private effectTriggerSubBlockKeys =
        System.Collections.Generic.HashSet<string>(
            [| "limit"; "trigger"; "potential"; "allow"; "show_if"; "visible"; "enabled" |],
            StringComparer.OrdinalIgnoreCase
        )

    let validateScriptedRecursionDepth: STLStructureValidator =
        let checkCategory
            (es: EntitySet<STLComputedData>)
            (folderPrefix: string)
            (kind: string)
            (engineFn: string)
            (limit: int)
            (isScriptValue: bool)
            (skipTriggerSubBlocks: bool)
            : CWError list =

            let defs =
                System.Collections.Generic.Dictionary<string, Node>(StringComparer.OrdinalIgnoreCase)

            for struct (entity, _) in es.Raw do
                let normalized = entity.logicalpath.Replace('\\', '/').TrimStart('/')
                if normalized.StartsWith(folderPrefix, StringComparison.OrdinalIgnoreCase)
                   && normalized.EndsWith(".txt", StringComparison.OrdinalIgnoreCase) then
                    for child in entity.entity.AllArray do
                        match child with
                        | NodeC n
                            when not (n.Key.Equals("inline_script", StringComparison.OrdinalIgnoreCase))
                                 && not (n.Key.StartsWith("@", StringComparison.Ordinal))
                                 && not (n.Key.Contains("$")) ->
                            defs.[n.Key] <- n
                        | _ -> ()

            if defs.Count = 0 then
                []
            else
                let collectEdges (root: Node) =
                    let edges = System.Collections.Generic.HashSet<string>(StringComparer.OrdinalIgnoreCase)
                    let rec walk (node: Node) =
                        for child in node.AllArray do
                            match child with
                            | NodeC n ->
                                if not (skipTriggerSubBlocks && effectTriggerSubBlockKeys.Contains n.Key) then
                                    if not isScriptValue && defs.ContainsKey n.Key then
                                        edges.Add n.Key |> ignore
                                    walk n
                            | LeafC l ->
                                if isScriptValue then
                                    let raw = l.Value.ToRawString()
                                    if raw.Contains("value:", StringComparison.OrdinalIgnoreCase) then
                                        for m in scriptValueCallRegex.Matches raw do
                                            let target = m.Groups.[1].Value
                                            if defs.ContainsKey target then
                                                edges.Add target |> ignore
                                else
                                    if defs.ContainsKey l.Key then
                                        edges.Add l.Key |> ignore
                            | LeafValueC lv ->
                                if isScriptValue then
                                    let raw = lv.Value.ToRawString()
                                    if raw.Contains("value:", StringComparison.OrdinalIgnoreCase) then
                                        for m in scriptValueCallRegex.Matches raw do
                                            let target = m.Groups.[1].Value
                                            if defs.ContainsKey target then
                                                edges.Add target |> ignore
                                | _ -> ()
                    walk root
                    edges |> Seq.toList

                let adjacency =
                    System.Collections.Generic.Dictionary<string, string list>(StringComparer.OrdinalIgnoreCase)
                for kv in defs do
                    adjacency.[kv.Key] <- collectEdges kv.Value

                let memo =
                    System.Collections.Generic.Dictionary<string, int * string list>(StringComparer.OrdinalIgnoreCase)
                let cycleReported =
                    System.Collections.Generic.HashSet<string>(StringComparer.OrdinalIgnoreCase)
                let findings = ResizeArray<CWError>()

                let rec dfs (name: string) (stack: string list) (visiting: System.Collections.Generic.HashSet<string>) : int * string list * bool =
                    match memo.TryGetValue name with
                    | true, (d, path) -> d, path, false
                    | false, _ ->
                        visiting.Add name |> ignore
                        let mutable bestDepth = 1
                        let mutable bestPath = [ name ]
                        let mutable hadCycle = false
                        let nextStack = name :: stack
                        for target in adjacency.[name] do
                            if visiting.Contains target then
                                hadCycle <- true
                                let cycleTail =
                                    nextStack
                                    |> List.takeWhile (fun s -> not (s.Equals(target, StringComparison.OrdinalIgnoreCase)))
                                    |> fun rest -> (target :: rest) |> List.rev
                                let cycleChain = String.Join(" -> ", target :: cycleTail)
                                if cycleReported.Add target then
                                    let node = defs.[target]
                                    findings.Add(
                                        invManual
                                            (ErrorCodes.ScriptedRecursionCycle kind target engineFn cycleChain)
                                            node.Position
                                            target
                                            None
                                    )
                            else
                                let childDepth, childPath, childCycle = dfs target nextStack visiting
                                if childCycle then hadCycle <- true
                                if 1 + childDepth > bestDepth then
                                    bestDepth <- 1 + childDepth
                                    let capped =
                                        if childPath.Length > limit + 1 then
                                            childPath |> List.take (limit + 1)
                                        else
                                            childPath
                                    bestPath <- name :: capped
                        visiting.Remove name |> ignore
                        if not hadCycle then
                            memo.[name] <- (bestDepth, bestPath)
                        bestDepth, bestPath, hadCycle

                for kv in defs do
                    let name = kv.Key
                    let depth, path, hadCycle = dfs name [] (System.Collections.Generic.HashSet<string>(StringComparer.OrdinalIgnoreCase))
                    if not hadCycle && depth > limit then
                        let chain = String.Join(" -> ", path)
                        findings.Add(
                            invManual
                                (ErrorCodes.ScriptedRecursionDepthExceeded kind name depth limit engineFn chain)
                                kv.Value.Position
                                name
                                None
                        )

                findings |> Seq.toList

        fun _ es ->
            let errors =
                checkCategory es "common/scripted_effects/" "scripted_effect" "CEffectDatabase::PostInit" 5 false true
                @ checkCategory es "common/scripted_triggers/" "scripted_trigger" "CTriggerDatabase::PostInit" 10 false false
                @ checkCategory es "common/script_values/" "script_value" "CScriptableLookupValueDatabase::PostInit" 10 true false

            match errors with
            | [] -> OK
            | errors -> Invalid(Guid.NewGuid(), errors)