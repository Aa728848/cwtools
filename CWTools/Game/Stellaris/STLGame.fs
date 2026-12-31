namespace CWTools.Games.Stellaris

open System
open System.Collections.Generic
open System.Diagnostics
open System.Threading
open System.Threading.Tasks
open CWTools.Game
open CWTools.Parser
open CWTools.Process
open CWTools.Utilities.Position
open CWTools.Utilities.Utils2
open CWTools.Validation.Stellaris.STLValidation
open CWTools.Validation
open CWTools.Validation.ValidationCore
open CWTools.Localisation
open CWTools.Localisation.STL
open CWTools.Common
open CWTools.Common.STLConstants
open CWTools.Process.Scopes.STL
open CWTools.Validation.Stellaris.STLLocalisationValidation
open CWTools.Validation.Stellaris.STLEventValidation
open CWTools.Validation.Stellaris.STLLocalisationString
open CWTools.Utilities
open CWTools.Validation.Stellaris.Graphics
open CWTools.Games
open CWTools.Games.Stellaris
open CWTools.Rules
open CWTools.Validation.Common.CommonValidation
open CWTools.Process.Scopes
open CWTools.Process.Scopes.Scopes
open System.Text
open CWTools.Games.LanguageFeatures
open CWTools.Validation.LocalisationString
open CWTools.Games.Helpers
open System.IO
open CWTools.Process.Localisation
open System.Linq
open System.Collections.Generic

module STLGameFunctions =
    type GameObject = GameObject<STLComputedData, STLLookup>

    let createLocDynamicSettings (lookup: Lookup) =
        let definedEventTargets =
            Array.append
                (lookup.varDefInfo.TryFind "event_target"
                 |> Option.defaultValue [||]
                 |> Array.map fst)
                (lookup.varDefInfo.TryFind "global_event_target"
                 |> Option.defaultValue [||]
                 |> Array.map fst)

        let savedEventTargets =
            lookup.savedEventTargets
            |> Seq.map (fun (name, _, scope) -> name, scope)

        let eventTargets =
            Seq.append
                (definedEventTargets |> Seq.map (fun name -> name, scopeManager.AnyScope))
                savedEventTargets
            |> Seq.distinct
            |> Array.ofSeq

        let definedVariables =
            (lookup.varDefInfo.TryFind "variable"
             |> Option.defaultValue [||]
             |> Seq.map fst
             |> IgnoreCaseStringSet)

        { scriptedLocCommands = lookup.scriptedLoc |> Array.map (fun s -> s, [ scopeManager.AnyScope ])
          eventTargets = eventTargets
          setVariables = definedVariables }

    /// Build exact links only for saved event-target names that have one
    /// unambiguous scope across the loaded project. Ambiguous names deliberately
    /// keep the legacy Any fallback until context-sensitive propagation can
    /// distinguish their call paths.
    let savedEventTargetLinks (lookup: Lookup) =
        let byName = Dictionary<string, struct (string * Scope * bool)>(StringComparer.OrdinalIgnoreCase)
        for name, _, scope in lookup.savedEventTargets do
            if not (String.IsNullOrWhiteSpace name) && name.IndexOf('$') < 0 then
                match byName.TryGetValue(name) with
                | false, _ -> byName.[name] <- struct (name, scope, false)
                | true, struct (firstName, firstScope, ambiguous) ->
                    if not ambiguous && not (scope.Equals firstScope) then
                        byName.[name] <- struct (firstName, firstScope, true)

        let links = ResizeArray<Effect>()
        let anyScope = scopeManager.AnyScope
        for kv in byName do
            let struct (name, scope, ambiguous) = kv.Value
            if not ambiguous && not (scope.Equals anyScope) then
                links.Add(
                    ScopedEffect(
                        "event_target:" + name,
                        scopeManager.AllScopes,
                        scope,
                        EffectType.Link,
                        "Saved event target",
                        "",
                        true
                    )
                    :> Effect
                )
        List.ofSeq links

    /// The entries scripted definitions are inferred against: the current ones minus the
    /// previous scripted results and embedded copies, which the caller adds again. Keeping
    /// them would grow the lookup on every edit and let outdated scopes win over new ones.
    let private withEmbeddedDefinitions (current: Effect list) (embedded: DocEffect list) =
        let embeddedNames = HashSet<StringToken>(embedded |> Seq.map _.Name.normal)

        let retained =
            current
            |> List.filter (function
                | :? ScriptedEffect -> false
                | :? ScopedEffect -> true
                | effect -> not (embeddedNames.Contains effect.Name.normal))

        retained @ (embedded |> List.map (fun e -> e :> Effect))

    let updateScriptedTriggers (game: GameObject) =
        let vanillaTriggers =
            withEmbeddedDefinitions game.Lookup.triggers game.Settings.embedded.triggers

        let sts, ts = STLLookup.updateScriptedTriggers game.Resources vanillaTriggers
        game.Lookup.onlyScriptedTriggers <- sts
        sts @ ts

    let updateScriptedEffects (game: GameObject) =
        let vanillaEffects =
            withEmbeddedDefinitions game.Lookup.effects game.Settings.embedded.effects

        let ses, es =
            STLLookup.updateScriptedEffects game.Resources vanillaEffects game.Lookup.triggers

        game.Lookup.onlyScriptedEffects <- ses
        ses @ es

    let updateStaticodifiers (game: GameObject) =
        let rawModifiers =
            game.Resources.AllEntities()
            |> Seq.choose (function
                | struct (f, _) when f.filepath.Contains("static_modifiers") -> Some f.entity
                | _ -> None)
            |> Seq.collect _.Nodes
            |> Seq.toArray

        let modifiers2 =
            Enumerable.ToLookup(game.Settings.embedded.modifiers, (fun x -> x.tag), (fun x -> x.category))

        let newModifiers =
            rawModifiers |> Array.map (STLProcess.getStaticModifierCategory modifiers2)

        game.Lookup.staticModifiers <- newModifiers

    let updateScriptedLoc (game: GameObject) =
        let rawLocs =
            game.Resources.AllEntities()
            |> Seq.choose (function
                | struct (f, _) when f.filepath.Contains("scripted_loc") -> Some f.entity
                | _ -> None)
            |> Seq.collect (fun n -> n.Nodes)
            |> Seq.map (fun l -> l.TagText "name")
            |> Array.ofSeq

        game.Lookup.embeddedScriptedLoc <-
            game.Settings.embedded.cachedRuleMetadata
            |> Option.map _.scriptedLoc
            |> Option.defaultValue [||]

        game.Lookup.scriptedLoc <- rawLocs

    let scriptedTypeKeyForPath (filepath: string) =
        let path = filepath.Replace('\\', '/').ToLowerInvariant()
        if path.Contains("common/scripted_triggers/") then Some "scripted_trigger"
        elif path.Contains("common/scripted_effects/") then Some "scripted_effect"
        elif path.Contains("common/script_values/") then Some "script_value"
        else None

    let normaliseRefreshPath (filepath: string) =
        filepath.Replace('\\', '/').ToLowerInvariant()

    let private effectSemanticSignature prefix (effect: Effect) =
        let scopes =
            effect.Scopes
            |> List.map (fun scope -> string scope.Tag)
            |> String.concat ","

        let details =
            match effect with
            | :? ScriptedEffect as scripted ->
                let targets =
                    [ scripted.GlobalEventTargets
                      scripted.SavedEventTargets
                      scripted.UsedEventTargets
                      scripted.FiredOnActions ]
                    |> List.map (List.sort >> String.concat ",")
                    |> String.concat "|"
                scripted.Comments + "|" + targets
            | :? DocEffect as doc ->
                let target =
                    doc.Target
                    |> Option.map (fun value -> string value.Tag)
                    |> Option.defaultValue ""
                String.concat "|" [ doc.Desc; doc.Usage; target ]
            | _ -> ""

        $"{prefix}|{effect.Name.GetString()}|{int effect.Type}|{scopes}|{details}"

    /// File contribution used by the LSP to decide whether a scripted edit can
    /// take the range-only type-index path. It deliberately includes inferred
    /// scopes/targets and per-file dynamic parameters, but excludes source ranges.
    let semanticSignatureForFile (game: GameObject) filepath =
        match game.Resources.GetEntityByFilePath filepath, game.InfoService with
        | Some struct (entity, computed), Some infoService ->
            let path = normaliseRefreshPath filepath
            let localSignature = infoService.GetSemanticSignature entity

            let parameterSignature =
                if path.Contains("/common/scripted_effects/")
                   || path.Contains("/common/scripted_triggers/") then
                    computed.Force().ScriptedEffectParams
                    |> Option.defaultWith (fun () -> Compute.EU4.getScriptedEffectParamsEntity entity)
                    |> List.distinct
                    |> List.sort
                    |> List.map (fun parameter -> "parameter|effect|" + parameter)
                    |> List.toArray
                elif path.Contains("/common/script_values/") then
                    computed.Force().ScriptValueParams
                    |> Option.defaultWith (fun () -> Compute.Jomini.getScriptValueParamsEntity entity)
                    |> List.distinct
                    |> List.sort
                    |> List.map (fun parameter -> "parameter|value|" + parameter)
                    |> List.toArray
                else
                    [||]

            let definitionSignature =
                if path.Contains("/common/scripted_effects/") then
                    game.Lookup.onlyScriptedEffects
                    |> List.map (effectSemanticSignature "effect")
                    |> List.sort
                    |> List.toArray
                elif path.Contains("/common/scripted_triggers/") then
                    game.Lookup.onlyScriptedTriggers
                    |> List.map (effectSemanticSignature "trigger")
                    |> List.sort
                    |> List.toArray
                else
                    [||]

            let scriptedVariableSignature =
                ScriptedVariableContribution.signatureForEntity entity

            Array.concat [ localSignature; parameterSignature; definitionSignature; scriptedVariableSignature ]
            |> Array.sort
            |> Some
        | _ -> None

    let isInlineScriptRefreshPath (filepath: string) =
        normaliseRefreshPath filepath
        |> fun path -> path.Contains("/common/inline_scripts/")

    let incrementalTypeKeysForFiles (game: GameObject<STLComputedData, STLLookup>) files =
        let files = files |> List.filter (isInlineScriptRefreshPath >> not)
        let fileSet = files |> List.map normaliseRefreshPath |> Set.ofList
        let indexedTypeKeys =
            game.Lookup.typeDefInfo
            |> Map.toSeq
            |> Seq.choose (fun (typeKey, infos) ->
                if infos |> Array.exists (TypeDefinitionSource.isInFiles normaliseRefreshPath fileSet) then
                    Some typeKey
                else
                    None)
            |> Seq.toList

        let currentTypeKeys =
            files
            |> Seq.choose (fun filepath -> game.Resources.GetEntityByFilePath filepath)
            |> Seq.collect (fun struct (entity, _) ->
                game.Lookup.typeDefs
                |> Seq.choose (fun definition ->
                    if CSharpHelpers.FieldValidatorsHelper.CheckPathDir(definition.pathOptions, entity.logicalpath) then
                        Some definition.name
                    else
                        None))
            |> Seq.toList

        (indexedTypeKeys @ currentTypeKeys @ (files |> List.choose scriptedTypeKeyForPath))
        |> List.distinct

    let globalLocalisation (game: GameObject) =
        let locfiles =
            game.Resources.GetResources()
            |> List.choose (function
                | FileWithContentResource(_, e) -> Some e
                | _ -> None)
            |> List.filter (fun f ->
                f.overwrite <> Overwrite.Overwritten
                && Path.GetExtension(f.filepath.AsSpan()).Equals(".yml", StringComparison.OrdinalIgnoreCase)
                && f.validate)
            |> List.map _.filepath

        let locFileValidation = validateLocalisationFiles locfiles

        let locParseErrors =
            game.LocalisationManager.GetLocalisationAPIs()
            <&!&> (fun struct (b, api) -> if b then validateLocalisationSyntax api.Results else OK)

        let globalTypeLoc = game.ValidationManager.ValidateGlobalLocalisation()

        game.Lookup.proccessedLoc
        |> validateProcessedLocalisation
            (game.Lookup.scriptedVariables |> List.map fst |> Set.ofList)
            game.LocalisationManager.taggedLocalisationKeys
        <&&> locFileValidation
        <&&> globalTypeLoc
        <&&> locParseErrors
        |> (function
        | Invalid(_, es) -> es
        | _ -> [])

    let validateIncrementalLocalisationFiles
        (game: GameObject)
        (changedKeys: string array)
        (initialFiles: seq<string>)
        =
        let pathComparer = if OperatingSystem.IsWindows() then StringComparer.OrdinalIgnoreCase else StringComparer.Ordinal
        let affectedFiles = HashSet<string>(pathComparer)
        affectedFiles.UnionWith initialFiles
        if changedKeys.Length > 0 then
            affectedFiles.UnionWith(game.ValidationManager.LocalisationFilesForKeys changedKeys)
            affectedFiles.UnionWith(game.ValidationManager.GlobalLocalisationFilesForKeys changedKeys)
        let affectedFileSet = affectedFiles |> Set.ofSeq

        let localisationFiles =
            affectedFiles
            |> Seq.filter (fun filepath ->
                Path.GetExtension(filepath.AsSpan()).Equals(".yml", StringComparison.OrdinalIgnoreCase))
            |> Seq.toList

        let locFileValidation = validateLocalisationFiles localisationFiles
        let locParseErrors =
            game.LocalisationManager.GetLocalisationAPIsForFiles affectedFileSet
            <&!&> (fun struct (validate, api) -> if validate then validateLocalisationSyntax api.Results else OK)

        let processedErrors =
            game.LocalisationManager.ProcessedLocalisationForFiles affectedFileSet
            |> validateProcessedLocalisation
                (game.Lookup.scriptedVariables |> List.map fst |> Set.ofList)
                game.LocalisationManager.taggedLocalisationKeys

        let globalTypeErrors =
            game.ValidationManager.ValidateGlobalLocalisationForFiles affectedFileSet

        let onlyAffected errors = errors |> List.filter (fun error -> affectedFileSet.Contains error.range.FileName)
        let localErrors = game.ValidationManager.ValidateLocalisationFiles affectedFileSet |> onlyAffected
        let cachedRuleErrors =
            game.ValidationManager.CachedRuleLocalisationErrorsForFiles affectedFileSet
            |> onlyAffected
        let globalErrors =
            processedErrors
            <&&> locFileValidation
            <&&> locParseErrors
            <&&> globalTypeErrors
            |> function
                | Invalid(_, errors) -> errors |> onlyAffected
                | _ -> []

        { affectedFiles = affectedFiles |> Seq.sortWith (fun left right -> pathComparer.Compare(left, right)) |> Seq.toArray
          errors = cachedRuleErrors @ localErrors @ globalErrors
          localisationErrorReplacements = localErrors |> List.toArray
          globalLocalisationErrorReplacements = globalErrors |> List.toArray }

    let validateIncrementalLocalisation (game: GameObject) (delta: LocalisationDelta) =
        validateIncrementalLocalisationFiles game delta.changedKeys delta.affectedLocalisationFiles

    let addModifiersFromCoreAndTypes
        (lookup: Lookup)
        (embeddedSettings: EmbeddedSettings)
        (resources: IResourceAPI<_>)
        =
        let typeGeneratedModifiers =
            RulesHelpers.generateModifiersFromTypes lookup.typeDefs lookup.typeDefInfo

        // When everything is changed to arrays later, this code needs to be updated accordingly.
        Debug.Assert(lookup.typeDefs.GetType() = typeof<list<TypeDefinition>>)
        let current = (embeddedSettings.modifiers |> List.ofArray) @ typeGeneratedModifiers

        lookup.coreModifiers <-
            addGeneratedModifiers current (EntitySet(resources.AllEntities()))
            |> List.toArray

    let updateTechnologies (game: GameObject) =
        game.Lookup.technologies <- getTechnologies (EntitySet(game.Resources.AllEntities()))

    let internal computeEventFromChain
        (resolveExpression: ScopeContext -> string -> Scope)
        (context: ScopeContext)
        (eventCall: Node)
        : Scope list =
        // Without an explicit scopes.from override, fired events inherit the
        // firing event's ROOT as FROM, even when the call is inside an iterator.
        let defaultChain = context.Root :: context.From
        let setItem index value (chain: Scope list) =
            let missing = index + 1 - chain.Length
            let padded = if missing > 0 then chain @ List.replicate missing scopeManager.AnyScope else chain
            padded |> List.mapi (fun itemIndex existing -> if itemIndex = index then value else existing)

        eventCall.Nodes
        |> Seq.tryFind (fun child ->
            let k = child.Key.Trim().Trim('"')
            let k = if k.StartsWith("hidden:", StringComparison.OrdinalIgnoreCase) then k.Substring(7) else k
            String.Equals(k, "scopes", StringComparison.OrdinalIgnoreCase))
        |> Option.map (fun scopes ->
            [ 0, "from"; 1, "fromfrom"; 2, "fromfromfrom"; 3, "fromfromfromfrom" ]
            |> List.fold (fun chain (index, key) ->
                let raw = scopes.TagText key
                let expression = if isNull raw then "" else raw.Trim().Trim('"')
                if String.IsNullOrWhiteSpace expression then chain
                else setItem index (resolveExpression context expression) chain) defaultChain
            |> Seq.truncate 4
            |> Seq.toList)
        |> Option.defaultValue defaultChain

    /// Carrier is a planet-or-ship union. A contract supported by either
    /// possible host is valid for the synthetic Carrier scope.
    let mutable private cachedCarrierScopeCount = -1
    let mutable private cachedCarrierTriple : (Scope * Scope * Scope) option = None

    let private getCarrierTriple () =
        match cachedCarrierTriple with
        | Some(p, s, c) as hit
            when cachedCarrierScopeCount > 0
                 && String.Equals(scopeManager.GetName p, "Planet", StringComparison.OrdinalIgnoreCase)
                 && String.Equals(scopeManager.GetName s, "Ship", StringComparison.OrdinalIgnoreCase)
                 && String.Equals(scopeManager.GetName c, "Carrier", StringComparison.OrdinalIgnoreCase) ->
            hit
        | _ ->
            let current = scopeManager.AllScopes
            let count = current.Length
            if count = cachedCarrierScopeCount && cachedCarrierTriple.IsNone then
                None
            else
                let tryScopeByName name =
                    current
                    |> List.tryFind (fun scope ->
                        String.Equals(scopeManager.GetName scope, name, StringComparison.OrdinalIgnoreCase))

                let res =
                    match tryScopeByName "Planet", tryScopeByName "Ship", tryScopeByName "Carrier" with
                    | Some p, Some s, Some c -> Some(p, s, c)
                    | _ -> None
                cachedCarrierTriple <- res
                cachedCarrierScopeCount <- count
                res

    let internal normalizeCarrierScopeSet planetScope shipScope carrierScope (scopes: Scope list) =
        let mutable carrierCount = 0
        let mutable hasHost = false
        let mutable lastIsCarrier = false
        for s in scopes do
            if s.Equals carrierScope then
                carrierCount <- carrierCount + 1
                lastIsCarrier <- true
            else
                lastIsCarrier <- false
                if s.Equals planetScope || s.Equals shipScope then
                    hasHost <- true

        if (not hasHost && carrierCount = 0) || (hasHost && carrierCount = 1 && lastIsCarrier) then
            scopes
        else
            let withoutCarrier =
                if carrierCount > 0 then scopes |> List.filter (fun scope -> not (scope.Equals carrierScope))
                else scopes
            if hasHost then
                withoutCarrier @ [ carrierScope ]
            else
                withoutCarrier

    let private normalizeCarrierEffectWith (normalizeScopes: Scope list -> Scope list) (effect: Effect) =
        let scopes = normalizeScopes effect.Scopes
        if obj.ReferenceEquals(scopes, effect.Scopes) then
            effect
        else
            match effect with
            | :? ScopedEffect as scoped ->
                ScopedEffect(
                    scoped.Name,
                    scopes,
                    scoped.Target,
                    scoped.Type,
                    scoped.Desc,
                    scoped.Usage,
                    scoped.IsScopeChange,
                    scoped.IgnoreChildren,
                    scoped.ScopeOnlyNotEffect,
                    scoped.IsValueScope,
                    scoped.IsWildCard,
                    scoped.RefHint
                )
                :> Effect
            | :? DocEffect as documented ->
                DocEffect(
                    documented.Name,
                    scopes,
                    documented.Target,
                    documented.Type,
                    documented.Desc,
                    documented.Usage,
                    documented.RefHint
                )
                :> Effect
            | :? ScriptedEffect as scripted ->
                ScriptedEffect(
                    scripted.Name,
                    scopes,
                    scripted.Type,
                    scripted.Comments,
                    scripted.GlobalEventTargets,
                    scripted.SavedEventTargets,
                    scripted.UsedEventTargets,
                    scripted.FiredOnActions
                )
                :> Effect
            | basic -> Effect(basic.Name, scopes, basic.Type, basic.RefHint)

    let private normalizeCarrierScopes (scopes: Scope list) =
        match getCarrierTriple () with
        | Some(planetScope, shipScope, carrierScope) ->
            normalizeCarrierScopeSet planetScope shipScope carrierScope scopes
        | None -> scopes

    let private setCarrierAwareCoreLinks (lookup: Lookup) links =
        let triple = getCarrierTriple ()
        lookup.allCoreLinks <-
            match triple with
            | None -> links
            | Some(planetScope, shipScope, carrierScope) ->
                // Links generated from one data source share their scope list. Normalize each
                // list once so the results stay shared instead of being copied per link.
                let normalized = Dictionary<Scope list, Scope list>(HashIdentity.Reference)

                let normalizeScopes scopes =
                    match normalized.TryGetValue scopes with
                    | true, known -> known
                    | false, _ ->
                        let result = normalizeCarrierScopeSet planetScope shipScope carrierScope scopes
                        normalized.[scopes] <- result
                        result

                links |> List.map (normalizeCarrierEffectWith normalizeScopes)

    let addTriggerDocsScopes (lookup: Lookup) (rules: RootRule array) =
        let scriptedOptions (scripted: string) (effect: ScriptedEffect) =
            { Options.DefaultOptions with
                description = Some effect.Comments
                requiredScopes = normalizeCarrierScopes effect.Scopes
                typeHint = Some(scripted, true) }

        let scriptedValueTriggerOptions (scripted: string) (effect: ScriptedEffect) =
            { scriptedOptions scripted effect with
                comparison = true }

        let intValueField =
            ValueScopeField(
                true,
                (decimal RulesParserConstants.IntFieldDefaultMinimum,
                 decimal RulesParserConstants.IntFieldDefaultMaximum)
            )

        let getAllScriptedEffects =
            lookup.onlyScriptedEffects
            |> Seq.choose (function
                | :? ScriptedEffect as se -> Some se
                | _ -> None)
            |> Seq.map (fun se ->
                AliasRule(
                    "effect",
                    NewRule(
                        LeafRule(CWTools.Rules.RulesParser.specificFieldFromId se.Name, ValueField(ValueType.Bool)),
                        scriptedOptions "scripted_effect" se
                    )
                ))
            |> Seq.toArray

        let getAllScriptedTriggers =
            lookup.onlyScriptedTriggers
            |> Seq.choose (function
                | :? ScriptedEffect as se -> Some se
                | _ -> None)
            |> Seq.collect (fun se ->
                let field = RulesParser.specificFieldFromId se.Name

                if se.Type = EffectType.ValueTrigger then
                    let options = scriptedValueTriggerOptions "scripted_trigger" se

                    [| AliasRule("trigger", NewRule(LeafRule(field, intValueField), options))
                       AliasRule("trigger", NewRule(LeafRule(field, ScopeField options.requiredScopes), options)) |]
                else
                    [| AliasRule(
                           "trigger",
                           NewRule(
                               LeafRule(field, ValueField(ValueType.Bool)),
                               scriptedOptions "scripted_trigger" se
                           )
                       ) |])
            |> Seq.toArray

        let addRequiredScopesE (s: StringTokens) (o: Options) =
            let newScopes =
                match o.requiredScopes with
                | [] ->
                    lookup.effectsMap.TryFind s
                    |> Option.map (fun se -> se.Scopes)
                    |> Option.defaultValue []
                | x -> x

            { o with requiredScopes = normalizeCarrierScopes newScopes }

        let addRequiredScopesT (s: StringTokens) (o: Options) =
            let newScopes =
                match o.requiredScopes with
                | [] ->
                    lookup.triggersMap.TryFind s
                    |> Option.map (fun se -> se.Scopes)
                    |> Option.defaultValue []
                | x -> x

            { o with requiredScopes = normalizeCarrierScopes newScopes }

        rules
        |> Array.collect (function
            | AliasRule("effect", (LeafRule(SpecificField(SpecificValue s), r), o)) ->
                [| AliasRule("effect", (LeafRule(SpecificField(SpecificValue s), r), addRequiredScopesE s o)) |]
            | AliasRule("trigger", (LeafRule(SpecificField(SpecificValue s), r), o)) ->
                [| AliasRule("trigger", (LeafRule(SpecificField(SpecificValue s), r), addRequiredScopesT s o)) |]
            | AliasRule("effect", (NodeRule(SpecificField(SpecificValue s), r), o)) ->
                [| AliasRule("effect", (NodeRule(SpecificField(SpecificValue s), r), addRequiredScopesE s o)) |]
            | AliasRule("trigger", (NodeRule(SpecificField(SpecificValue s), r), o)) ->
                [| AliasRule("trigger", (NodeRule(SpecificField(SpecificValue s), r), addRequiredScopesT s o)) |]
            | AliasRule("effect", (LeafValueRule(SpecificField(SpecificValue s)), o)) ->
                [| AliasRule("effect", (LeafValueRule(SpecificField(SpecificValue s)), addRequiredScopesE s o)) |]
            | AliasRule("trigger", (LeafValueRule(SpecificField(SpecificValue s)), o)) ->
                [| AliasRule("trigger", (LeafValueRule(SpecificField(SpecificValue s)), addRequiredScopesT s o)) |]
            | AliasRule("effect", (LeafRule(TypeField(TypeType.Simple "scripted_effect"), o), _)) ->
                getAllScriptedEffects
            | AliasRule("trigger", (LeafRule(TypeField(TypeType.Simple "scripted_trigger"), o), _)) ->
                getAllScriptedTriggers
            | x -> [| x |])

    let addValueTriggersToTriggers rules (lookup: Lookup) =
        let triggers =
            rules
            |> Seq.choose (function
                | AliasRule("trigger", (LeafRule(SpecificField(SpecificValue n), _), o)) ->
                    Some(StringResource.stringManager.GetStringForID n.normal, o)
                | _ -> None)
            |> Map.ofSeq

        let inline triggerAugment (trigger: Effect) =
            match trigger, triggers |> Map.tryFind (trigger.Name.GetString()) with
            | :? DocEffect as doc, Some options when options.comparison ->
                [ DocEffect(
                      "trigger:" + doc.Name.GetString(),
                      doc.Scopes,
                      doc.Target,
                      EffectType.ValueTrigger,
                      doc.Desc,
                      doc.Usage,
                      doc.RefHint
                  )
                  :> Effect
                  doc :> Effect ]
            | trigger, _ -> [ trigger ]

        // Drop the `trigger:` entries generated by an earlier call; they are added again below.
        let generatedNames =
            lookup.triggers
            |> Seq.choose (fun trigger ->
                match trigger, triggers |> Map.tryFind (trigger.Name.GetString()) with
                | :? DocEffect, Some options when options.comparison -> Some("trigger:" + trigger.Name.GetString())
                | _ -> None)
            |> HashSet

        lookup.triggers
        |> List.filter (fun trigger -> not (generatedNames.Contains(trigger.Name.GetString())))
        |> List.collect triggerAugment
    //        lookup.triggers |> List.

    let loadConfigRulesHook (rules: RootRule array) (lookup: Lookup) embedded =
        let eventTargetLinks = updateEventTargetLinks embedded
        let eventTargetLinkNames = HashSet<StringToken>(eventTargetLinks |> Seq.map _.Name.normal)

        // Value links indexed from data stay, because not every caller generates them again.
        let triggersWithValueTriggers =
            addValueTriggersToTriggers rules lookup
            |> List.filter (fun trigger ->
                not (trigger :? ScopedEffect && eventTargetLinkNames.Contains trigger.Name.normal))

        setCarrierAwareCoreLinks
            lookup
            (triggersWithValueTriggers @ lookup.effects @ eventTargetLinks) //@ addDataEventTargetLinks lookup embedded
        lookup.coreModifiers <- embedded.modifiers
        let rulesWithMod = rules.Concat(Hooks.addModifiersWithScopes lookup).ToArray()
        let rulesWithEmbeddedScopes = addTriggerDocsScopes lookup rulesWithMod

        for diagnostic in PdxShaderSemantics.configureFromRules rulesWithEmbeddedScopes lookup.enumDefs do
            CWTools.Utilities.Utils.logWarning (sprintf "PdxShaderSemantics: %s" diagnostic)

        rulesWithEmbeddedScopes



    let addModifiersAsTypes (lookup: Lookup) (typesMap: Map<string, TypeDefInfo array>) =
        typesMap.Add(
            "modifier",
            lookup.coreModifiers
            |> Array.map (fun m -> createTypeDefInfo false m.tag range.Zero [] [])
        )

    let private planetKillerOnActionNames (resources: IResourceAPI<_>) =
        let seen = System.Collections.Generic.HashSet<string>(StringComparer.OrdinalIgnoreCase)

        let addIfNew name pos =
            if seen.Add name then Some(name, pos) else None

        EntitySet(resources.AllEntities()).AllOfTypeChildren EntityType.ComponentTemplates
        |> Seq.filter (fun ct -> String.Equals(ct.TagText "type", "planet_killer", StringComparison.OrdinalIgnoreCase))
        |> Seq.collect (fun ct ->
            let key = ct.TagText "key"

            if String.IsNullOrWhiteSpace key then
                Seq.empty
            else
                let baseName = "on_destroy_planet_with_" + key

                seq {
                    yield baseName, ct.Position
                    yield baseName + "_queued", ct.Position
                    yield baseName + "_unqueued", ct.Position
                })
        |> Seq.choose (fun (name, pos) -> addIfNew name pos)
        |> Array.ofSeq

    let private addDynamicPlanetKillerOnActions (lookup: Lookup) (resources: IResourceAPI<_>) =
        if lookup.typeDefs |> List.exists (fun td -> String.Equals(td.name, "on_action", StringComparison.OrdinalIgnoreCase)) then
            let generated = planetKillerOnActionNames resources
            let generatedIds = generated |> Array.map fst

            let isGeneratedPlanetKillerTypeDef (tdi: TypeDefInfo) =
                not tdi.validate
                && tdi.subtypes = [ "dynamic_planet_killer" ]
                && tdi.id.StartsWith("on_destroy_planet_with_", StringComparison.OrdinalIgnoreCase)

            let existingOnActions =
                lookup.typeDefInfo
                |> Map.tryFind "on_action"
                |> Option.defaultValue [||]
                |> Array.filter (isGeneratedPlanetKillerTypeDef >> not)

            let existingIds =
                System.Collections.Generic.HashSet<string>(
                    existingOnActions |> Seq.map (fun tdi -> tdi.id),
                    StringComparer.OrdinalIgnoreCase
                )

            let generatedTypeDefs =
                generated
                |> Array.choose (fun (id, pos) ->
                    if existingIds.Add id then
                        Some(createTypeDefInfo false id pos [] [ "dynamic_planet_killer" ])
                    else
                        None)

            lookup.typeDefInfo <-
                lookup.typeDefInfo
                |> Map.add "on_action" (Array.append existingOnActions generatedTypeDefs)

            lookup.typeDefs <-
                lookup.typeDefs
                |> List.map (fun td ->
                    if String.Equals(td.name, "on_action", StringComparison.OrdinalIgnoreCase) then
                        let preservedSubtypes =
                            td.subtypes
                            |> List.filter (fun st ->
                                not (
                                    String.Equals(st.name, "dynamic_planet_killer", StringComparison.OrdinalIgnoreCase)
                                    && st.typeKeyField.IsSome
                                ))

                        let template =
                            td.subtypes
                            |> List.tryFind (fun st ->
                                String.Equals(st.name, "dynamic_planet_killer", StringComparison.OrdinalIgnoreCase)
                                && st.startsWith.IsSome)

                        match template with
                        | Some template ->
                            let existingSubtypeKeys =
                                System.Collections.Generic.HashSet<string>(
                                    preservedSubtypes |> Seq.choose (fun st -> st.typeKeyField),
                                    StringComparer.OrdinalIgnoreCase
                                )

                            let generatedSubtypes =
                                generatedIds
                                |> Array.choose (fun id ->
                                    if existingSubtypeKeys.Add id then
                                        Some(
                                            { template with
                                                typeKeyField = Some id
                                                startsWith = None }
                                        )
                                    else
                                        None)
                                |> Array.toList

                            { td with subtypes = preservedSubtypes @ generatedSubtypes }
                        | None -> td
                    else
                        td)

    let refreshConfigAfterFirstTypesHook
        (lookup: Lookup)
        (resources: IResourceAPI<_>)
        (embeddedSettings: EmbeddedSettings)
        =
        addModifiersFromCoreAndTypes lookup embeddedSettings resources
        lookup.typeDefInfo <- lookup.typeDefInfo |> addModifiersAsTypes lookup
        addDynamicPlanetKillerOnActions lookup resources

        setCarrierAwareCoreLinks
            lookup
            (triggersWithoutGeneratedLinks lookup
             @ lookup.effects
             @ (updateEventTargetLinks embeddedSettings
                @ addDataEventTargetLinks lookup embeddedSettings false))

    let refreshConfigAfterVarDefHook
        (lookup: Lookup)
        (resources: IResourceAPI<_>)
        (embeddedSettings: EmbeddedSettings)
        =
        setCarrierAwareCoreLinks
            lookup
            (triggersWithoutGeneratedLinks lookup
             @ lookup.effects
             @ (updateEventTargetLinks embeddedSettings
                @ addDataEventTargetLinks lookup embeddedSettings false
                @ savedEventTargetLinks lookup))

    let afterInit (game: GameObject) =
        let ts = updateScriptedTriggers (game)
        setCarrierAwareCoreLinks game.Lookup (ts @ game.Lookup.effects @ game.Lookup.eventTargetLinks)
        let es = updateScriptedEffects (game)
        setCarrierAwareCoreLinks game.Lookup (game.Lookup.triggers @ es @ game.Lookup.eventTargetLinks)
        updateStaticodifiers (game)
        updateScriptedLoc (game)
        // updateModifiers(game)
        updateTechnologies (game)

    let afterUpdateFile (game: GameObject<STLComputedData, STLLookup>) (filepath: string) =
        match filepath with
        | x when x.Contains("scripted_triggers") ->
            let previousTriggerSignature =
                game.Lookup.onlyScriptedTriggers
                |> List.map (effectSemanticSignature "trigger")
                |> List.sort
            let triggers = updateScriptedTriggers game
            let currentTriggerSignature =
                game.Lookup.onlyScriptedTriggers
                |> List.map (effectSemanticSignature "trigger")
                |> List.sort
            if previousTriggerSignature <> currentTriggerSignature then
                setCarrierAwareCoreLinks
                    game.Lookup
                    (triggers @ game.Lookup.effects @ game.Lookup.eventTargetLinks)
                // Scripted effects may call the changed trigger, so refresh their
                // inferred scopes before exposing the new global link map.
                let effects = updateScriptedEffects game
                setCarrierAwareCoreLinks
                    game.Lookup
                    (game.Lookup.triggers @ effects @ game.Lookup.eventTargetLinks)
        | x when x.Contains("scripted_effects") ->
            let previousEffectSignature =
                game.Lookup.onlyScriptedEffects
                |> List.map (effectSemanticSignature "effect")
                |> List.sort
            let effects = updateScriptedEffects game
            let currentEffectSignature =
                game.Lookup.onlyScriptedEffects
                |> List.map (effectSemanticSignature "effect")
                |> List.sort
            if previousEffectSignature <> currentEffectSignature then
                setCarrierAwareCoreLinks
                    game.Lookup
                    (game.Lookup.triggers @ effects @ game.Lookup.eventTargetLinks)
        | x when x.Contains("scripted_loc") -> updateScriptedLoc game
        | x when x.Contains("static_modifiers") -> updateStaticodifiers game
        | _ -> ()

    [<Literal>]
    let private PlanetHost = 1

    [<Literal>]
    let private ShipHost = 2

    [<Literal>]
    let private AnyCarrierHost = 3

    type private CarrierInferenceSnapshot =
        { resourceEpoch: int
          carrierEpoch: int
          generation: int
          eventHosts: Map<string, int>
          eventEvidence: Map<string, string list>
          eventFromChains: Map<string, Set<Scope list>>
          eventSavedTargetScopes: Map<string, Map<string, Set<Scope>>>
          globalSavedTargetScopes: Map<string, Set<Scope>>
          projectCreationScopes: Map<string, Set<Scope>>
          projectLocationScopes: Map<string, Set<Scope>>
          situationTargetScopes: Map<string, Set<Scope>>
          situationEventTargetScopes: Map<string, Set<Scope>>
          expandedNodeOwners: Dictionary<Node, struct (Entity * Node)>
          expandedFileIndexes: HashSet<int> }

    type private CarrierSnapshotResult =
        { snapshot: CarrierInferenceSnapshot
          isComplete: bool
          resourceEpoch: int
          carrierEpoch: int }

    type internal CarrierSnapshotBuildAccess<'Key, 'Result> =
        { key: struct ('Key * int)
          exact: 'Result option
          fallback: 'Result option
          task: Task<'Result> option
          retry: Task option }

    type private CarrierSnapshotActiveBuild<'Key, 'Entity, 'Result> =
        { key: struct ('Key * int)
          resourceEpoch: int
          entities: 'Entity array
          cancellation: CancellationTokenSource
          completion: TaskCompletionSource<'Result>
          owner: int64 }

    type private CarrierSnapshotPendingBuild<'Key> =
        { key: struct ('Key * int)
          signal: TaskCompletionSource<unit> }

    /// Owns the complete Carrier snapshot lifecycle. Pending work deliberately
    /// stores no entity view: only a caller can retry and capture resources while
    /// it still owns the game-state read lock.
    type internal CarrierSnapshotBuildGate<'Key, 'Entity, 'Result when 'Key: equality>
        (
            capture: unit -> struct (int * 'Entity array),
            build: int -> 'Key -> int -> 'Entity array -> CancellationToken -> 'Result,
            ?schedule: (unit -> unit) -> unit
        ) =

        let gate = obj ()
        let schedule = defaultArg schedule (fun work -> Task.Run(Action work) |> ignore)
        let buildingOwner = new ThreadLocal<int64 option>(fun () -> None)
        let mutable activeBuild: CarrierSnapshotActiveBuild<'Key, 'Entity, 'Result> option = None
        let mutable pending: CarrierSnapshotPendingBuild<'Key> option = None
        let mutable lastCompleted: (struct ('Key * int) * 'Result) option = None
        let mutable target: struct ('Key * int) option = None
        let mutable generation = 0
        let mutable nextOwner = 0L
        let mutable shutdownTask: Task option = None
        let mutable isShutdown = false

        let newSignal () =
            TaskCompletionSource<unit>(TaskCreationOptions.RunContinuationsAsynchronously)

        let signal (pendingBuild: CarrierSnapshotPendingBuild<'Key>) =
            pendingBuild.signal.TrySetResult(()) |> ignore

        let cancel (active: CarrierSnapshotActiveBuild<'Key, 'Entity, 'Result>) =
            try
                active.cancellation.Cancel()
            with :? ObjectDisposedException ->
                // finish may win after the owner check but before cancellation
                // runs outside the gate. Completion already makes cancellation moot.
                ()

        let finish
            (active: CarrierSnapshotActiveBuild<'Key, 'Entity, 'Result>)
            (outcome: Choice<'Result, OperationCanceledException, exn>)
            =
            let pendingToSignal =
                lock gate (fun () ->
                    match activeBuild with
                    | Some current when current.owner = active.owner ->
                        match outcome with
                        | Choice1Of3 result
                            when not active.cancellation.IsCancellationRequested
                                 && not isShutdown
                                 && target = Some active.key
                                 && pending.IsNone ->
                            // This is the sole publication point. The owner check
                            // prevents a late worker from overwriting newer state.
                            lastCompleted <- Some(active.key, result)
                        | _ -> ()

                        activeBuild <- None
                        pending
                    | _ -> None)

            active.cancellation.Dispose()

            match outcome with
            | Choice1Of3 result -> active.completion.TrySetResult(result) |> ignore
            | Choice2Of3 _ -> active.completion.TrySetCanceled() |> ignore
            | Choice3Of3 error -> active.completion.TrySetException(error) |> ignore

            pendingToSignal |> Option.iter signal

        let run (active: CarrierSnapshotActiveBuild<'Key, 'Entity, 'Result>) =
            let previousOwner = buildingOwner.Value
            buildingOwner.Value <- Some active.owner

            let outcome =
                try
                    let struct (baseKey, buildGeneration) = active.key
                    active.cancellation.Token.ThrowIfCancellationRequested()
                    let result =
                        build active.resourceEpoch baseKey buildGeneration active.entities active.cancellation.Token
                    active.cancellation.Token.ThrowIfCancellationRequested()
                    Choice1Of3 result
                with
                | :? OperationCanceledException as cancelled -> Choice2Of3 cancelled
                | error -> Choice3Of3 error

            // Completion is observable as the worker lifecycle barrier, so restore
            // re-entrancy state before completing waiters or shutdown.
            let completedOutcome =
                try
                    buildingOwner.Value <- previousOwner
                    outcome
                with error ->
                    Choice3Of3 error

            finish active completedOutcome

        let observeShutdown (active: CarrierSnapshotActiveBuild<'Key, 'Entity, 'Result> option) =
            match active with
            | None ->
                buildingOwner.Dispose()
                Task.CompletedTask
            | Some active ->
                active.completion.Task.ContinueWith(
                    (fun (completed: Task<'Result>) ->
                        try
                            if completed.IsFaulted then
                                let error =
                                    if completed.Exception.InnerExceptions.Count = 1 then
                                        completed.Exception.InnerExceptions[0]
                                    else
                                        completed.Exception
                                raise error
                            // Cancellation is expected and observed during shutdown.
                            ()
                        finally
                            buildingOwner.Dispose()),
                    CancellationToken.None,
                    TaskContinuationOptions.ExecuteSynchronously,
                    TaskScheduler.Default
                )

        member _.IsBuildingOnCurrentThread = buildingOwner.Value.IsSome

        member _.TryGetExactFast(baseKey: 'Key) =
            if Volatile.Read(&isShutdown) then
                raise (ObjectDisposedException(nameof CarrierSnapshotBuildGate))

            let currentGen = Volatile.Read(&generation)

            match Volatile.Read(&lastCompleted) with
            | Some(completedKey, result) when completedKey = struct (baseKey, currentGen) ->
                if Volatile.Read(&generation) = currentGen && not (Volatile.Read(&isShutdown)) then
                    Some result
                else
                    None
            | _ -> None

        member _.TryGetFast(baseKey: 'Key) : struct ('Result * bool) voption =
            if Volatile.Read(&isShutdown) then
                raise (ObjectDisposedException(nameof CarrierSnapshotBuildGate))

            let currentGen = Volatile.Read(&generation)
            let key = struct (baseKey, currentGen)

            match Volatile.Read(&lastCompleted) with
            | Some(completedKey, result) when completedKey = key ->
                if Volatile.Read(&generation) = currentGen && not (Volatile.Read(&isShutdown)) then
                    ValueSome(struct (result, true))
                else
                    ValueNone
            | Some(_, fallback) ->
                match Volatile.Read(&activeBuild) with
                | Some active when active.key = key ->
                    if Volatile.Read(&generation) = currentGen && not (Volatile.Read(&isShutdown)) then
                        ValueSome(struct (fallback, false))
                    else
                        ValueNone
                | _ -> ValueNone
            | None -> ValueNone

        member _.Request(baseKey: 'Key) =
            let mutable cancellation: CancellationTokenSource option = None
            let mutable replacedPending: CarrierSnapshotPendingBuild<'Key> option = None
            let mutable start: CarrierSnapshotActiveBuild<'Key, 'Entity, 'Result> option = None

            let access =
                lock gate (fun () ->
                    if isShutdown then
                        raise (ObjectDisposedException(nameof CarrierSnapshotBuildGate))

                    let key = struct (baseKey, generation)
                    let exact =
                        lastCompleted
                        |> Option.bind (fun (completedKey, result) ->
                            if completedKey = key then Some result else None)

                    match exact, activeBuild with
                    | Some result, _ ->
                        { key = key
                          exact = Some result
                          fallback = Some result
                          task = None
                          retry = None }
                    | None, Some active when active.key = key ->
                        { key = key
                          exact = None
                          fallback = lastCompleted |> Option.map snd
                          task = Some active.completion.Task
                          retry = None }
                    | None, Some active ->
                        target <- Some key
                        cancellation <- Some active.cancellation
                        replacedPending <- pending
                        let pendingBuild = { key = key; signal = newSignal () }
                        pending <- Some pendingBuild
                        { key = key
                          exact = None
                          fallback = lastCompleted |> Option.map snd
                          task = None
                          retry = Some(pendingBuild.signal.Task :> Task) }
                    | None, None ->
                        target <- Some key
                        replacedPending <- pending
                        pending <- None
                        let struct (resourceEpoch, entities) = capture ()
                        let owner = Interlocked.Increment(&nextOwner)
                        let active =
                            { key = key
                              resourceEpoch = resourceEpoch
                              entities = entities
                              cancellation = new CancellationTokenSource()
                              completion =
                                TaskCompletionSource<'Result>(TaskCreationOptions.RunContinuationsAsynchronously)
                              owner = owner }
                        activeBuild <- Some active
                        start <- Some active
                        { key = key
                          exact = None
                          fallback = lastCompleted |> Option.map snd
                          task = Some active.completion.Task
                          retry = None })

            replacedPending |> Option.iter signal
            cancellation
            |> Option.iter (fun source ->
                try
                    source.Cancel()
                with :? ObjectDisposedException ->
                    ())

            start
            |> Option.iter (fun active ->
                try
                    schedule (fun () -> run active)
                with error ->
                    finish active (Choice3Of3 error))

            access

        member _.Invalidate() =
            let active, pendingToSignal =
                lock gate (fun () ->
                    generation <- generation + 1
                    target <- None
                    let active = activeBuild
                    let pendingToSignal = pending
                    pending <- None
                    active, pendingToSignal)

            // Publication is already barred by target=None under the gate.
            // Cancellation runs outside the gate in case callbacks execute inline.
            pendingToSignal |> Option.iter signal
            active |> Option.iter cancel

        member _.ShutdownAsync() =
            let task, active, pendingToSignal =
                lock gate (fun () ->
                    match shutdownTask with
                    | Some task -> task, None, None
                    | None ->
                        isShutdown <- true
                        generation <- generation + 1
                        target <- None
                        let active = activeBuild
                        let pendingToSignal = pending
                        pending <- None
                        let task = observeShutdown active
                        shutdownTask <- Some task
                        task, active, pendingToSignal)

            pendingToSignal |> Option.iter signal
            active |> Option.iter cancel
            task

        interface IDisposable with
            member this.Dispose() = this.ShutdownAsync().GetAwaiter().GetResult()

    type internal CarrierScopeResolver
        (
            resources: IResourceAPI<STLComputedData>,
            lookup: STLLookup,
            getInfoService: unit -> InfoService option
        ) =

        let mutable snapshotHitCount = 0L
        let mutable snapshotMissCount = 0L
        let mutable snapshotBuildCount = 0L
        let emptyVars = CWTools.Utilities.Utils2.PrefixOptimisedStringSet()

        let emptyExpandedNodeOwners () =
            Dictionary<Node, struct (Entity * Node)>(HashIdentity.Reference)

        let scopeByName name =
            scopeManager.AllScopes
            |> List.tryFind (fun scope ->
                String.Equals(scopeManager.GetName scope, name, StringComparison.OrdinalIgnoreCase))

        let cachedScopeByName name =
            let mutable cached: Scope option = None
            fun () ->
                match cached with
                | Some _ as found -> found
                | None ->
                    let found = scopeByName name
                    if found.IsSome then cached <- found
                    found

        let planetScope = cachedScopeByName "Planet"
        let shipScope = cachedScopeByName "Ship"
        let carrierScope = cachedScopeByName "Carrier"
        let colonyScope = cachedScopeByName "Colony"
        let countryScope = cachedScopeByName "Country"

        let scopeName (scope: Scope) = scopeManager.GetName scope

        let isScope name scope =
            String.Equals(scopeName scope, name, StringComparison.OrdinalIgnoreCase)

        let hostMaskOfScope scope =
            if isScope "Planet" scope then PlanetHost
            elif isScope "Ship" scope then ShipHost
            elif isScope "Carrier" scope || isScope "Colony" scope then AnyCarrierHost
            else 0

        let hostScope mask =
            match mask with
            | PlanetHost -> planetScope ()
            | ShipHost -> shipScope ()
            | AnyCarrierHost -> carrierScope ()
            | _ -> None

        let setCurrent current (context: ScopeContext) =
            let scopes =
                match context.Scopes with
                | [] -> [ current ]
                | _ :: tail -> current :: tail

            { context with Scopes = scopes }

        let setCarrierHost current (context: ScopeContext) =
            let root =
                if isScope "Carrier" context.Root then current else context.Root

            { setCurrent current context with Root = root }

        let normalizeKey (key: string) =
            let len = key.Length
            if len = 0 then
                key
            else
                let mutable clean =
                    not (Char.IsWhiteSpace key.[0])
                    && not (Char.IsWhiteSpace key.[len - 1])
                    && key.[0] <> '"'
                    && key.[len - 1] <> '"'
                let mutable i = 0
                while clean && i < len do
                    let c = key.[i]
                    if (c >= 'A' && c <= 'Z') || c >= '\u0080' then
                        clean <- false
                    i <- i + 1
                let norm = if clean then key else key.Trim().Trim('"').ToLowerInvariant()
                if norm.StartsWith("hidden:", StringComparison.Ordinal) then norm.Substring(7) else norm

        let cleanValue (value: string) =
            if isNull value then "" else value.Trim().Trim('"')

        let addScope key scope map =
            if String.IsNullOrWhiteSpace key || scope.Equals scopeManager.AnyScope || scope.Equals scopeManager.InvalidScope then
                map
            else
                map
                |> Map.change (key.ToLowerInvariant()) (fun existing ->
                        existing |> Option.defaultValue Set.empty |> Set.add scope |> Some)

        let addEventTargetScope eventId targetName scope map =
            if String.IsNullOrWhiteSpace eventId || String.IsNullOrWhiteSpace targetName then
                map
            else
                map
                |> Map.change (eventId.ToLowerInvariant()) (fun existing ->
                    existing
                    |> Option.defaultValue Map.empty
                    |> addScope targetName scope
                    |> Some)

        let addMask key mask map =
            if String.IsNullOrWhiteSpace key || mask = 0 then map
            else
                map
                |> Map.change (key.ToLowerInvariant()) (fun existing ->
                    Some((existing |> Option.defaultValue 0) ||| mask))

        let addEvidence key evidence map =
            if String.IsNullOrWhiteSpace key || String.IsNullOrWhiteSpace evidence then map
            else
                map
                |> Map.change (key.ToLowerInvariant()) (fun existing ->
                    Some(evidence :: (existing |> Option.defaultValue []) |> List.distinct))

        let addFromChain key (chain: Scope list) map =
            let chain = chain |> Seq.truncate 4 |> Seq.toList
            if String.IsNullOrWhiteSpace key || chain.IsEmpty then map
            else
                map
                |> Map.change (key.ToLowerInvariant()) (fun existing ->
                    let updated = existing |> Option.defaultValue Set.empty |> Set.add chain
                    if updated.Count <= 256 then
                        Some updated
                    else
                        // Highly connected event graphs must stay bounded; overflow
                        // falls back conservatively instead of selecting one call path.
                        let depth = updated |> Seq.map List.length |> Seq.max
                        Some(Set.singleton(List.replicate depth scopeManager.AnyScope)))

        let chooseScope (scopes: Set<Scope>) =
            if scopes.Count = 1 then
                scopes |> Seq.tryHead
            else
                let mask = scopes |> Seq.fold (fun acc scope -> acc ||| hostMaskOfScope scope) 0
                if mask = AnyCarrierHost && scopes |> Seq.forall (fun scope -> hostMaskOfScope scope <> 0) then
                    carrierScope ()
                else
                    Some scopeManager.AnyScope

        let mergeFromChains (chains: Set<Scope list>) =
            let depth = chains |> Seq.map List.length |> Seq.append [ 0 ] |> Seq.max |> min 4
            [ 0 .. depth - 1 ]
            |> List.map (fun index ->
                chains
                |> Seq.choose (List.tryItem index)
                |> Set.ofSeq
                |> chooseScope
                |> Option.defaultValue scopeManager.AnyScope)

        let allNodes (node: Node) =
            let result = ResizeArray<Node>()
            let stack = Stack<Node>()
            stack.Push(node)

            while stack.Count > 0 do
                let current = stack.Pop()
                result.Add(current)
                let children = current.AllArray

                for i = children.Length - 1 downto 0 do
                    match children.[i] with
                    | NodeC child -> stack.Push(child)
                    | _ -> ()

            result :> seq<Node>

        let tryPathTo (target: Node) (root: Node) =
            let rec loop path (node: Node) =
                if node.Position.Equals target.Position then
                    Some(List.rev (node :: path))
                else
                    node.Nodes
                    |> Seq.tryPick (fun child ->
                        if rangeContainsRange child.Position target.Position then
                            loop (node :: path) child
                        else
                            None)

            loop [] root

        let tryStaticContextAt (entity: Entity) (position: range) =
            getInfoService ()
            |> Option.bind (fun info ->
                let pos = mkPos position.StartLine (int position.StartColumn)
                info.GetInfo(pos, entity) |> Option.map fst)

        let tryStaticContext (entity: Entity) (node: Node) =
            tryStaticContextAt entity node.Position

        let contextFromReplaceScopes (replaceScopes: ReplaceScopes) =
            let root =
                replaceScopes.root
                |> Option.orElse replaceScopes.this
                |> Option.defaultValue scopeManager.AnyScope

            let prevs = replaceScopes.prevs |> Option.defaultValue []
            let scopes = replaceScopes.this |> Option.map (fun current -> current :: prevs) |> Option.defaultValue prevs

            { Root = root
              From = replaceScopes.froms |> Option.defaultValue []
              FromDepth = 0
              FromDepthStack = []
              Scopes = scopes }

        let trySubtypeContext typeName (root: Node) =
            let subtypeMatches (subtype: SubTypeDefinition) =
                let key = root.Key
                let fieldMatches =
                    subtype.typeKeyField
                    |> Option.forall (fun field -> String.Equals(field, key, StringComparison.OrdinalIgnoreCase))

                let prefixMatches =
                    subtype.startsWith
                    |> Option.forall (fun prefix -> key.StartsWith(prefix, StringComparison.OrdinalIgnoreCase))

                let regexMatches =
                    subtype.typeKeyRegex
                    |> Option.forall (fun pattern ->
                        System.Text.RegularExpressions.Regex.IsMatch(
                            key,
                            pattern,
                            System.Text.RegularExpressions.RegexOptions.IgnoreCase
                        ))

                fieldMatches && prefixMatches && regexMatches

            lookup.typeDefs
            |> List.filter (fun definition -> String.Equals(definition.name, typeName, StringComparison.OrdinalIgnoreCase))
            |> List.collect (fun definition -> definition.subtypes)
            |> List.filter subtypeMatches
            |> List.tryPick (fun subtype ->
                match subtype.replaceScopes, subtype.pushScope with
                | Some scopes, _ -> Some(contextFromReplaceScopes scopes)
                | None, Some scope ->
                    Some
                        { Root = scope
                          From = []
                          FromDepth = 0
                          FromDepthStack = []
                          Scopes = [ scope ] }
                | None, None -> None)

        let mutable cachedConfigRulesRef: RootRule array = null
        let mutable cachedRulePushScopes = Dictionary<string, Scope>(StringComparer.OrdinalIgnoreCase)

        let getRulePushScopes () =
            let rules = lookup.configRules
            if not (Object.ReferenceEquals(cachedConfigRulesRef, rules)) then
                let dict = Dictionary<string, Scope>(StringComparer.OrdinalIgnoreCase)
                for rule in rules do
                    match rule with
                    | AliasRule(("effect" | "trigger"), (NodeRule(SpecificField(SpecificValue name), _), opts)) ->
                        match opts.pushScope with
                        | Some ps when not (ps.Equals scopeManager.AnyScope) ->
                            let key = CWTools.Utilities.StringResource.stringManager.GetStringForID name.normal
                            if not (dict.ContainsKey key) then
                                dict[key] <- ps
                        | _ -> ()
                    | _ -> ()
                cachedRulePushScopes <- dict
                cachedConfigRulesRef <- rules
            cachedRulePushScopes

        let changeContextByKey (key: string) (context: ScopeContext) =
            match
                changeScope.Invoke(
                    false,
                    true,
                    lookup.eventTargetLinksMap,
                    lookup.valueTriggerMap,
                    [],
                    emptyVars,
                    key.AsSpan(),
                    context
                )
            with
            | ScopeResult.NewScope(newContext, _, _) -> newContext
            | _ ->
                let normalized = normalizeKey key
                match getRulePushScopes().TryGetValue normalized with
                | true, pushScope -> context.PushScopeReset pushScope
                | false, _ -> context

        let contextAtNodeFromRoot typeName (root: Node) (target: Node) =
            trySubtypeContext typeName root
            |> Option.map (fun rootContext ->
                tryPathTo target root
                |> Option.map (fun path ->
                    path
                    |> List.tail
                    |> List.rev
                    |> List.tail
                    |> List.rev
                    |> List.fold (fun context node -> changeContextByKey node.Key context) rootContext)
                |> Option.defaultValue rootContext)

        let contextInsideNodeFromRoot (rootContext: ScopeContext) (root: Node) (target: Node) =
            tryPathTo target root
            |> Option.map (fun path ->
                path
                |> List.tail
                |> List.fold (fun context node -> changeContextByKey node.Key context) rootContext)
            |> Option.defaultValue rootContext

        let resolveExpression (context: ScopeContext) value =
            let value = cleanValue value
            if String.IsNullOrWhiteSpace value then context.CurrentScope
            else (changeContextByKey value context).CurrentScope

        let setChainItem index value chain =
            let missing = index - List.length chain + 1
            let padded = if missing > 0 then chain @ List.replicate missing scopeManager.AnyScope else chain
            padded |> List.mapi (fun itemIndex existing -> if itemIndex = index then value else existing)

        let eventFromChain (context: ScopeContext) (eventCall: Node) =
            computeEventFromChain resolveExpression context eventCall

        let rec conditionHostMask negated (node: Node) =
            let key = normalizeKey node.Key

            if key = "or" || key = "nor" || key = "nand" then
                0
            else
                let direct =
                    node.Leaves
                    |> Seq.choose (fun leaf ->
                        if String.Equals(leaf.Key, "carrier_is_type", StringComparison.OrdinalIgnoreCase) then
                            match cleanValue leaf.ValueText |> fun value -> value.ToLowerInvariant() with
                            | "planet" -> Some(if negated then ShipHost else PlanetHost)
                            | "ship" -> Some(if negated then PlanetHost else ShipHost)
                            | _ -> None
                        else
                            None)
                    |> Seq.distinct
                    |> Seq.toList

                let nested =
                    node.Nodes
                    |> Seq.map (fun child ->
                        conditionHostMask (if normalizeKey child.Key = "not" then not negated else negated) child)
                    |> Seq.filter ((<>) 0)
                    |> Seq.distinct
                    |> Seq.toList

                match direct @ nested |> List.distinct with
                | [ mask ] -> mask
                | _ -> 0

        let impliedHostMask (node: Node) =
            let key = normalizeKey node.Key
            let conditionKeys = set [ "limit"; "trigger"; "potential"; "allow" ]

            if conditionKeys.Contains key then
                conditionHostMask false node
            else
                node.Nodes
                |> Seq.filter (fun child -> conditionKeys.Contains(normalizeKey child.Key))
                |> Seq.map (conditionHostMask false)
                |> Seq.filter ((<>) 0)
                |> Seq.distinct
                |> Seq.toList
                |> function
                    | [ mask ] -> mask
                    | _ -> 0

        let callbackKeys =
            set
                [ "fail_trigger"
                  "abort_trigger"
                  "on_success"
                  "on_progress_25"
                  "on_progress_50"
                  "on_progress_75"
                  "on_start"
                  "on_fail"
                  "on_cancel" ]

        let callbackKeySet =
            HashSet<string>(callbackKeys, StringComparer.OrdinalIgnoreCase)

        let isPotentiallyRelevantResolveKey (rawKey: string) =
            if String.IsNullOrEmpty rawKey then
                false
            else
                let span = rawKey.AsSpan().Trim().Trim('"')
                let span =
                    if span.StartsWith("hidden:".AsSpan(), StringComparison.OrdinalIgnoreCase) then
                        span.Slice(7)
                    else
                        span

                span.EndsWith("_event".AsSpan(), StringComparison.OrdinalIgnoreCase)
                || span.StartsWith("event_target:".AsSpan(), StringComparison.OrdinalIgnoreCase)
                || span.Equals("target".AsSpan(), StringComparison.OrdinalIgnoreCase)
                || callbackKeySet.GetAlternateLookup<ReadOnlySpan<char>>().Contains(span)

        let hasLogicalPathSegment (segment: string) (entity: Entity) =
            let logicalPath = entity.logicalpath.Replace('\\', '/').TrimStart('/')
            let segment = segment.Trim('/').TrimEnd('/') + "/"

            logicalPath.StartsWith(segment, StringComparison.OrdinalIgnoreCase)
            || logicalPath.Contains("/" + segment, StringComparison.OrdinalIgnoreCase)

        let isSpecialProjectPath (entity: Entity) =
            hasLogicalPathSegment "common/special_projects" entity

        let isSituationPath (entity: Entity) =
            hasLogicalPathSegment "common/situations" entity

        let isOnActionPath (entity: Entity) =
            hasLogicalPathSegment "common/on_actions" entity

        let isEventPath (entity: Entity) =
            hasLogicalPathSegment "events" entity

        let projectIdOfRoot (root: Node) =
            let key = root.TagText "key" |> cleanValue
            if String.IsNullOrWhiteSpace key then root.Key else key

        let eventScopeForProject (projectId: string) (root: Node) projectCreationScopes projectLocationScopes =
            let eventScope = root.TagText "event_scope" |> cleanValue |> fun value -> value.ToLowerInvariant()
            match eventScope with
            | "planet_event" -> planetScope ()
            | "ship_event" -> shipScope ()
            | "country_event" -> countryScope ()
            | "colony_event" -> colonyScope ()
            | "carrier_event" ->
                projectLocationScopes
                |> Map.tryFind (projectId.ToLowerInvariant())
                |> Option.bind chooseScope
                |> Option.orElseWith (fun () ->
                    projectCreationScopes
                    |> Map.tryFind (projectId.ToLowerInvariant())
                    |> Option.bind chooseScope)
                |> Option.bind (fun scope ->
                    if hostMaskOfScope scope = 0 then carrierScope () else Some scope)
                |> Option.orElseWith (fun () -> carrierScope ())
            | _ -> None

        let projectCallbackContext
            (projectId: string)
            (root: Node)
            callbackKey
            projectCreationScopes
            projectLocationScopes
            (fallback: ScopeContext)
            =
            let eventScope =
                eventScopeForProject projectId root projectCreationScopes projectLocationScopes
                |> Option.defaultValue scopeManager.AnyScope

            let creationScope =
                projectCreationScopes
                |> Map.tryFind (projectId.ToLowerInvariant())
                |> Option.bind chooseScope
                |> Option.defaultValue scopeManager.AnyScope

            let ownerScope = countryScope () |> Option.defaultValue scopeManager.AnyScope

            let current, callbackRoot, froms =
                match callbackKey with
                | "on_success"
                | "on_progress_25"
                | "on_progress_50"
                | "on_progress_75"
                | "on_start" -> eventScope, eventScope, [ creationScope ]
                | "fail_trigger"
                | "abort_trigger" ->
                    ownerScope, ownerScope, [ eventScope; creationScope ]
                | "on_fail"
                | "on_cancel" ->
                    ownerScope, ownerScope, [ eventScope; creationScope ]
                | _ -> fallback.CurrentScope, fallback.Root, fallback.From

            let resolved =
                { setCurrent current fallback with
                    Root = callbackRoot
                    From = froms
                    FromDepth = 0
                    FromDepthStack = [] }

            match callbackKey with
            | "on_success"
            | "on_progress_25"
            | "on_progress_50"
            | "on_progress_75"
            | "on_start" -> { resolved with Scopes = [ eventScope; ownerScope ] }
            | _ -> resolved

        let callbackContextAt
            projectId
            (root: Node)
            (target: Node)
            projectCreationScopes
            projectLocationScopes
            fallback
            =
            root.Nodes
            |> Seq.tryFind (fun callback ->
                callbackKeys.Contains(normalizeKey callback.Key)
                && rangeContainsRange callback.Position target.Position)
            |> Option.map (fun callback ->
                let baseContext =
                    projectCallbackContext
                        projectId
                        root
                        (normalizeKey callback.Key)
                        projectCreationScopes
                        projectLocationScopes
                        fallback

                tryPathTo target callback
                |> Option.map (fun path ->
                    path
                    |> List.tail
                    |> List.rev
                    |> List.tail
                    |> List.rev
                    |> List.fold (fun context node -> changeContextByKey node.Key context) baseContext)
                |> Option.defaultValue baseContext)

        let buildSnapshot resourceEpoch carrierEpoch buildGeneration (entities: Entity array) (cancellationToken: CancellationToken) =
            let checkCancellation () = cancellationToken.ThrowIfCancellationRequested()
            checkCancellation ()
            let buildNumber = Interlocked.Increment(&snapshotBuildCount)
            let startedAt = Stopwatch.StartNew()
            let allocatedBefore = GC.GetTotalAllocatedBytes(false)
            Utils.log $"CarrierSnapshot build-start build={buildNumber} resourceEpoch={resourceEpoch} carrierEpoch={carrierEpoch} generation={buildGeneration} entities={entities.Length}"
            // Expanded inline-script nodes keep the template's source range. Keep
            // their concrete caller/root ownership by object identity so contextual
            // event-target inference does not jump back to the unexpanded template.
            let expandedNodeOwners = emptyExpandedNodeOwners ()
            let expandedFileIndexes = HashSet<int>()
            let rootNodeCache = Dictionary<Node, Node array>(HashIdentity.Reference)
            let cachedAllNodes (root: Node) =
                match rootNodeCache.TryGetValue root with
                | true, nodes -> nodes
                | _ ->
                    let nodes = allNodes root |> Seq.toArray
                    rootNodeCache[root] <- nodes
                    nodes

            for entity in entities do
                checkCancellation ()
                let entityFileIdx =
                    if String.Equals(entity.entity.Position.FileName, entity.filepath, StringComparison.OrdinalIgnoreCase) then
                        entity.entity.Position.FileIndex
                    else
                        -1
                for root in entity.entity.Nodes do
                    for node in cachedAllNodes root do
                        let nodeFileIdx = node.Position.FileIndex
                        if nodeFileIdx <> entityFileIdx then
                            let nodeFileName = node.Position.FileName
                            if
                                not (String.IsNullOrWhiteSpace nodeFileName)
                                && not (String.Equals(nodeFileName, entity.filepath, StringComparison.OrdinalIgnoreCase))
                            then
                                expandedNodeOwners[node] <- struct (entity, root)
                                expandedFileIndexes.Add nodeFileIdx |> ignore

            let eventDefinitions = Dictionary<string, struct (Entity * Node)>(StringComparer.OrdinalIgnoreCase)
            let carrierEventIds = HashSet<string>(StringComparer.OrdinalIgnoreCase)

            for entity in entities do
                if isEventPath entity then
                    for root in entity.entity.Nodes do
                        let eventId = root.TagText "id" |> cleanValue
                        if not (String.IsNullOrWhiteSpace eventId) && (normalizeKey root.Key).EndsWith("_event", StringComparison.Ordinal) then
                            eventDefinitions[eventId] <- struct (entity, root)
                            if normalizeKey root.Key = "carrier_event" then carrierEventIds.Add eventId |> ignore

            let mutable projectCreationScopes: Map<string, Set<Scope>> = Map.empty
            let mutable projectLocationScopes: Map<string, Set<Scope>> = Map.empty
            let mutable situationScopes: Map<string, Set<Scope>> = Map.empty

            for entity in entities do
                checkCancellation ()
                for root in entity.entity.Nodes do
                    for node in cachedAllNodes root do
                        match normalizeKey node.Key with
                        | "enable_special_project" ->
                            let id = node.TagText "name" |> cleanValue
                            let nodeContext =
                                tryStaticContext entity node
                                |> Option.orElseWith (fun () ->
                                    if isEventPath entity then contextAtNodeFromRoot "event" root node else None)

                            match nodeContext with
                            | Some context when not (String.IsNullOrWhiteSpace id) ->
                                let location = node.TagText "location"
                                projectCreationScopes <- addScope id context.CurrentScope projectCreationScopes
                                if not (String.IsNullOrWhiteSpace(cleanValue location)) then
                                    projectLocationScopes <-
                                        addScope id (resolveExpression context location) projectLocationScopes
                            | _ -> ()
                        | "start_situation" ->
                            let id = node.TagText "type" |> cleanValue
                            let target = node.TagText "target"
                            let nodeContext =
                                tryStaticContext entity node
                                |> Option.orElseWith (fun () ->
                                    if isEventPath entity then contextAtNodeFromRoot "event" root node else None)

                            match nodeContext with
                            | Some context when not (String.IsNullOrWhiteSpace id) && not (String.IsNullOrWhiteSpace target) ->
                                situationScopes <- addScope id (resolveExpression context target) situationScopes
                            | _ -> ()
                        | _ -> ()

            let mutable situationEventTargetScopes: Map<string, Set<Scope>> = Map.empty

            for entity in entities do
                if isSituationPath entity then
                    for root in entity.entity.Nodes do
                        match situationScopes |> Map.tryFind (root.Key.ToLowerInvariant()) with
                        | Some targets ->
                            for node in cachedAllNodes root do
                                if normalizeKey node.Key = "situation_event" then
                                    let eventId = node.TagText "id" |> cleanValue
                                    for target in targets do
                                        situationEventTargetScopes <-
                                            addScope eventId target situationEventTargetScopes
                        | None -> ()

            let mutable seeds: Map<string, int> = Map.empty
            let mutable evidence: Map<string, string list> = Map.empty
            let mutable eventFromChains: Map<string, Set<Scope list>> = Map.empty
            let carrierDependencies = ResizeArray<string * string * Node * ScopeContext>()
            let eventDependencies = ResizeArray<string * string * Node * ScopeContext>()

            for pair in eventDefinitions do
                let eventId = pair.Key
                let struct (_, root) = pair.Value

                if carrierEventIds.Contains eventId then
                    let mask = impliedHostMask root
                    if mask <> 0 then
                        seeds <- addMask eventId mask seeds
                        evidence <- addEvidence eventId $"carrier_is_type in %s{root.Position.FileName}:%i{root.Position.StartLine}" evidence

            for entity in entities do
                checkCancellation ()
                for root in entity.entity.Nodes do
                    let rootEventId = root.TagText "id" |> cleanValue
                    let callerEventId =
                        if (normalizeKey root.Key).EndsWith("_event", StringComparison.Ordinal) && eventDefinitions.ContainsKey rootEventId then
                            Some rootEventId
                        else
                            None

                    let callerCarrierId =
                        if normalizeKey root.Key = "carrier_event" && carrierEventIds.Contains rootEventId then Some rootEventId else None

                    for node in cachedAllNodes root do
                        if (normalizeKey node.Key).EndsWith("_event", StringComparison.Ordinal) && not (node.Position.Equals root.Position) then
                            let targetId = node.TagText "id" |> cleanValue
                            if eventDefinitions.ContainsKey targetId then
                                let staticContext =
                                    tryStaticContext entity node
                                    |> Option.orElseWith (fun () ->
                                        if isEventPath entity then contextAtNodeFromRoot "event" root node else None)
                                    |> Option.defaultValue
                                        { Root = scopeManager.AnyScope
                                          From = []
                                          FromDepth = 0
                                          FromDepthStack = []
                                          Scopes = [] }

                                let context =
                                    if isSpecialProjectPath entity then
                                        callbackContextAt
                                            (projectIdOfRoot root)
                                            root
                                            node
                                            projectCreationScopes
                                            projectLocationScopes
                                            staticContext
                                        |> Option.defaultValue staticContext
                                    else
                                        staticContext

                                match callerEventId with
                                | Some caller ->
                                    eventDependencies.Add(caller, targetId, node, context)

                                    let staticChain = eventFromChain context node
                                    match staticChain with
                                    | first :: _
                                        when callerCarrierId.IsNone
                                             && not (first.Equals scopeManager.AnyScope) ->
                                        eventFromChains <- addFromChain targetId staticChain eventFromChains
                                    | _ -> ()
                                | None ->
                                    eventFromChains <- addFromChain targetId (eventFromChain context node) eventFromChains

                                if carrierEventIds.Contains targetId then
                                    let mask = hostMaskOfScope context.CurrentScope
                                    match callerCarrierId, mask, isScope "Carrier" context.Root with
                                    | Some caller, AnyCarrierHost, true -> carrierDependencies.Add(caller, targetId, node, context)
                                    | _, 0, _ ->
                                        seeds <- addMask targetId AnyCarrierHost seeds
                                        evidence <- addEvidence targetId $"unknown caller at %s{node.Position.FileName}:%i{node.Position.StartLine}" evidence
                                    | _, value, _ ->
                                        seeds <- addMask targetId value seeds
                                        evidence <-
                                            addEvidence
                                                targetId
                                                $"%s{scopeName context.CurrentScope} caller at %s{node.Position.FileName}:%i{node.Position.StartLine}"
                                                evidence

                    if isOnActionPath entity then
                        let eventListNodes =
                            cachedAllNodes root
                            |> Seq.filter (fun node ->
                                let key = normalizeKey node.Key
                                key = "events" || key = "random_events")

                        for eventList in eventListNodes do
                            let listContext =
                                trySubtypeContext "on_action" root
                                |> Option.orElseWith (fun () -> tryStaticContext entity eventList)
                                |> Option.defaultValue
                                    { Root = scopeManager.AnyScope
                                      From = []
                                      FromDepth = 0
                                      FromDepthStack = []
                                      Scopes = [] }

                            let mask = hostMaskOfScope listContext.CurrentScope

                            for value in eventList.LeafValues do
                                let targetId = cleanValue value.ValueText
                                if eventDefinitions.ContainsKey targetId then
                                    eventFromChains <- addFromChain targetId listContext.From eventFromChains
                                    if carrierEventIds.Contains targetId then
                                        seeds <- addMask targetId (if mask = 0 then AnyCarrierHost else mask) seeds
                                        evidence <- addEvidence targetId $"on_action %s{root.Key} (%s{scopeName listContext.CurrentScope})" evidence

                            for value in eventList.Leaves do
                                let targetId = cleanValue value.ValueText
                                if eventDefinitions.ContainsKey targetId then
                                    eventFromChains <- addFromChain targetId listContext.From eventFromChains
                                    if carrierEventIds.Contains targetId then
                                        seeds <- addMask targetId (if mask = 0 then AnyCarrierHost else mask) seeds
                                        evidence <- addEvidence targetId $"on_action %s{root.Key} (%s{scopeName listContext.CurrentScope})" evidence

            let eventDepsLower =
                [| for caller, target, eventCall, staticContext in eventDependencies ->
                    struct (caller.ToLowerInvariant(), target, target.ToLowerInvariant(), eventCall, staticContext) |]
            let carrierDepsLower =
                [| for caller, target, _, _ in carrierDependencies ->
                    struct (caller, caller.ToLowerInvariant(), target, target.ToLowerInvariant()) |]

            let mutable eventHosts = seeds
            let mutable changed = true
            let mutable iterations = 0
            while changed && iterations < 64 do
                checkCancellation ()
                changed <- false
                iterations <- iterations + 1

                for struct (callerKey, target, targetKey, eventCall, staticContext) in eventDepsLower do
                    match eventFromChains |> Map.tryFind callerKey with
                    | None -> ()
                    | Some callerChains when callerChains.IsEmpty -> ()
                    | Some callerChains ->
                        let callerMask = eventHosts |> Map.tryFind callerKey |> Option.defaultValue 0
                        let callerHostOpt = hostScope callerMask
                        for chain in callerChains do
                            let callerContext =
                                let withFrom =
                                    { staticContext with
                                        From = chain
                                        FromDepth = 0
                                        FromDepthStack = [] }
                                match callerHostOpt with
                                | Some callerScope -> setCarrierHost callerScope withFrom
                                | None -> withFrom

                            let beforeCount =
                                match eventFromChains |> Map.tryFind targetKey with
                                | Some s -> s.Count
                                | None -> 0

                            eventFromChains <- addFromChain target (eventFromChain callerContext eventCall) eventFromChains

                            let afterCount =
                                match eventFromChains |> Map.tryFind targetKey with
                                | Some s -> s.Count
                                | None -> 0

                            if afterCount <> beforeCount then changed <- true

                for struct (caller, callerKey, target, targetKey) in carrierDepsLower do
                    let callerMask = eventHosts |> Map.tryFind callerKey |> Option.defaultValue 0
                    if callerMask <> 0 then
                        let before = eventHosts |> Map.tryFind targetKey |> Option.defaultValue 0
                        let after = before ||| callerMask
                        if after <> before then
                            eventHosts <- addMask target callerMask eventHosts
                            evidence <- addEvidence target $"carrier_event from %s{caller}" evidence
                            changed <- true

            let mutable directEventSavedTargetScopes: Map<string, Map<string, Set<Scope>>> = Map.empty
            let mutable globalSavedTargetScopes: Map<string, Set<Scope>> = Map.empty

            // ComputedData already records the scope at each concrete save site,
            // including parameter-substituted inline-script expansions. Index it
            // by target name so the event graph only has to add lifetime/ownership
            // association instead of re-inferring a duplicated template range.
            let savedTargetScopesByName =
                lookup.savedEventTargets
                |> Seq.groupBy (fun (name, _, _) -> name.ToLowerInvariant())
                |> Seq.map (fun (name, saves) -> name, saves |> Seq.toArray)
                |> Map.ofSeq

            // Rule-driven iterators such as random_owned_planet can only be
            // interpreted by the completed InfoService. During early game
            // construction, leave target bindings unresolved and rebuild this
            // snapshot once InfoService is available instead of recording the
            // event root scope as false evidence.
            if getInfoService().IsSome then
                for pair in eventDefinitions do
                    checkCancellation ()
                    let eventId = pair.Key
                    let struct (entity, root) = pair.Value
                    let rootContext =
                        trySubtypeContext "event" root
                        |> Option.defaultValue
                            { Root = scopeManager.AnyScope
                              From = []
                              FromDepth = 0
                              FromDepthStack = []
                              Scopes = [] }

                    let rootContext =
                        match eventFromChains |> Map.tryFind (eventId.ToLowerInvariant()) with
                        | Some chains when not chains.IsEmpty ->
                            { rootContext with
                                From = mergeFromChains chains
                                FromDepth = 0
                                FromDepthStack = [] }
                        | _ -> rootContext

                    let rootContext =
                        let mask = eventHosts |> Map.tryFind (eventId.ToLowerInvariant()) |> Option.defaultValue 0
                        match hostScope mask with
                        | Some eventScope -> setCarrierHost eventScope rootContext
                        | None -> rootContext

                    for node in cachedAllNodes root do
                        // Expanded inline-script nodes retain the source inline
                        // file's range; their call-site scope is handled by the
                        // normal expansion pass.
                        if rangeContainsRange root.Position node.Position then
                            let mutable cachedPathContext : ScopeContext voption = ValueNone
                            let mutable cachedIsExpanded = -1
                            for leaf in node.Leaves do
                                if leaf.Key.Length >= 20 then
                                    let key = normalizeKey leaf.Key
                                    if key = "save_event_target_as" || key = "save_global_event_target_as" then
                                        let pathContext =
                                            match cachedPathContext with
                                            | ValueSome c -> c
                                            | ValueNone ->
                                                let c = contextInsideNodeFromRoot rootContext root node
                                                cachedPathContext <- ValueSome c
                                                c
                                        let isExpandedNode =
                                            if cachedIsExpanded < 0 then
                                                let v =
                                                    expandedNodeOwners.Count > 0
                                                    && expandedFileIndexes.Contains node.Position.FileIndex
                                                    && expandedNodeOwners.ContainsKey node
                                                cachedIsExpanded <- if v then 1 else 0
                                                v
                                            else
                                                cachedIsExpanded = 1
                                        let targetName = cleanValue leaf.ValueText
                                        let canonicalSavedScope =
                                            savedTargetScopesByName
                                            |> Map.tryFind (targetName.ToLowerInvariant())
                                            |> Option.map (fun saves ->
                                                saves
                                                |> Seq.choose (fun (_, position, scope) ->
                                                    if position.Equals leaf.Position then Some scope else None)
                                                |> Set.ofSeq)
                                            |> Option.filter (fun scopes -> not scopes.IsEmpty)
                                            |> Option.bind chooseScope
                                            |> Option.filter (fun scope ->
                                                not (scope.Equals scopeManager.AnyScope)
                                                && not (scope.Equals scopeManager.InvalidScope))

                                        let pathNodeContext =
                                            if
                                                pathContext.CurrentScope.Equals scopeManager.AnyScope
                                                || pathContext.CurrentScope.Equals scopeManager.InvalidScope
                                            then
                                                None
                                            else
                                                Some pathContext

                                        let nodeContext =
                                            match canonicalSavedScope with
                                            | Some scope -> Some(setCurrent scope pathContext)
                                            | None when isExpandedNode ->
                                                // The template range may occur in several
                                                // expansions inside the same caller file.
                                                // A positional InfoService lookup can then
                                                // select a different event root and report
                                                // its Country scope. The concrete expanded
                                                // root/path is unambiguous here.
                                                pathNodeContext
                                            | None ->
                                                tryStaticContextAt entity leaf.Position
                                                |> Option.filter (fun context ->
                                                    not (context.CurrentScope.Equals scopeManager.AnyScope)
                                                    && not (context.CurrentScope.Equals scopeManager.InvalidScope))
                                                |> Option.orElseWith (fun () -> pathNodeContext)

                                        match nodeContext with
                                        | Some nodeContext when key = "save_global_event_target_as" ->
                                            globalSavedTargetScopes <-
                                                addScope targetName nodeContext.CurrentScope globalSavedTargetScopes
                                        | Some nodeContext ->
                                            directEventSavedTargetScopes <-
                                                addEventTargetScope
                                                    eventId
                                                    targetName
                                                    nodeContext.CurrentScope
                                                    directEventSavedTargetScopes
                                        | None -> ()

            // Ordinary event targets are inherited only by events reached from
            // the saving event. A directly saved name in the callee shadows the
            // inherited binding, while multiple callers are merged conservatively.
            let directKeysByEvent =
                let d = Dictionary<string, HashSet<string>>(directEventSavedTargetScopes.Count, StringComparer.Ordinal)
                for kv in directEventSavedTargetScopes do
                    let hs = HashSet<string>(StringComparer.Ordinal)
                    for tkv in kv.Value do hs.Add(tkv.Key) |> ignore
                    d.[kv.Key] <- hs
                d

            let mutableTargets =
                let d = Dictionary<string, Dictionary<string, HashSet<Scope>>>(directEventSavedTargetScopes.Count, StringComparer.Ordinal)
                for kv in directEventSavedTargetScopes do
                    let inner = Dictionary<string, HashSet<Scope>>(kv.Value.Count, StringComparer.Ordinal)
                    for tkv in kv.Value do
                        inner.[tkv.Key] <- HashSet<Scope>(tkv.Value)
                    d.[kv.Key] <- inner
                d

            let distinctEventEdges =
                let seen = HashSet<struct (string * string)>()
                let arr = ResizeArray<struct (string * string)>()
                for struct (callerKey, _, targetKey, _, _) in eventDepsLower do
                    let pair = struct (callerKey, targetKey)
                    if seen.Add pair then arr.Add pair
                arr.ToArray()

            let mutable targetScopesChanged = true
            let mutable targetScopeIterations = 0

            while targetScopesChanged && targetScopeIterations < 64 do
                checkCancellation ()
                targetScopesChanged <- false
                targetScopeIterations <- targetScopeIterations + 1

                for struct (callerKey, targetKey) in distinctEventEdges do
                    match mutableTargets.TryGetValue(callerKey) with
                    | false, _ -> ()
                    | true, callerTargets when callerTargets.Count = 0 -> ()
                    | true, callerTargets ->
                        let hasDirect, directSet = directKeysByEvent.TryGetValue(targetKey)
                        let mutable targetDict = Unchecked.defaultof<Dictionary<string, HashSet<Scope>>>
                        let mutable hasTargetDict = mutableTargets.TryGetValue(targetKey, &targetDict)
                        for tkv in callerTargets do
                            let targetName = tkv.Key
                            if not (hasDirect && directSet.Contains targetName) then
                                if not hasTargetDict then
                                    targetDict <- Dictionary<string, HashSet<Scope>>(StringComparer.Ordinal)
                                    mutableTargets.[targetKey] <- targetDict
                                    hasTargetDict <- true
                                let mutable destSet = Unchecked.defaultof<HashSet<Scope>>
                                if not (targetDict.TryGetValue(targetName, &destSet)) then
                                    destSet <- HashSet<Scope>()
                                    targetDict.[targetName] <- destSet
                                for sc in tkv.Value do
                                    if destSet.Add sc then
                                        targetScopesChanged <- true

            let eventSavedTargetScopes =
                mutableTargets
                |> Seq.map (fun kv ->
                    kv.Key,
                    kv.Value
                    |> Seq.map (fun tkv -> tkv.Key, Set.ofSeq tkv.Value)
                    |> Map.ofSeq)
                |> Map.ofSeq

            checkCancellation ()

            let snapshot =
                { resourceEpoch = resourceEpoch
                  carrierEpoch = carrierEpoch
                  generation = buildGeneration
                  eventHosts = eventHosts
                  eventEvidence = evidence
                  eventFromChains = eventFromChains
                  eventSavedTargetScopes = eventSavedTargetScopes
                  globalSavedTargetScopes = globalSavedTargetScopes
                  projectCreationScopes = projectCreationScopes
                  projectLocationScopes = projectLocationScopes
                  situationTargetScopes = situationScopes
                  situationEventTargetScopes = situationEventTargetScopes
                  expandedNodeOwners = expandedNodeOwners
                  expandedFileIndexes = expandedFileIndexes }

            checkCancellation ()
            startedAt.Stop()
            let allocatedAfter = GC.GetTotalAllocatedBytes(false)
            Utils.log $"CarrierSnapshot build-end build={buildNumber} resourceEpoch={resourceEpoch} carrierEpoch={carrierEpoch} generation={buildGeneration} entities={entities.Length} elapsedMs={startedAt.ElapsedMilliseconds} allocDeltaMB={(allocatedAfter - allocatedBefore) / 1048576L}"
            snapshot

        let snapshotGate =
            new CarrierSnapshotBuildGate<int, Entity, CarrierInferenceSnapshot>(
                (fun () ->
                    let resourceEpoch = ResourceManagerEager.currentResource ()
                    let entities =
                        resources.AllEntities()
                        |> Seq.choose (fun struct (entity, _) ->
                            if CarrierContribution.isRelevantEntity entity then Some entity else None)
                        |> Seq.toArray
                    struct (resourceEpoch, entities)),
                (fun resourceEpoch carrierEpoch buildGeneration entities cancellationToken ->
                    Utils.log $"CarrierSnapshot miss resourceEpoch={resourceEpoch} carrierEpoch={carrierEpoch} generation={buildGeneration} hits={Volatile.Read(&snapshotHitCount)} misses={Volatile.Read(&snapshotMissCount)}"
                    buildSnapshot resourceEpoch carrierEpoch buildGeneration entities cancellationToken)
            )

        let rec currentSnapshot () =
            let resourceEpoch = ResourceManagerEager.currentResource ()
            let carrierEpoch = ResourceManagerEager.currentCarrier ()

            let emptySnapshot generation =
                { resourceEpoch = resourceEpoch
                  carrierEpoch = carrierEpoch
                  generation = generation
                  eventHosts = Map.empty
                  eventEvidence = Map.empty
                  eventFromChains = Map.empty
                  eventSavedTargetScopes = Map.empty
                  globalSavedTargetScopes = Map.empty
                  projectCreationScopes = Map.empty
                  projectLocationScopes = Map.empty
                  situationTargetScopes = Map.empty
                  situationEventTargetScopes = Map.empty
                  expandedNodeOwners = emptyExpandedNodeOwners ()
                  expandedFileIndexes = HashSet<int>() }

            let result snapshot isComplete =
                { snapshot = snapshot
                  isComplete = isComplete
                  resourceEpoch = resourceEpoch
                  carrierEpoch = carrierEpoch }

            let rec request () =
                match snapshotGate.TryGetFast carrierEpoch with
                | ValueSome(struct (snapshot, true)) ->
                    Interlocked.Increment(&snapshotHitCount) |> ignore
                    result snapshot true
                | ValueSome(struct (fallback, false)) ->
                    Interlocked.Increment(&snapshotMissCount) |> ignore
                    result fallback false
                | ValueNone ->
                let access = snapshotGate.Request carrierEpoch
                let struct (_, generation) = access.key

                match access.exact with
                | Some snapshot ->
                    Interlocked.Increment(&snapshotHitCount) |> ignore
                    result snapshot true
                | None when snapshotGate.IsBuildingOnCurrentThread ->
                    access.fallback
                    |> Option.defaultWith (fun () -> emptySnapshot generation)
                    |> fun fallback -> result fallback false
                | None ->
                    Interlocked.Increment(&snapshotMissCount) |> ignore
                    match access.fallback, access.task, access.retry with
                    | Some fallback, _, _ ->
                        // Preserve responsiveness during edits. Exact carrier
                        // semantics reject this stale snapshot until publication.
                        result fallback false
                    | None, Some task, _ ->
                        try
                            task.GetAwaiter().GetResult() |> ignore
                            request ()
                        with
                        | :? OperationCanceledException -> currentSnapshot ()
                        | _ -> result (emptySnapshot generation) false
                    | None, None, Some retry ->
                        retry.GetAwaiter().GetResult()
                        currentSnapshot ()
                    | None, None, None -> result (emptySnapshot generation) false

            request ()

        let tryEntityAndRoot (snapshot: CarrierInferenceSnapshot) (node: Node) =
            let mutable owner = Unchecked.defaultof<struct (Entity * Node)>
            if
                snapshot.expandedNodeOwners.Count > 0
                && snapshot.expandedFileIndexes.Contains node.Position.FileIndex
                && snapshot.expandedNodeOwners.TryGetValue(node, &owner)
            then
                let struct (entity, root) = owner
                Some(entity, root)
            else
                resources.GetEntityByFilePath node.Position.FileName
                |> Option.bind (fun struct (entity, _) ->
                    let roots = entity.entity.Nodes
                    let mutable found = None
                    let mutable i = 0
                    while found.IsNone && i < roots.Length do
                        let r = roots.[i]
                        if rangeContainsRange r.Position node.Position then
                            found <- Some(entity, r)
                        i <- i + 1
                    found)

        member _.Invalidate() = snapshotGate.Invalidate()

        member _.ShutdownAsync() = snapshotGate.ShutdownAsync()

        interface IDisposable with
            member this.Dispose() = this.ShutdownAsync().GetAwaiter().GetResult()

        member _.Resolve(node: IClause, context: ScopeContext) =
            match node with
            | :? Node as node ->
                if not (isPotentiallyRelevantResolveKey node.Key)
                   && not (isScope "Carrier" context.CurrentScope) then
                    None
                else
                let resolveWithSnapshot snapshot =
                    let mutable resolved = context
                    let mutable changed = false

                    match tryEntityAndRoot snapshot node with
                    | Some(entity, root) ->
                        let rootKey = normalizeKey root.Key
                        if rootKey.EndsWith("_event", StringComparison.Ordinal) && node.Position.Equals root.Position then
                            let eventId = root.TagText "id" |> cleanValue
                            if rootKey = "carrier_event" then
                                let mask = snapshot.eventHosts |> Map.tryFind (eventId.ToLowerInvariant()) |> Option.defaultValue AnyCarrierHost
                                match hostScope mask with
                                | Some exact when mask = PlanetHost || mask = ShipHost ->
                                    resolved <- setCarrierHost exact resolved
                                    changed <- true
                                | _ -> ()

                            match snapshot.eventFromChains |> Map.tryFind (eventId.ToLowerInvariant()) with
                            | Some chains when not chains.IsEmpty ->
                                resolved <-
                                    { resolved with
                                        From = mergeFromChains chains
                                        FromDepth = 0
                                        FromDepthStack = [] }
                                changed <- true
                            | _ -> ()

                        let normalizedNodeKey = normalizeKey node.Key
                        let eventTargetSuffix =
                            if normalizedNodeKey.StartsWith("event_target:", StringComparison.Ordinal) then
                                Some(normalizedNodeKey.Substring("event_target:".Length))
                            else
                                None

                        if rootKey.EndsWith("_event", StringComparison.Ordinal) && eventTargetSuffix.IsSome then
                            let eventId = root.TagText "id" |> cleanValue
                            let targetPath =
                                eventTargetSuffix.Value.Split('.', StringSplitOptions.RemoveEmptyEntries)
                                |> Array.toList

                            let targetName =
                                targetPath
                                |> List.tryHead
                                |> Option.defaultValue ""
                                |> fun name -> name.TrimEnd('?')

                            let localScope =
                                snapshot.eventSavedTargetScopes
                                |> Map.tryFind (eventId.ToLowerInvariant())
                                |> Option.bind (Map.tryFind (targetName.ToLowerInvariant()))
                                |> Option.bind chooseScope

                            let globalScope =
                                snapshot.globalSavedTargetScopes
                                |> Map.tryFind (targetName.ToLowerInvariant())
                                |> Option.bind chooseScope

                            let inferredScope =
                                match localScope with
                                | Some scope -> Some scope
                                | None ->
                                    // A globally saved name can legitimately have
                                    // several runtime types. Do not replace a more
                                    // precise call-site result with that global
                                    // ambiguity; concrete global evidence still
                                    // corrects polluted flat lookup results.
                                    globalScope
                                    |> Option.filter (fun scope ->
                                        not (scope.Equals scopeManager.AnyScope)
                                        || resolved.CurrentScope.Equals scopeManager.AnyScope)

                            match inferredScope with
                            | Some targetScope ->
                                let pathContext =
                                    targetPath
                                    |> List.skip 1
                                    |> List.fold
                                        (fun targetContext link -> changeContextByKey link targetContext)
                                        (setCurrent targetScope resolved)

                                // A dotted scope path resolves each link in order, but
                                // enters the final result as one scope frame. Intermediate
                                // links must not become visible through PREV.
                                resolved <-
                                    { setCurrent pathContext.CurrentScope resolved with
                                        FromDepth = pathContext.FromDepth }
                                changed <- true
                            | _ -> ()

                        if isSpecialProjectPath entity && callbackKeys.Contains(normalizeKey node.Key) then
                            resolved <-
                                projectCallbackContext
                                    (projectIdOfRoot root)
                                    root
                                    (normalizeKey node.Key)
                                    snapshot.projectCreationScopes
                                    snapshot.projectLocationScopes
                                    resolved
                            changed <- true

                        if isSituationPath entity && normalizeKey node.Key = "target" && resolved.CurrentScope.Equals scopeManager.AnyScope then
                            match snapshot.situationTargetScopes |> Map.tryFind (root.Key.ToLowerInvariant()) |> Option.bind chooseScope with
                            | Some target ->
                                resolved <- setCurrent target resolved
                                changed <- true
                            | None -> ()

                        if rootKey = "situation_event" && normalizeKey node.Key = "target" then
                            let eventId = root.TagText "id" |> cleanValue
                            match snapshot.situationEventTargetScopes |> Map.tryFind (eventId.ToLowerInvariant()) |> Option.bind chooseScope with
                            | Some target ->
                                resolved <- setCurrent target resolved
                                changed <- true
                            | None -> ()
                    | None -> ()

                    if isScope "Carrier" resolved.CurrentScope then
                        let mask = impliedHostMask node
                        match hostScope mask with
                        | Some exact when mask = PlanetHost || mask = ShipHost ->
                            resolved <- setCarrierHost exact resolved
                            changed <- true
                        | _ -> ()

                    if changed then Some resolved else None

                let snapshotResult = currentSnapshot ()
                if snapshotResult.isComplete then
                    resolveWithSnapshot snapshotResult.snapshot
                else
                    // A stale snapshot may contain nodes and event edges from a
                    // different resource epoch. Preserve the caller's generic
                    // Carrier context until the exact snapshot is published.
                    None
            | _ -> None

        member _.EventEvidence (eventId: string) =
            let snapshotResult = currentSnapshot ()
            if snapshotResult.isComplete then
                snapshotResult.snapshot.eventEvidence
                |> Map.tryFind (eventId.ToLowerInvariant())
                |> Option.defaultValue []
            else
                []

        member _.ScopeEvidence(node: Node) =
            let snapshotResult = currentSnapshot ()
            let snapshot = snapshotResult.snapshot
            let evidence = ResizeArray<string>()
            let mutable carrierRelevant = false

            match snapshotResult.isComplete, (if snapshotResult.isComplete then tryEntityAndRoot snapshot node else None) with
            | true, Some(entity, root) ->
                let rootKey = normalizeKey root.Key
                let path = tryPathTo node root |> Option.defaultValue [ root ]

                if rootKey = "carrier_event" then
                    carrierRelevant <- true
                    let eventId = root.TagText "id" |> cleanValue
                    snapshot.eventEvidence
                    |> Map.tryFind (eventId.ToLowerInvariant())
                    |> Option.defaultValue []
                    |> evidence.AddRange

                for ancestor in path do
                    let mask = impliedHostMask ancestor
                    if mask = PlanetHost || mask = ShipHost then
                        carrierRelevant <- true
                        evidence.Add($"carrier_is_type guard at %s{ancestor.Position.FileName}:%i{ancestor.Position.StartLine}")

                if isSpecialProjectPath entity && root.TagText "event_scope" |> cleanValue |> normalizeKey = "carrier_event" then
                    carrierRelevant <- true
                    let projectId = projectIdOfRoot root
                    let creationScopes =
                        snapshot.projectLocationScopes
                        |> Map.tryFind (projectId.ToLowerInvariant())
                        |> Option.defaultValue Set.empty
                        |> Seq.map scopeName
                        |> String.concat " | "

                    evidence.Add($"special_project %s{projectId} event_scope = carrier_event")
                    if not (String.IsNullOrWhiteSpace creationScopes) then
                        evidence.Add($"enable_special_project location scopes: %s{creationScopes}")

                if isSituationPath entity && path |> List.exists (fun ancestor -> normalizeKey ancestor.Key = "target") then
                    let targetScopes =
                        snapshot.situationTargetScopes
                        |> Map.tryFind (root.Key.ToLowerInvariant())
                        |> Option.defaultValue Set.empty
                        |> Seq.filter (fun scope -> hostMaskOfScope scope <> 0)
                        |> Seq.map scopeName
                        |> String.concat " | "

                    if not (String.IsNullOrWhiteSpace targetScopes) then
                        carrierRelevant <- true
                        evidence.Add($"start_situation target scopes for %s{root.Key}: %s{targetScopes}")
            | _ -> ()

            carrierRelevant, (evidence |> Seq.distinct |> Seq.toList), (not snapshotResult.isComplete)

    let createEmbeddedSettings embeddedFiles cachedResourceData (configs: (string * string) list) cachedRuleMetadata =
        initializeScopesAndModifierCategories configs defaultScopeInputs defaultModifiersInputs

        let triggers, effects =
            configs
            |> List.tryFind (fun (fn, _) -> Path.GetFileName fn = "trigger_docs.log")
            |> Option.map (fun (fn, ft) ->
                DocsParser.parseDocsFile fn
                |> (function
                    | FParsec.CharParsers.ParserResult.Success(p, _, _) ->
                        DocsParser.processDocs scopeManager.ParseScopes p
                    | FParsec.CharParsers.ParserResult.Failure(e, _, _) ->
                        eprintfn "%A" e
                        ([], [])))
            |> Option.defaultWith (fun () ->
                Utils.logError "trigger_docs.log was not found in stellaris config"
                ([], []))


        let stlSetupModifiers =
            if configs |> List.exists (fun (fn, _) -> Path.GetFileName fn = "modifiers.log") then
                configs
                |> List.tryFind (fun (fn, _) -> Path.GetFileName fn = "modifiers.log")
                |> Option.map (fun (fn, ft) ->
                    StellarisModifierParser.parseLogsFile fn
                    |> (function
                        | FParsec.CharParsers.ParserResult.Success(p, _, _) -> StellarisModifierParser.processLogs p
                        | FParsec.CharParsers.ParserResult.Failure(e, _, _) -> []))
                |> Option.defaultWith (fun () ->
                    Utils.logError "modifiers.log was not found in stellaris config"
                    [])
            else
                configs
                |> List.tryFind (fun (fn, _) -> Path.GetFileName fn = "setup.log")
                |> Option.map (fun (fn, ft) -> SetupLogParser.parseLogsFile fn)
                |> Option.bind (function
                    | FParsec.CharParsers.ParserResult.Success(p, _, _) -> Some(SetupLogParser.processLogs p)
                    | FParsec.CharParsers.ParserResult.Failure(e, _, _) -> None)
                |> Option.defaultWith (fun () ->
                    Utils.logError "setup.log was not found in stellaris config"
                    [])

        let stlRulesMods = getActualModifiers configs

        let stlLocCommands =
            configs
            |> List.tryFind (fun (fn, _) -> Path.GetFileName fn = "localisation.cwt")
            |> Option.map (fun (fn, ft) -> UtilityParser.loadLocCommands fn ft)
            |> Option.defaultValue ([], [], [])

        let stlEventTargetLinks =
            configs
            |> List.tryFind (fun (fn, _) -> Path.GetFileName fn = "links.cwt")
            |> Option.map (fun (fn, ft) ->
                UtilityParser.loadEventTargetLinks
                    scopeManager.AnyScope
                    (scopeManager.ParseScope())
                    scopeManager.AllScopes
                    fn
                    ft)
            |> Option.defaultValue []

        let featureSettings = getFeatureSettings configs

        { triggers = triggers
          effects = effects
          modifiers = stlSetupModifiers.Concat(stlRulesMods).ToArray()
          embeddedFiles = embeddedFiles
          cachedResourceData = cachedResourceData
          localisationCommands = Legacy stlLocCommands
          eventTargetLinks = stlEventTargetLinks
          cachedRuleMetadata = cachedRuleMetadata
          featureSettings = featureSettings }


type StellarisSettings = GameSetupSettings<STLLookup>

open STLGameFunctions

type STLGame(setupSettings: StellarisSettings) =
    let validationSettings =
        { validators =
            CWTools.Validation.ValidationCore.toLocalStructureValidators
                [ valTechnology, "tech"
                  validateIfElse, "ifelse2"
                  validateNOTMultiple, "notmultiple"
                  validateRedundantANDWithNOR, "AND"
                  validateDeprecatedSetName, "setname"
                  validateScriptedActionScopeOrder, "scriptedactionscopeorder"
                  validateEvents, "eventsSimple"
                  validatePreTriggers, "pre"
                  validateIfWithNoEffect, "ifnoeffect"
                  validateMtthWithModifier, "mtthmodifier"
                  validateDynamicNameDigitSuffix, "dynamicnamedigit"
                  validateNestedScopeIteration, "nestediteration"
                  validateZeroFactorInWeightModifier, "zerofactor"
                  validateCrossScopeVariableInLoop, "crossscopevar"
                  validateDuplicateScopeChaining, "dupscopechain"
                  validateTopLevelInlineScriptUnsupported, "toplevelinlinescript"
                  validateInlineScriptInsideStringList, "inlinescriptinlist"
                  validateQuotedParameterBreaksEvaluation, "quotedparambreaks"
                  validateRedundantQuotedParameter, "redundantquotedparam" ]
          globalValidators =
            [ validateVariables, "var"
              validateShipDesigns, "designs"
              validatePlanetKillers, "pk"
              valMegastructureGraphics, "megastructure"
              valPlanetClassGraphics, "pcg"
              validateInlineScriptHighUsage, "inlinescriptusage"
              validateScriptedRecursionDepth, "scriptedrecursiondepth" ]
          dynamicValidators = [ validateVariables, "var" ]
          experimentalValidators = [ valSectionGraphics, "sections"; valComponentGraphics, "component" ]
          heavyExperimentalValidators = [ getEventChains, "event chains" ]
          experimental = setupSettings.validation.experimental
          fileValidators = []
          globalFileValidators = [ validateTechnologies, "tech2" ]
          lookupValidators = []
          globalLookupValidators =
              (validateHotContextCost, "hotcontextcost")
              :: (validateSyncEffectsInLoop, "synceffectinloop")
              :: (validateUnsafeScopeSwitchInHotContext, "unsafescopeswitch")
              :: (validateEconomicCatAIBudget, "aibudget")
              :: commonValidationRules
          lookupFileValidators = []
          scriptedParamsValidators =
            [ valScriptedEffectParams, "scripted_effects"
              valScriptValueParams, "script_values" ]
          useRules =
            setupSettings.rules
            |> Option.map (fun o -> o.validateRules)
            |> Option.defaultValue false
          debugRulesOnly =
            setupSettings.rules
            |> Option.map (fun o -> o.debugRulesOnly)
            |> Option.defaultValue false
          localisationValidators = [ valTechLocs; valPolicies ]

        }

    let embeddedSettings =
        match setupSettings.embedded with
        | FromConfig(ef, crd) ->
            createEmbeddedSettings
                ef
                crd
                (setupSettings.rules
                 |> Option.map (fun r -> r.ruleFiles)
                 |> Option.defaultValue [])
                None
        | Metadata cmd ->
            createEmbeddedSettings
                []
                []
                (setupSettings.rules
                 |> Option.map (fun r -> r.ruleFiles)
                 |> Option.defaultValue [])
                (Some cmd)
        | ManualSettings e -> e

    let settings =
        { rootDirectories = setupSettings.rootDirectories
          excludeGlobPatterns = setupSettings.excludeGlobPatterns
          embedded = embeddedSettings
          GameSettings.rules = setupSettings.rules
          validation = setupSettings.validation
          scriptFolders = setupSettings.scriptFolders
          modFilter = setupSettings.modFilter
          initialLookup = STLLookup()
          maxFileSize = setupSettings.maxFileSize
          enableInlineScripts = true }

    do
        if scopeManager.Initialized |> not then
            Utils.logError (sprintf "%A has no scopes" (settings.rootDirectories |> Array.head))
        else
            ()

    let locSettings =
        settings.embedded.localisationCommands
        |> function
            | Legacy(l, v, links) ->
                (if l.Length = 0 then
                     Legacy([], [], [])
                 else
                     Legacy(l, v, links))
            | _ -> Legacy([], [], [])

    let settings =
        { settings with
            embedded =
                { settings.embedded with
                    localisationCommands = locSettings }
            initialLookup = STLLookup() }

    let legacyLocDataTypes =
        settings.embedded.localisationCommands
        |> function
            | Legacy(c, v, links) -> (c, v, (links, settings.embedded.eventTargetLinks))
            | _ -> ([], [], ([], []))

    let processLocalisationFunction lookup =
        (createLocalisationFunctions STL.locStaticSettings createLocDynamicSettings legacyLocDataTypes lookup)

    let mutable dynamicScopeOverride: IClause -> ScopeContext -> ScopeContext option = fun _ _ -> None
    let mutable getActiveInfoService: unit -> InfoService option = fun () -> None
    let mutable carrierResolver: CarrierScopeResolver option = None

    let ensureCarrierResolver resources lookup =
        match carrierResolver with
        | Some resolver -> resolver
        | None ->
            let resolver = new CarrierScopeResolver(resources, lookup, fun () -> getActiveInfoService ())
            carrierResolver <- Some resolver
            dynamicScopeOverride <- fun node context -> resolver.Resolve(node, context)
            resolver

    let refreshConfigAfterFirstTypesWithCarrier lookup resources embeddedSettings =
        refreshConfigAfterFirstTypesHook lookup resources embeddedSettings
        ensureCarrierResolver resources lookup |> ignore

    let rulesManagerSettings =
        { rulesSettings = settings.rules
          useFormulas = false
          stellarisScopeTriggers = true
          parseScope = scopeManager.ParseScope()
          allScopes = scopeManager.AllScopes
          anyScope = scopeManager.AnyScope
          scopeGroups = scopeManager.ScopeGroups
          changeScope = changeScope
          scopeContextOverride = fun node context -> dynamicScopeOverride node context
          defaultContext = defaultContext
          defaultLang = STL STLLang.Default
          oneToOneScopesNames = oneToOneScopesNames
          loadConfigRulesHook = loadConfigRulesHook
          refreshConfigBeforeFirstTypesHook = Hooks.refreshConfigBeforeFirstTypesHook
          refreshConfigAfterFirstTypesHook = refreshConfigAfterFirstTypesWithCarrier
          refreshConfigAfterVarDefHook = refreshConfigAfterVarDefHook
          locFunctions = processLocalisationFunction }

    let game =
        GameObject<STLComputedData, STLLookup>.CreateGame
            (settings,
             "stellaris",
             scriptFolders,
             Compute.STL.computeSTLData,
             Compute.STL.computeSTLDataUpdate,
             (STLLocalisationService >> (fun f -> f :> ILocalisationAPICreator)),
             processLocalisationFunction,
             defaultContext,
             noneContext,
             Encoding.UTF8,
             Encoding.GetEncoding(1252),
             validationSettings,
             STLGameFunctions.globalLocalisation,
             STLGameFunctions.afterUpdateFile,
             ".yml",
             rulesManagerSettings,
             setupSettings.debugSettings)
            afterInit

    let carrierScopeResolver = ensureCarrierResolver game.Resources game.Lookup
    do
        getActiveInfoService <- fun () -> game.InfoService
        carrierScopeResolver.Invalidate()

    let lookup = game.Lookup
    let resources = game.Resources
    let fileManager = game.FileManager

    let references =
        References<_>(resources, lookup, game.LocalisationManager.GetCleanLocalisationAPIs())

    let parseErrors () =
        resources.GetResources()
        |> List.choose (function
            | EntityResource(_, e) -> Some e
            | _ -> None)
        |> List.choose (fun r ->
            r.result
            |> function
                | Fail result when r.validate -> Some(r.filepath, result.error, result.position)
                | _ -> None)



    member _.Lookup = lookup
    member internal _.LastLazyRefreshStats = game.LastLazyRefreshStats
    member internal _.IncrementalLocalisationValidationCount = game.IncrementalLocalisationValidationCount
    member internal _.LocalisationPublicationIdentity = game.LocalisationPublicationIdentity
    member internal _.LocalisationPublicationStats = game.LocalisationPublicationStats
    member internal _.LocalisationManager = game.LocalisationManager

    interface IScopeInferenceProvider with
        member _.ScopeInferenceAtPos pos file _text scopes =
            let rec deepestNode (node: Node) =
                node.Nodes
                |> Seq.tryFind (fun child -> rangeContainsPos child.Position pos)
                |> Option.map deepestNode
                |> Option.defaultValue node

            resources.GetEntityByFilePath file
            |> Option.bind (fun struct (entity, _) ->
                entity.entity.Nodes
                |> Seq.tryFind (fun root -> rangeContainsPos root.Position pos)
                |> Option.map deepestNode)
            |> Option.bind (fun node ->
                let relevant, evidence, isPending = carrierScopeResolver.ScopeEvidence node
                if not relevant then
                    None
                else
                    let resolved = scopeManager.GetName scopes.CurrentScope
                    let certainty =
                        if String.Equals(resolved, "Planet", StringComparison.OrdinalIgnoreCase)
                           || String.Equals(resolved, "Ship", StringComparison.OrdinalIgnoreCase) then
                            "exact"
                        elif String.Equals(resolved, "Carrier", StringComparison.OrdinalIgnoreCase) then
                            "union"
                        else
                            "unresolved"

                    Some
                        { kind = "carrier_host"
                          candidates = [ "Planet"; "Ship" ]
                          resolvedScope = resolved
                          certainty = certainty
                          evidence =
                            if evidence.IsEmpty then
                                [ "No unique Planet/Ship caller was found; preserving the Carrier union." ]
                            else
                                evidence
                          isIncomplete = isPending })

    interface IGame<STLComputedData> with
        member _.ParserErrors() = parseErrors ()

        member _.ValidationErrors() =
            let s, d = game.ValidationManager.Validate(false, resources.ValidatableEntities()) in s @ d

        member _.LocalisationErrors(force: bool, forceGlobal: bool) =
            getLocalisationErrors game globalLocalisation (force, forceGlobal)

        member _.Folders() = fileManager.AllFolders()
        member _.AllFiles() = resources.GetResources()

        member _.AllLoadedLocalisation() =
            game.LocalisationManager.LocalisationFileNames()

        member _.ScriptedTriggers() = lookup.triggers
        member _.ScriptedEffects() = lookup.effects
        member _.ScriptedVariables() = lookup.scriptedVariables
        member _.StaticModifiers() = lookup.staticModifiers
        member _.UpdateFile shallow file text = game.UpdateFile shallow file text
        member _.UpdateFileInteractive file text = game.UpdateFileInteractive file text
        member _.PrepareUpdateFileInteractive file text = game.PrepareUpdateFileInteractive file text
        member _.CommitUpdateFileInteractive staged = game.CommitUpdateFileInteractive staged
        member _.ValidateFileInteractive staged = game.ValidateFileInteractive staged
        member _.ValidateOverlayFile(file, text) = game.ValidateOverlayFile file text
        member _.ValidateOverlayFilesCancellable(files, shouldCancel) =
            game.ValidateOverlayFilesCancellable files shouldCancel
        member _.ValidateFile shallow file = game.ValidateFile shallow file
        member _.ValidateFiles files = game.ValidateFiles files
        member _.ValidateFilesLocalCancellable(files, shouldCancel) =
            game.ValidateFilesLocalCancellable(files, shouldCancel)
        member _.AllEntities() = resources.AllEntities()

        member _.References() =
            References<_>(resources, lookup, game.LocalisationManager.GetCleanLocalisationAPIs())

        member _.Complete pos file text =
            completion fileManager game.completionService game.InfoService game.ResourceManager pos file text

        member _.ScopesAtPos pos file text =
            scopesAtPos fileManager game.ResourceManager game.InfoService scopeManager.AnyScope pos file text

        member _.GoToType pos file text =
            getInfoAtPos
                fileManager
                game.ResourceManager
                game.InfoService
                game.LocalisationManager
                lookup
                (settings.validation.langs |> Array.tryHead |> Option.defaultValue (STL STLLang.English))
                pos
                file
                text

        member _.FindAllRefs pos file text =
            findAllRefsFromPos fileManager game.ResourceManager game.InfoService pos file text

        member _.FindAllRefsByType typeName id =
            findAllRefsByType game.ResourceManager game.InfoService typeName id

        member _.TypeReferenceIndex() =
            getOrBuildTypeReferenceIndex game.ResourceManager game.InfoService

        member _.InfoAtPos pos file text = game.InfoAtPos pos file text

        member _.OverrideModeAtPath file = game.OverrideModeAtPath file

        member _.OverrideModes() = game.OverrideModes()

        member _.OverrideModesInfo() = game.OverrideModesInfo()

        member _.ReplaceConfigRules rules =
            let result =
                game.ReplaceConfigRules
                    { ruleFiles = rules
                      validateRules = true
                      debugRulesOnly = false
                      debugMode = false } //refreshRuleCaches game (Some { ruleFiles = rules; validateRules = true; debugRulesOnly = false; debugMode = false})
            carrierScopeResolver.Invalidate()
            result

        member _.PrepareConfigRules rules =
            game.PrepareConfigRules
                { ruleFiles = rules
                  validateRules = true
                  debugRulesOnly = false
                  debugMode = false }

        member _.CommitConfigRules staged =
            let committed = game.CommitConfigRules staged
            if committed then carrierScopeResolver.Invalidate()
            committed

        member _.RefreshCaches() =
            game.RefreshCaches()
            carrierScopeResolver.Invalidate()

        member _.PrepareRefreshCaches() = game.PrepareRefreshCaches()

        member _.CommitRefreshCaches(staged) =
            let committed = game.CommitRefreshCaches(staged)
            if committed then carrierScopeResolver.Invalidate()
            committed

        member _.RefreshScriptedTypes files =
            let typeKeys = incrementalTypeKeysForFiles game files
            if typeKeys.IsEmpty then false
            else
                game.RefreshScriptedTypesForFiles(files, typeKeys)
                carrierScopeResolver.Invalidate()
                true

        member _.RemoveScriptedTypes files =
            let containsScriptedVariableContribution =
                files |> List.exists ScriptedVariableContribution.isScriptedVariablesPath

            if containsScriptedVariableContribution then
                false
            else
                let typeKeys = incrementalTypeKeysForFiles game files
                if typeKeys.IsEmpty then false
                else
                    for file in files do
                        game.RemoveFile file |> ignore
                    game.RefreshScriptedTypesForFiles(files, typeKeys)
                    carrierScopeResolver.Invalidate()
                    true

        member _.PrepareFileDeletion(files, scripted) =
            let typeKeys = incrementalTypeKeysForFiles game files
            let hasScriptedVariableContribution =
                files |> List.exists ScriptedVariableContribution.isScriptedVariablesPath

            if scripted then
                if typeKeys.IsEmpty && not hasScriptedVariableContribution then
                    game.PrepareFileDeletionForFiles(files, scripted, [])
                else
                    game.PrepareFileDeletionForFiles(files, scripted, typeKeys)
            else
                game.PrepareFileDeletionForFiles(files, scripted, typeKeys)

        member _.CommitFileDeletion staged =
            let committed = game.CommitFileDeletionForFiles staged
            if committed then carrierScopeResolver.Invalidate()
            committed

        member _.PrepareScriptedTypes(files, additionalSemanticChanged) =
            let typeKeys = incrementalTypeKeysForFiles game files
            let hasScriptedVariableContribution =
                files |> List.exists ScriptedVariableContribution.isScriptedVariablesPath

            if typeKeys.IsEmpty && not additionalSemanticChanged && not hasScriptedVariableContribution then None
            else game.PrepareScriptedTypesForFiles(files, typeKeys, additionalSemanticChanged)

        member _.CommitScriptedTypes staged =
            let committed = game.CommitScriptedTypesForFiles staged
            if committed && staged.semanticChanged then carrierScopeResolver.Invalidate()
            committed

        member _.RefreshLocalisationCaches() =
            game.LocalisationManager.UpdateProcessedLocalisation()

        member _.CleanupCache(existingFiles) = game.CleanupCache existingFiles
        member _.InvalidateFileCache(filepath) = game.InvalidateFileCache filepath

        member _.ForceRecompute() = resources.ForceRecompute()
        member _.ForceDynamicParameterData(timeoutMs, maxEntities) =
            resources.ForceDynamicParameterData(timeoutMs, maxEntities)
        member _.ForceDynamicParameterDataForFiles filepaths =
            resources.ForceDynamicParameterDataForFiles filepaths
        member _.GetInlineScriptCallers scriptName = resources.GetInlineScriptCallers scriptName
        member _.RefreshInlineScriptCallers scriptNames = game.RefreshInlineScriptCallers scriptNames
        member _.PrepareInlineScriptCallers scriptNames = game.PrepareInlineScriptCallers scriptNames
        member _.CommitInlineScriptCallers staged = game.CommitInlineScriptCallers staged
        member _.Types() = game.Lookup.typeDefInfo
        member _.TypeDefs() = game.Lookup.typeDefs

        member _.GetPossibleCodeEdits file text =
            getPreTriggerPossible fileManager game.ResourceManager file text

        member _.GetCodeEdits file text =
            getFastTrigger fileManager game.ResourceManager file text

        member _.GetEventGraphData: GraphDataRequest =
            (fun files gameType depth ->
                graphEventDataForFiles references game.ResourceManager lookup files gameType depth)

        member _.GetEmbeddedMetadata() =
            getEmbeddedMetadata lookup game.LocalisationManager game.ResourceManager

    interface IIncrementalTypeIndex with
        member _.PrepareTypeIndex files =
            let typeKeys = incrementalTypeKeysForFiles game files
            game.PrepareTypeIndexForFiles(files, typeKeys)

        member _.CommitTypeIndex staged = game.CommitTypeIndexForFiles staged

        member _.RemoveTypeIndex files =
            let typeKeys = incrementalTypeKeysForFiles game files
            if typeKeys.IsEmpty then false
            else game.RemoveTypeIndexForFiles(files, typeKeys)

    interface IIncrementalLocalisation with
        member _.IsLocalisationFile filepath = game.IsLocalisationFile filepath
        member _.PeekLocalisationDelta owner = game.PeekLocalisationDelta owner
        member _.AckLocalisationDelta cursor = game.AckLocalisationDelta cursor
        member _.DiscardLocalisationDelta cursor = game.DiscardLocalisationDelta cursor
        member _.TakeLocalisationDelta() = game.TakeLocalisationDelta()
        member _.ValidateLocalisationDelta delta = validateIncrementalLocalisation game delta
        member _.PrepareLocalisationRefresh owner =
            game.PrepareLocalisationRefresh(owner, validateIncrementalLocalisation game)
        member _.TryCommitLocalisationRefresh staged = game.TryCommitLocalisationRefresh staged
        member _.DiscardLocalisationRefresh staged = game.DiscardLocalisationRefresh staged
        member _.ValidateLocalisationFiles files = validateIncrementalLocalisationFiles game [||] files
        member _.RemoveLocalisationFile filepath =
            game.RemoveIncrementalLocalisationFile filepath

    interface IBatchReferenceLookup with
        member _.PrepareRefsByType definitions =
            prepareRefsByType game.ResourceManager game.InfoService definitions

    interface ISemanticDeltaProvider with
        member _.SemanticSignatureForFile filepath =
            semanticSignatureForFile game filepath

    interface IDisposable with
        member _.Dispose() =
            dynamicScopeOverride <- fun _ _ -> None
            getActiveInfoService <- fun () -> None
            (carrierScopeResolver :> IDisposable).Dispose()

    interface IAsyncDisposable with
        member _.DisposeAsync() =
            dynamicScopeOverride <- fun _ _ -> None
            getActiveInfoService <- fun () -> None
            ValueTask(carrierScopeResolver.ShutdownAsync())

    interface ICancellableFileValidation with
        member _.ValidateFileInteractiveCancellable(staged, shouldCancel) =
            game.ValidateFileInteractiveCancellable staged shouldCancel

        member _.ValidateFileCancellable(shallow, file, shouldCancel) =
            game.ValidateFileCancellable shallow file shouldCancel
