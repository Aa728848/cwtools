namespace CWTools.Games.IR

open CWTools.Game
open CWTools.Localisation
open CWTools.Games
open CWTools.Common
open CWTools.Localisation.IR
open System.IO
open CWTools.Validation.Common.CommonValidation
open CWTools.Rules
open CWTools.Common.IRConstants
open CWTools.Process.Scopes.IR
open CWTools.Process.Scopes.Scopes
open System.Text
open CWTools.Games.LanguageFeatures
open System
open CWTools.Games.Helpers
open CWTools.Parser

type IRSettings = GameSetupSettings<IRLookup>

module IRGameFunctions =
    type GameObject = GameObject<IRComputedData, IRLookup>

    let updateModifiers (game: GameObject) =
        game.Lookup.coreModifiers <- game.Settings.embedded.modifiers


    let updateProvinces (game: GameObject) =
        game.Lookup.IRprovinces <- loadDefinitionCsvProvinces game.Resources

    let updateCharacters (game: GameObject) =
        let characterFile =
            game.Resources.GetResources()
            |> List.choose (function
                | FileWithContentResource(_, e) -> Some e
                | _ -> None)
            |> List.tryFind (fun f ->
                f.overwrite <> Overwrite.Overwritten
                && Path.GetFileName(f.filepath) = "character_setup.csv")

        match characterFile with
        | None -> ()
        | Some pf ->
            let lines = pf.filetext.Split([| "\r\n"; "\r"; "\n" |], StringSplitOptions.None)

            let chars =
                lines
                |> Array.choose (fun l ->
                    if l.StartsWith('#') then
                        None
                    else
                        l.Split(',', 3, StringSplitOptions.RemoveEmptyEntries)
                        |> (fun array -> if array.Length > 1 then Some array[1] else None))

            game.Lookup.IRcharacters <- chars


    let refreshConfigBeforeFirstTypesHook (lookup: IRLookup) _ _ =
        let modifierEnums =
            { key = "modifiers"
              values = lookup.coreModifiers |> Array.map _.tag
              description = "Modifiers"
              valuesWithRange = lookup.coreModifiers |> Array.map (fun m -> m.tag, None) }

        let provinceEnums =
            { key = "provinces"
              description = "provinces"
              values = lookup.IRprovinces
              valuesWithRange = lookup.IRprovinces |> Array.map (fun x -> x, None) }

        let charEnums =
            { key = "character_ids"
              description = "character_ids"
              values = lookup.IRcharacters
              valuesWithRange = lookup.IRcharacters |> Array.map (fun x -> x, None) }

        lookup.enumDefs <-
            lookup.enumDefs
            |> Map.add modifierEnums.key (modifierEnums.description, modifierEnums.valuesWithRange)
            |> Map.add provinceEnums.key (provinceEnums.description, provinceEnums.valuesWithRange)
            |> Map.add charEnums.key (charEnums.description, charEnums.valuesWithRange)


    let afterInit (game: GameObject) =
        updateProvinces (game)
        updateCharacters (game)
        updateModifiers (game)

    let createEmbeddedSettings embeddedFiles cachedResourceData (configs: (string * string) list) cachedRuleMetadata =
        createJominiEmbeddedSettings
            defaultScopeInputs
            defaultModifiersInputs
            "ir"
            embeddedFiles
            cachedResourceData
            configs
            cachedRuleMetadata

    let initGame (setupSettings: IRSettings) =
        let embeddedSettings = StandardGameInit.resolveEmbedded setupSettings createEmbeddedSettings
        let validationSettings =
            StandardGameInit.mkValidationSettings [ validateIfWithNoEffect, "ifnoeffect" ] commonValidationRules [] false
        let locDataTypes = StandardGameInit.jominiLocDataTypes embeddedSettings

        StandardGameInit.createGameAndLang
            setupSettings
            embeddedSettings
            validationSettings
            IRLookup
            "imperator"
            scriptFolders
            Compute.Jomini.computeJominiData
            Compute.Jomini.computeJominiDataUpdate
            (IRLocalisationService >> (fun f -> f :> ILocalisationAPICreator))
            (createJominiLocalisationFunctions locDataTypes)
            true
            changeScope
            defaultContext
            noneContext
            (IR IRLang.English)
            (IR IRLang.English)
            oneToOneScopesNames
            Hooks.loadConfigRulesHook
            refreshConfigBeforeFirstTypesHook
            (Hooks.refreshConfigAfterFirstTypesHook false)
            (Hooks.refreshConfigAfterVarDefHook false)
            ".yml"
            afterInit

open IRGameFunctions

type IRGame(setupSettings: IRSettings) =
    inherit CWToolsGameBase<IRComputedData, IRLookup>(initGame setupSettings)
