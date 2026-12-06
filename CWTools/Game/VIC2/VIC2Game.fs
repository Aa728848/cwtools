namespace CWTools.Games.VIC2

open CWTools.Game
open CWTools.Localisation
open CWTools.Utilities.Utils2
open CWTools.Games
open CWTools.Common
open CWTools.Localisation.VIC2Localisation
open System.IO
open CWTools.Validation.Common.CommonValidation
open CWTools.Rules
open CWTools.Common.VIC2Constants
open CWTools.Process.Scopes.VIC2
open CWTools.Process.Scopes.Scopes
open System.Text
open CWTools.Games.LanguageFeatures
open System
open CWTools.Games.Helpers
open CWTools.Parser
open CWTools.Process.Localisation
open Microsoft.FSharp.Collections

type VIC2Settings = GameSetupSettings<VIC2Lookup>

module VIC2GameFunctions =
    type GameObject = GameObject<VIC2ComputedData, VIC2Lookup>

    let createLocDynamicSettings (lookup: Lookup) =
        StandardGameInit.createBasicLocDynamicSettings lookup


    let updateModifiers (game: GameObject) =
        game.Lookup.coreModifiers <- game.Settings.embedded.modifiers

    let updateProvinces (game: GameObject) =
        game.Lookup.VIC2provinces <- loadDefinitionCsvProvinces game.Resources



    let refreshConfigBeforeFirstTypesHook (lookup: VIC2Lookup) _ _ =
        let modifierEnums =
            { key = "modifiers"
              values = lookup.coreModifiers |> Array.map _.tag
              description = "Modifiers"
              valuesWithRange = lookup.coreModifiers |> Array.map (fun m -> m.tag, None) }

        let provinceEnums =
            { key = "provinces"
              description = "provinces"
              values = lookup.VIC2provinces
              valuesWithRange = lookup.VIC2provinces |> Array.map (fun x -> x, None) }

        lookup.enumDefs <-
            lookup.enumDefs
            |> Map.add modifierEnums.key (modifierEnums.description, modifierEnums.valuesWithRange)
            |> Map.add provinceEnums.key (provinceEnums.description, provinceEnums.valuesWithRange)

    let afterInit (game: GameObject) =
        updateProvinces (game)
        updateModifiers (game)

    let createEmbeddedSettings embeddedFiles cachedResourceData (configs: (string * string) list) cachedRuleMetadata =
        createClausewitzEmbeddedSettings
            defaultScopeInputs
            defaultModifiersInputs
            []
            embeddedFiles
            cachedResourceData
            configs
            cachedRuleMetadata

    let initGame (setupSettings: VIC2Settings) =
        let embeddedSettings =
            StandardGameInit.resolveEmbedded setupSettings createEmbeddedSettings
            |> StandardGameInit.normalizeLegacyEmbedded
        let validationSettings =
            StandardGameInit.mkValidationSettings [ validateIfWithNoEffect, "ifnoeffect" ] commonValidationRules [] false
        let locDataTypes = StandardGameInit.legacyLocDataTypes embeddedSettings

        StandardGameInit.createGameAndLang
            setupSettings
            embeddedSettings
            validationSettings
            VIC2Lookup
            "victoria 2"
            scriptFolders
            Compute.computeVIC2Data
            Compute.computeVIC2DataUpdate
            (VIC2LocalisationService >> (fun f -> f :> ILocalisationAPICreator))
            (createLocalisationFunctions VIC2.locStaticSettings createLocDynamicSettings locDataTypes)
            false
            changeScope
            defaultContext
            noneContext
            (VIC2 VIC2Lang.English)
            (VIC2 VIC2Lang.English)
            oneToOneScopesNames
            Hooks.loadConfigRulesHook
            refreshConfigBeforeFirstTypesHook
            (Hooks.refreshConfigAfterFirstTypesHook false)
            (Hooks.refreshConfigAfterVarDefHook false)
            ".yml"
            afterInit

open VIC2GameFunctions

type VIC2Game(setupSettings: VIC2Settings) =
    inherit CWToolsGameBase<VIC2ComputedData, VIC2Lookup>(initGame setupSettings)
