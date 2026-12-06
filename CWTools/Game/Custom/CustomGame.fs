namespace CWTools.Games.Custom

open CWTools.Game
open CWTools.Localisation
open CWTools.Games
open CWTools.Common
open System.IO
open CWTools.Validation.Common.CommonValidation
open CWTools.Process.Scopes
open System.Text
open CWTools.Games.LanguageFeatures
open CWTools.Games.Helpers
open CWTools.Parser
open CWTools.Localisation.Custom

type CustomSettings = GameSetupSettings<JominiLookup>

module CustomGameFunctions =
    type GameObject = GameObject<JominiComputedData, JominiLookup>

    let updateModifiers (game: GameObject) =
        game.Lookup.coreModifiers <- game.Settings.embedded.modifiers

    let afterInit (game: GameObject) = updateModifiers (game)

    let createEmbeddedSettings embeddedFiles cachedResourceData (configs: (string * string) list) cachedRuleMetadata =
        createJominiEmbeddedSettings
            (fun _ -> [||])
            (fun _ -> [||])
            "custom"
            embeddedFiles
            cachedResourceData
            configs
            cachedRuleMetadata

    let initGame (setupSettings: CustomSettings) (gameFolderName: string) =
        let embeddedSettings = StandardGameInit.resolveEmbedded setupSettings createEmbeddedSettings
        let validationSettings =
            StandardGameInit.mkValidationSettings [ validateIfWithNoEffect, "ifnoeffect" ] commonValidationRules [] false
        let changeScope =
            Scopes.createJominiChangeScope
                CWTools.Process.Scopes.IR.oneToOneScopes
                (Scopes.complexVarPrefixFun "variable:from:" "variable:")
        let locDataTypes = StandardGameInit.jominiLocDataTypes embeddedSettings

        StandardGameInit.createGameAndLang
            setupSettings
            embeddedSettings
            validationSettings
            JominiLookup
            gameFolderName
            [||]
            Compute.Jomini.computeJominiData
            Compute.Jomini.computeJominiDataUpdate
            (CustomLocalisationService >> (fun f -> f :> ILocalisationAPICreator))
            (createJominiLocalisationFunctions locDataTypes)
            true
            changeScope
            Scopes.defaultContext
            Scopes.noneContext
            (Custom CustomLang.English)
            (Custom CustomLang.English)
            CWTools.Process.Scopes.IR.oneToOneScopesNames
            Hooks.loadConfigRulesHook
            Hooks.refreshConfigBeforeFirstTypesHook
            (Hooks.refreshConfigAfterFirstTypesHook true)
            (Hooks.refreshConfigAfterVarDefHook true)
            ".yml"
            afterInit

open CustomGameFunctions

type CustomGame(setupSettings: CustomSettings, gameFolderName: string) =
    inherit CWToolsGameBase<JominiComputedData, JominiLookup>(initGame setupSettings gameFolderName)
