namespace CWTools.Games.Jomini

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

type JominiGameObject = GameObject<JominiComputedData, JominiLookup>

/// Per-game knobs shared by the Jomini-derived games (VIC3, EU5, CK3).
type JominiGameProfile =
    { gameName: string
      defaultLang: Lang
      oneToOneScopes: (string * (CWTools.Process.Scopes.ScopeContext * bool -> CWTools.Process.Scopes.ScopeContext * bool)) list
      oneToOneScopesNames: string list
      localisationService: (string * string) list -> ILocalisationAPICreator
      scriptFolders: string array
      afterInit: JominiGameObject -> unit
      includeModifierValidators: bool }

module JominiGameFunctions =
    type GameObject = JominiGameObject

    let createEmbeddedSettings embeddedFiles cachedResourceData (configs: (string * string) list) cachedRuleMetadata =
        createJominiEmbeddedSettings
            (fun _ -> [||])
            (fun _ -> [||])
            "config"
            embeddedFiles
            cachedResourceData
            configs
            cachedRuleMetadata

    let initGame (setupSettings: GameSetupSettings<JominiLookup>) (profile: JominiGameProfile) =
        let globalLookupValidators =
            if profile.includeModifierValidators then
                [ validateUndefinedModifierTypes, "undefinedmodifiers"
                  validateDefinitionInjections, "definitioninjections"
                  validateConfiguredOnActionEventTypes, "configuredonactioneventtypes" ]
                @ commonValidationRules
            else
                commonValidationRules

        let embeddedSettings = StandardGameInit.resolveEmbedded setupSettings createEmbeddedSettings
        let validationSettings =
            StandardGameInit.mkValidationSettings [ validateIfWithNoEffect, "ifnoeffect" ] globalLookupValidators [] false
        let changeScope =
            Scopes.createJominiChangeScope
                profile.oneToOneScopes
                (Scopes.complexVarPrefixFun "variable:from:" "variable:")
        let locDataTypes = StandardGameInit.jominiLocDataTypes embeddedSettings

        StandardGameInit.createGameAndLang
            setupSettings
            embeddedSettings
            validationSettings
            JominiLookup
            profile.gameName
            profile.scriptFolders
            Compute.Jomini.computeJominiData
            Compute.Jomini.computeJominiDataUpdate
            profile.localisationService
            (createJominiLocalisationFunctions locDataTypes)
            true
            changeScope
            Scopes.defaultContext
            Scopes.noneContext
            profile.defaultLang
            profile.defaultLang
            profile.oneToOneScopesNames
            Hooks.loadConfigRulesHook
            Hooks.refreshConfigBeforeFirstTypesHook
            (Hooks.refreshConfigAfterFirstTypesHook true)
            (Hooks.refreshConfigAfterVarDefHook true)
            ".yml"
            profile.afterInit

open JominiGameFunctions

type JominiGame(setupSettings: GameSetupSettings<JominiLookup>, profile: JominiGameProfile) =
    inherit CWToolsGameBase<JominiComputedData, JominiLookup>(initGame setupSettings profile)
