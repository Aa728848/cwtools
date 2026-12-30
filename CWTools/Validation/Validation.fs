namespace CWTools.Validation

open System.Runtime.CompilerServices
open CWTools.Process
open FSharp.Collections.ParallelSeq
open CWTools.Common
open CWTools.Utilities.Position
open DotNet.Globbing
open CWTools.Games
open CWTools.Common.STLConstants
open System

module ScriptedVariableResolution =
    open System.Text.RegularExpressions

    let isArithmeticExpr (s: string) =
        not (isNull s)
        && s.Length >= 2
        && s.[0] = '@'
        && (s.[1] = '[' || (s.Length >= 3 && s.[1] = '\\' && s.[2] = '['))

    let private embeddedScriptedVariablePattern =
        Regex(@"@[A-Za-z0-9_.:-]+", RegexOptions.Compiled)

    let private isInlineableScriptedVariableValue (value: string) =
        value.IndexOfAny([| ' '; '\t'; '\r'; '\n'; '{'; '}'; '=' |]) < 0

    let resolveEmbeddedScriptedVariables (variableValues: Map<string, string>) (variable: string) =
        if String.IsNullOrEmpty variable || variable.Length <= 1 || variable.[0] <> '@' || isArithmeticExpr variable then
            variable
        else
            let replaceOnce (text: string) =
                let suffix = text.Substring(1)
                let mutable changed = false

                let replacedSuffix =
                    embeddedScriptedVariablePattern.Replace(
                        suffix,
                        MatchEvaluator(fun m ->
                            match variableValues |> Map.tryFind m.Value with
                            | Some value when isInlineableScriptedVariableValue value ->
                                changed <- true
                                value
                            | _ -> m.Value)
                    )

                "@" + replacedSuffix, changed

            let rec loop remaining text =
                if remaining <= 0 then
                    text
                else
                    let next, changed = replaceOnce text

                    if changed && next <> text then
                        loop (remaining - 1) next
                    else
                        next

            loop 8 variable

    let isKnownVariable (variables: Set<string>) (variableValues: Map<string, string>) (variable: string) =
        if variables.Contains variable then
            true
        else
            let resolved = resolveEmbeddedScriptedVariables variableValues variable
            resolved <> variable && variables.Contains resolved


type ErrorCode =
    { ID: string
      Severity: Severity
      Message: string }

type ErrorCodes =
    static member private Unused(errorCode) =
        { ID = errorCode
          Severity = Severity.Hint
          Message = "This error is retired" }

    static member MixedBlock =
        { ID = "CW002"
          Severity = Severity.Error
          Message = "This block has mixed key/values and values, it is probably a missing equals sign inside it." }

    static member MissingLocalisation =
        fun key language ->
            let lang =
                if language = Lang.STL STLLang.Default then
                    "Default (localisation_synced)"
                else
                    language.ToString()

            { ID = "CW100"
              Severity = Severity.Warning
              Message = sprintf "Localisation key %s is not defined for %s" key lang }

    static member UndefinedVariable =
        fun variable ->
            { ID = "CW101"
              Severity = Severity.Warning
              Message = sprintf "%s is not defined" variable }

    static member SameFileScriptedVariableArithmetic =
        fun variable dependency ->
            { ID = "CW278"
              Severity = Severity.Error
              Message =
                sprintf
                    "Scripted variable %s cannot use same-file scripted variable %s in an arithmetic expression; Stellaris does not evaluate this result. Move the dependency to another scripted_variables file or use a literal value."
                    variable
                    dependency }

    static member UndefinedTrigger =
        fun trigger ->
            { ID = "CW102"
              Severity = Severity.Error
              Message = sprintf "unknown trigger %s used." trigger }

    static member UndefinedEffect =
        fun effect ->
            { ID = "CW103"
              Severity = Severity.Error
              Message = sprintf "unknown effect %s used." effect }

    static member IncorrectTriggerScope =
        fun (trigger: string) (actual: string) (expected: string) ->
            { ID = "CW104"
              Severity = Severity.Error
              Message = sprintf "%s trigger used in incorrect scope. In %s but expected %s" trigger actual expected }

    static member IncorrectEffectScope =
        fun (trigger: string) (actual: string) (expected: string) ->
            { ID = "CW105"
              Severity = Severity.Error
              Message = sprintf "%s effect used in incorrect scope. In %s but expected %s" trigger actual expected }

    static member IncorrectScopeScope =
        fun (scope: string) (actual: string) (expected: string) ->
            { ID = "CW106"
              Severity = Severity.Error
              Message = sprintf "%s scope command used in incorrect scope. In %s but expected %s" scope actual expected }

    static member EventEveryTick =
        { ID = "CW107"
          Severity = Severity.Information
          Message =
            "This event might affect performance as it runs on every tick, consider adding 'is_triggered_only', 'fire_only_once' or 'mean_time_to_happen'" }

    static member ResearchLeaderArea =
        { ID = "CW108"
          Severity = Severity.Error
          Message = "This research_leader is missing required \"area\"" }

    static member ResearchLeaderTech =
        fun actual expected ->
            { ID = "CW109"
              Severity = Severity.Information
              Message = sprintf "This research_leader uses area %s but the technology uses area %s" actual expected }

    static member TechCatMissing =
        { ID = "CW110"
          Severity = Severity.Error
          Message = "No category found for this technology" }

    static member ButtonEffectMissing =
        fun effect ->
            { ID = "CW111"
              Severity = Severity.Error
              Message = sprintf "Button effect %s not found" effect }

    static member SpriteMissing =
        fun sprite ->
            { ID = "CW112"
              Severity = Severity.Error
              Message = sprintf "Sprite type %s not found" sprite }

    static member MissingFile =
        fun file ->
            { ID = "CW113"
              Severity = Severity.Error
              Message = sprintf "File %s not found, this is case sensitive" file }

    static member UndefinedStaticModifier =
        fun modifier ->
            { ID = "CW114"
              Severity = Severity.Error
              Message = sprintf "unknown static modifier %s used." modifier }

    static member IncorrectStaticModifierScope =
        fun (modifier: string) (actual: string) (expected: string) ->
            { ID = "CW115"
              Severity = Severity.Warning
              Message =
                sprintf
                    "%s static modifier possibly used in incorrect scope. In %s but expected %s. Please feedback verified usage"
                    modifier
                    actual
                    expected }

    static member IncorrectScopeAsLeaf =
        fun (scope: string) (leaf: string) ->
            { ID = "CW116"
              Severity = Severity.Error
              Message = sprintf "%s scope command used incorrectly, did you mean _%s = { %s }" scope scope leaf }

    static member UndefinedScriptVariable =
        fun (variable: string) ->
            { ID = "CW117"
              Severity = Severity.Error
              Message = sprintf "%s variable is never defined" variable }

    static member UndefinedModifier =
        fun (modifier: string) ->
            { ID = "CW118"
              Severity = Severity.Error
              Message = sprintf "unknown modifier %s used. Experimental, please report errors" modifier }

    static member IncorrectModifierScope =
        fun (modifier: string) (actual: string) (expected: string) ->
            { ID = "CW119"
              Severity = Severity.Error
              Message =
                sprintf
                    "%s modifier used in incorrect scope. In %s but expected %s. Experimental, please report errors"
                    modifier
                    actual
                    expected }

    static member PossiblePretrigger =
        fun (trigger: string) ->
            { ID = "CW120"
              Severity = Severity.Information
              Message = sprintf "Trigger %s can be made a pretrigger (see code action to fix)" trigger }

    static member EmptyIf =
        { ID = "CW121"
          Severity = Severity.Warning
          Message = "This 'if' trigger contains no effects" }

    static member LocalisationKeyInInline =
        fun key ->
            { ID = "CW122"
              Severity = Severity.Information
              Message =
                sprintf
                    "Localisation key %s should not be quoted when used inline, this can cause unexpected behaviour"
                    key }

    static member UnsavedEventTarget =
        fun (event: string) (targets: string) ->
            { ID = "CW220"
              Severity = Severity.Error
              Message =
                sprintf
                    "%s or an event it calls require the event target(s) %s but they are not set by this event or by all possible events leading here"
                    event
                    targets }

    static member MaybeUnsavedEventTarget =
        fun (event: string) (targets: string) ->
            { ID = "CW221"
              Severity = Severity.Warning
              Message =
                sprintf
                    "%s or an event it calls require the event target(s) %s but they may not always be set by this event or by all possible events leading here"
                    event
                    targets }

    static member UndefinedEvent =
        fun (event: string) ->
            { ID = "CW222"
              Severity = Severity.Warning
              Message = sprintf "The event id %s is not defined" event }

    static member IncorrectNotUsage =
        { ID = "CW223"
          Severity = Severity.Information
          Message = "Do not use NOT with multiple children, replace this with either NOR or NAND to avoid ambiguity" }

    static member RedundantBoolean =
        { ID = "CW224"
          Severity = Severity.Information
          Message = "This boolean operator is redundant" }

    static member UndefinedLocReference =
        fun (thisLoc: string) (otherLoc: string) language ->
            { ID = "CW225"
              Severity = Severity.Information
              Message =
                sprintf "Localisation key \"%s\" references \"%s\" which doesn't exist in %O" thisLoc otherLoc language }

    static member InvalidLocCommand =
        fun (thisLoc: string) (command: string) ->
            { ID = "CW226"
              Severity = Severity.Information
              Message = sprintf "Localisation key \"%s\" uses command \"%s\" which doesn't exist" thisLoc command }

    static member UnknownSectionTemplate =
        fun (name: string) ->
            { ID = "CW227"
              Severity = Severity.Error
              Message = sprintf "Section template %s can not be found" name }

    static member MissingSectionSlot =
        fun (section: string) (slot: string) ->
            { ID = "CW228"
              Severity = Severity.Error
              Message = sprintf "Section template %s does not have a slot %s" section slot }

    static member UnknownComponentTemplate =
        fun (name: string) ->
            { ID = "CW229"
              Severity = Severity.Error
              Message = sprintf "Component template %s can not be found" name }

    static member MismatchedComponentAndSlot =
        fun (slot: string) (slotsize: string) (template: string) (templatesize: string) ->
            { ID = "CW230"
              Severity = Severity.Warning
              Message =
                sprintf
                    "Component and slot do not match, slot %s has size %s and component %s has size %s"
                    slot
                    slotsize
                    template
                    templatesize }

    static member UnusedTech =
        fun (tech: string) ->
            { ID = "CW231"
              Severity = Severity.Warning
              Message = sprintf "Technology %s is not used" tech }

    static member UndefinedPDXMesh =
        fun (mesh: string) ->
            { ID = "CW232"
              Severity = Severity.Error
              Message = sprintf "Mesh %s is not defined" mesh }

    static member UndefinedSectionEntity =
        fun (entity: string) (culture: string) ->
            { ID = "CW233"
              Severity = Severity.Error
              Message = sprintf "Entity %s is not defined for culture %s" entity culture }

    static member UndefinedSectionEntityFallback =
        fun (entity: string) (fallback: string) (culture: string) ->
            { ID = "CW233"
              Severity = Severity.Error
              Message = sprintf "Entity %s is not defined for culture %s (nor is fallback %s)" entity culture fallback }

    static member UndefinedEntity =
        fun (entity: string) ->
            { ID = "CW233"
              Severity = Severity.Error
              Message = sprintf "Entity %s is not defined" entity }

    static member ReplaceMeLoc =
        fun (key: string) (language: Lang) ->
            let lang =
                if language = Lang.STL STLLang.Default then
                    "Default (localisation_synced)"
                else
                    language.ToString()

            { ID = "CW234"
              Severity = Severity.Information
              Message = sprintf "Localisation key %s is a placeholder for %s" key lang }

    static member ZeroModifier =
        fun (modif: string) ->
            { ID = "CW235"
              Severity = Severity.Warning
              Message = sprintf "Modifier %s has value 0. Modifiers are additive so likely doesn't do anything" modif }

    static member DeprecatedElse =
        { ID = "CW236"
          Severity = Severity.Warning
          Message = "Nested if/else in effects was deprecated with 2.1 and will be removed in a future release" }

    static member AmbiguousIfElse =
        { ID = "CW237"
          Severity = Severity.Information
          Message = "2.1 changed nested if = { if else } behaviour in effects. Check this still works as expected" }

    static member IfElseOrder =
        { ID = "CW238"
          Severity = Severity.Error
          Message = "An else/else_if is missing a preceding if" }

    static member UnusedType =
        fun (typeName: string) (referenceName: string) (severity: Severity) ->
            { ID = "CW239"
              Severity = severity
              Message = $"{referenceName} of type {typeName} is not used anywhere, but is expected to be" }

    static member ConfigRulesUnexpectedValue =
        fun message severity ->
            { ID = "CW240"
              Severity = severity
              Message = message }

    static member ConfigRulesUnexpectedProperty =
        fun message severity ->
            { ID = "CW241"
              Severity = severity
              Message = message }

    static member ConfigRulesWrongNumber =
        fun message severity ->
            { ID = "CW242"
              Severity = severity
              Message = message }

    static member ConfigRulesTargetWrongScope =
        fun scope expected target ->
            { ID = "CW243"
              Severity = Severity.Error
              Message = sprintf "Target \"%s\" has incorrect scope. Is %s but expect %s" target scope expected }

    static member ConfigRulesInvalidTarget =
        fun expected target ->
            { ID = "CW244"
              Severity = Severity.Error
              Message = sprintf "%s is not a target. Expected a target in scope(s) %s" target expected }

    static member ConfigRulesErrorInTarget =
        fun command scope expected ->
            { ID = "CW245"
              Severity = Severity.Error
              Message = sprintf "Error in target. Link %s was used in scope %s but expected %s" command scope expected }

    static member ConfigRulesUnsetVariable =
        fun var ->
            { ID = "CW246"
              Severity = Severity.Information
              Message = sprintf "The variable %s has not been set" var }

    static member ConfigRulesRuleWrongScope =
        fun scope (expected: string) actual ->
            { ID = "CW247"
              Severity = Severity.Error
              Message =
                sprintf "Trigger/Effect/Modifier %s used in wrong scope. In %s but expect %s" actual scope expected }

    static member ConfigRulesInvalidScopeCommand =
        fun command ->
            { ID = "CW248"
              Severity = Severity.Error
              Message = sprintf "Invalid scope command %s" command }

    static member ConfigRulesExpectedVariableValue =
        { ID = "CW249"
          Severity = Severity.Information
          Message = "Expecting a variable or number" }

    static member PlanetKillerMissing =
        fun message ->
            { ID = "CW250"
              Severity = Severity.Error
              Message = message }

    static member UnnecessaryBoolean =
        fun logicOperator ->
            { ID = "CW251"
              Severity = Severity.Warning
              Message = sprintf "This %s is unnecessary" logicOperator }

    static member UndefinedFlag = ErrorCodes.Unused "CW252"

    static member DeprecatedSetName =
        { ID = "CW253"
          Severity = Severity.Information
          Message = "Consider using \"set_name\" instead for consistency" }

    static member WrongEncoding =
        { ID = "CW254"
          Severity = Severity.Error
          Message = "Localisation files must be UTF-8 BOM, this file is not" }

    static member MissingLocFileLang =
        { ID = "CW255"
          Severity = Severity.Warning
          Message = "Localisation file name should contain (and ideally end with) \"l_language.yml\"" }

    static member MissingLocFileLangHeader =
        { ID = "CW256"
          Severity = Severity.Error
          Message = "Localisation file should start with \"l_language:\" on the first line (or a comment)" }

    static member LocFileLangMismatch =
        fun (name: STLLang) (header: STLLang) ->
            { ID = "CW257"
              Severity = Severity.Error
              Message =
                sprintf "Localisation file's name has language %A doesn't match the header language %A" name header }

    static member LocFileLangWrongPlace =
        { ID = "CW258"
          Severity = Severity.Information
          Message = "Localisation file name should end with \"l_language.yml\"" }

    static member RecursiveLocRef =
        { ID = "CW259"
          Severity = Severity.Error
          Message = "This localisation string refers to itself" }

    static member LocCommandWrongScope =
        fun command expected actual ->
            { ID = "CW260"
              Severity = Severity.Error
              Message = sprintf "Loc command %s used in wrong scope. In %s but expected %s" command actual expected }

    static member DuplicateTypeDef =
        fun typename actualtype ->
            { ID = "CW261"
              Severity = Severity.Error
              Message = sprintf "Key %s of type %s is defined multiple times" actualtype typename }

    static member ConfigRulesUnexpectedPropertyNode =
        fun message severity ->
            { ID = "CW262"
              Severity = severity
              Message = message }

    static member ConfigRulesUnexpectedPropertyLeaf =
        fun message severity ->
            { ID = "CW263"
              Severity = severity
              Message = message }

    static member ConfigRulesUnexpectedPropertyLeafValue =
        fun message severity ->
            { ID = "CW264"
              Severity = severity
              Message = message }

    static member ConfigRulesUnexpectedPropertyValueClause =
        fun message severity ->
            { ID = "CW265"
              Severity = severity
              Message = message }

    static member LocCommandNotInDataType =
        fun key command datatype confident ->
            let sev = if confident then Severity.Error else Severity.Warning

            let message =
                sprintf "Localisation key %s uses command %s which does not exist in data type %s." key command datatype

            let message =
                if confident then
                    message
                else
                    sprintf "%s (guessed data type)" message

            { ID = "CW266"
              Severity = sev
              Message = message }

    static member ConfigRulesUnexpectedAliasKeyValue =
        fun key expected severity ->
            { ID = "CW267"
              Severity = severity
              Message = sprintf "Expected a %s value, got %s" key expected }

    static member LocMissingQuote =
        fun key ->
            { ID = "CW268"
              Severity = Severity.Warning
              Message = sprintf "Localisation key %s doesn't start and end with double quotes" key }

    static member OptimisationMergeList =
        fun inner target ->
            { ID = "CW269"
              Severity = Severity.Hint
              Message = sprintf "Optimise by merging this with %s by using %s" inner target }

    static member ConfigRulesVariableTooSmall =
        { ID = "CW270"
          Severity = Severity.Warning
          Message = "Value too small, only 3 decimal places are supported in this context" }

    static member ConfigRulesVariableIntOnly =
        { ID = "CW271"
          Severity = Severity.Warning
          Message = "Expected an integer" }

    static member FromRulesCustomError =
        fun error severity ->
            { ID = "CW272"
              Severity = severity
              Message = error }

    static member UndefinedModifierTypeForModifier =
        fun modifierType ->
            { ID = "CW273"
              Severity = Severity.Warning
              Message = sprintf "Modifier type %s is not defined but is used" modifierType }

    static member InlineScriptResultsInError =
        fun severity ->
            { ID = "CW274"
              Severity = severity
              Message = "This usage of inline_script results in an error, see related" }

    static member TopLevelInlineScriptUnsupported =
        fun (folder: string) ->
            { ID = "CW292"
              Severity = Severity.Error
              Message =
                sprintf
                    "Top-level inline_script is not supported in '%s' (Stellaris 4.6 loader does not handle inline_script at root scope); place the outer definition block in this file and use inline_script inside it"
                    folder }

    static member InlineScriptInsideStringListUnsupported =
        fun (field: string) ->
            { ID = "CW293"
              Severity = Severity.Error
              Message =
                sprintf
                    "inline_script is not supported inside string list '%s' (Stellaris 4.6 ReadUniform<CString>/list loop treats it as a literal ID instead of expanding); move inline_script outside to replace the whole '%s = { ... }' block"
                    field
                    field }

    static member QuotedInlineArithmetic =
        fun (value: string) ->
            { ID = "CW294"
              Severity = Severity.Error
              Message =
                sprintf
                    "Quoted inline arithmetic expression '\"%s\"' is never evaluated (Stellaris 4.6 ParseAdvancedStatementWithVariables skips quoted tokens with isQuoted=1); remove the surrounding quotes"
                    value }

    static member QuotedScriptedVarRef =
        fun (value: string) ->
            { ID = "CW294"
              Severity = Severity.Error
              Message =
                sprintf
                    "Quoted scripted variable reference '\"%s\"' is treated as a literal string (Stellaris 4.6 ParseAdvancedStatementWithVariables skips quoted tokens with isQuoted=1); remove the surrounding quotes"
                    value }

    static member QuotedNumericScriptedVar =
        fun (name: string) (value: string) ->
            { ID = "CW294"
              Severity = Severity.Error
              Message =
                sprintf
                    "Scripted variable '%s' has a quoted numeric value '\"%s\"' (Stellaris 4.6 RegisterVariableInList stores it as string token 0xf instead of number 0xc, breaking @[ ... ] arithmetic); remove the surrounding quotes"
                    name
                    value }

    static member QuotedScriptValuePipeArg =
        fun (value: string) ->
            { ID = "CW294"
              Severity = Severity.Error
              Message =
                sprintf
                    "Quoted parameter value '%s' inside script_value pipe syntax is not stripped by Stellaris 4.6 ReadTriggerModifierOrScriptValue (quotes remain literally in the expanded template); remove the inner quotes"
                    value }

    static member RedundantQuotedParameter =
        fun (value: string) ->
            { ID = "CW295"
              Severity = Severity.Information
              Message =
                sprintf
                    "Quotes around template parameter '\"%s\"' are unnecessary in this context (Stellaris 4.6 strips outer quotes from caller arguments and expands text directly; quotes can break @var/@[ ... ], numeric token 0xc checks, or multi-value arguments); keep quotes only for spaced text, empty values, or literal '@' strings"
                    value }

    static member ScriptedRecursionDepthExceeded =
        fun (kind: string) (name: string) (depth: int) (limit: int) (engineFn: string) (chain: string) ->
            { ID = "CW296"
              Severity = Severity.Error
              Message =
                sprintf
                    "%s '%s' has nesting depth %d, exceeding the Stellaris 4.6 %s limit of %d (%s); flatten the call chain or move stateless reuse into inline_script"
                    kind
                    name
                    depth
                    engineFn
                    limit
                    chain }

    static member ScriptedRecursionCycle =
        fun (kind: string) (name: string) (engineFn: string) (chain: string) ->
            { ID = "CW296"
              Severity = Severity.Error
              Message =
                sprintf
                    "%s '%s' contains a recursive cycle (%s), which cannot finish %s initialization; break the cycle"
                    kind
                    name
                    chain
                    engineFn }

    static member InlineScriptNonGlobalVariable =
        fun (variable: string) (definedIn: string) ->
            { ID = "CW297"
              Severity = Severity.Error
              Message =
                sprintf
                    "Inline script references non-global scripted variable '%s' defined in '%s' (Stellaris 4.6 CreateInlineScriptReader creates an isolated CReader that does not inherit parent or caller local @variables); move '%s' to common/scripted_variables/ or pass it via an inline_script parameter"
                    variable
                    definedIn
                    variable }

    static member LocInvalidChars =
        fun key ->
            { ID = "CW275"
              Severity = Severity.Warning
              Message = $"Localisation key %s{key} contains unexpected characters, and may not render correctly" }

    static member ConfigRulesUnknownTypeKey =
        fun message severity ->
            { ID = "CW276"
              Severity = severity
              Message = message }

    static member ObsoleteTypeKey =
        fun message severity ->
            { ID = "CW277"
              Severity = severity
              Message = message }

    static member HotContextCost (command: string) (cost: string) (context: string) =
        { ID = "CW279"
          Severity = Severity.Information
          Message =
            sprintf
                "'%s' has %s engine cost and this block (%s) is evaluated frequently; consider a cheaper alternative or moving the check to a lower-frequency context"
                command
                cost
                context }

    static member MtthWithModifier =
        { ID = "CW280"
          Severity = Severity.Information
          Message =
            "Events whose mean_time_to_happen has modifier blocks evaluate the whole trigger before the dice roll; consider is_triggered_only plus a periodic on_action pulse instead" }

    static member DynamicNameDigitSuffix (name: string) =
        { ID = "CW281"
          Severity = Severity.Warning
          Message =
            sprintf
                "Dynamic name '%s' ends with a digit; dynamic flag/event-target/variable names are 'base + decimal ID' with no separator, so trailing digits can collide (a1@23 vs a12@3)"
                name }

    static member PopJobSyncEffectInLoop (effect: string) (loopType: string) =
        { ID = "CW282"
          Severity = Severity.Information
          Message =
            sprintf
                "Effect '%s' synchronously re-runs planet pop job assignments (EnsurePopJobsAreUpToDate); calling it inside a loop (%s) causes severe lag"
                effect
                loopType }

    static member CreateCountryInLoop (loopType: string) (isSevere: bool) =
        { ID = "CW283"
          Severity = if isSevere then Severity.Warning else Severity.Information
          Message =
            sprintf
                "create_country is the heaviest engine effect (synchronously contacts all countries and updates database arrays); calling it inside a loop (%s) causes severe freezing"
                loopType }

    static member NestedScopeIteration (innerIter: string) (outerIter: string) (scopeHop: string) =
        { ID = "CW284"
          Severity = Severity.Information
          Message =
            sprintf
                "Nested iteration over owned container '%s' inside '%s' via '%s' creates O(N^2) scaling; consider filtering or caching to an event target first"
                innerIter
                outerIter
                scopeHop }

    static member ZeroFactorInWeightModifier =
        { ID = "CW285"
          Severity = Severity.Information
          Message =
            "Setting factor = 0 inside a weight modifier does not early-exit; subsequent modifiers are still fully evaluated. Move hard exclusions to potential/allow/limit blocks instead" }

    static member CrossScopeVariableInLoop (varExpr: string) (loopType: string) =
        { ID = "CW286"
          Severity = Severity.Information
          Message =
            sprintf
                "Cross-scope variable read '%s' inside a loop (%s) triggers a deep copy of the event scope on each iteration. Cache the variable outside the loop first"
                varExpr
                loopType }

    static member DuplicateScopeChaining (chain: string) (count: int) =
        { ID = "CW287"
          Severity = Severity.Information
          Message =
            sprintf
                "Duplicate chained scope transition '%s' (appears %d times in the same block); consolidate into a single nested block to avoid repeated scope frame construction"
                chain
                count }

    static member UnsafeScopeSwitchInHotContext (scopeSwitch: string) (context: string) =
        { ID = "CW288"
          Severity = Severity.Information
          Message =
            sprintf
                "Scope switch '%s' in hot context (%s) does not use the '?' safe-navigation operator; if the target is invalid, the engine serializes the entire scope into error logs on every tick"
                scopeSwitch
                context }

    static member InlineScriptHighUsage (path: string) (count: int) =
        { ID = "CW289"
          Severity = Severity.Information
          Message =
            sprintf
                "Inline script '%s' is invoked %d times; each call point duplicates and re-parses the AST. Consider parameterized scripted_trigger/effect or reducing unique argument expansions"
                path
                count }

    static member RulesError =
        fun error severity ->
            { ID = "CW998"
              Severity = severity
              Message = error }

    static member CustomError =
        fun error severity ->
            { ID = "CW999"
              Severity = severity
              Message = error }

[<CustomEquality; NoComparison; Struct; IsReadOnly>]
type ValidationResult =
    | OK
    | Invalid of Guid * CWError list

    member x.Equals(y: ValidationResult) =
        match x, y with
        | OK, OK -> true
        | Invalid(g1, e1), Invalid(g2, e2) -> g1 = g2
        | _ -> false

    override x.Equals(y: obj) =
        match y with
        | :? ValidationResult as vr -> x.Equals vr
        | _ -> false

    override x.GetHashCode() =
        match x with
        | OK -> 0
        | Invalid(id, _) -> id.GetHashCode()

[<Sealed>]
type EntitySet<'T when 'T :> ComputedData>(entities: struct (Entity * Lazy<'T>) seq) =
    static do GlobOptions.Default.Evaluation.CaseInsensitive <- true

    let _entities = lazy (entities |> List.ofSeq)
    let force () = _entities.Value

    let _allEffects =
        lazy
            (let acc = ResizeArray<Node>()
             for struct (_, d) in force () do
                 match d.Force().EffectBlocks with
                 | Some xs -> acc.AddRange(xs)
                 | None -> ()
             List.ofSeq acc)

    let _allTriggers =
        lazy
            (let acc = ResizeArray<Node>()
             for struct (_, d) in force () do
                 match d.Force().TriggerBlocks with
                 | Some xs -> acc.AddRange(xs)
                 | None -> ()
             List.ofSeq acc)

    member _.GlobMatch(pattern: string) =
        let glob = Glob.Parse(pattern)

        force ()
        |> List.choose (fun struct (es, _) -> if glob.IsMatch(es.filepath) then Some es.entity else None)

    member this.GlobMatchChildren(pattern: string) =
        this.GlobMatch(pattern) |> List.map (fun e -> e.Children) |> List.collect id

    member _.AllOfType(entityType: EntityType) =
        force ()
        |> List.choose (fun struct (es, d) ->
            if es.entityType = entityType then
                Some(es.entity, d)
            else
                None)

    member this.AllOfTypeChildren(entityType: EntityType) =
        this.AllOfType(entityType)
        |> List.map (fun (e, d) -> e.Children)
        |> List.collect id

    member _.All = force () |> List.map (fun struct (es, _) -> es.entity)
    member _.AllWithData = force () |> List.map (fun struct (es, d) -> es.entity, d)

    member _.AllEffects = _allEffects.Value

    member _.AllTriggers = _allTriggers.Value

    member _.AddOrGetCached id generator =
        force ()
        |> List.collect (fun struct (e, d) ->
            let data = d.Force()

            match data.Cache |> Map.tryFind id with
            | Some v -> v
            | None ->
                let v = generator e in
                data.Cache <- Map.add id v data.Cache
                v)


    member _.Raw = force ()

type STLEntitySet = EntitySet<STLComputedData>
type EU4EntitySet = EntitySet<EU4ComputedData>
type VIC2EntitySet = EntitySet<VIC2ComputedData>
type StructureValidator<'T when 'T :> ComputedData> = EntitySet<'T> -> EntitySet<'T> -> ValidationResult
type LocalStructureValidator<'T when 'T :> ComputedData> = EntitySet<'T> -> ValidationResult
type STLStructureValidator = StructureValidator<STLComputedData>
type EU4StructureValidator = StructureValidator<EU4ComputedData>
type VIC2StructureValidator = StructureValidator<VIC2ComputedData>
type FileValidator<'T when 'T :> ComputedData> = IResourceAPI<'T> -> EntitySet<'T> -> ValidationResult
type STLFileValidator = FileValidator<STLComputedData>
type LookupValidator<'T when 'T :> ComputedData> = Lookup -> StructureValidator<'T>
type LocalLookupValidator<'T when 'T :> ComputedData> = Lookup -> LocalStructureValidator<'T>

type LocalisationValidator<'T when 'T :> ComputedData> =
    (Lang * Set<string>) array -> EntitySet<'T> -> ValidationResult

module ValidationCore =

    let private forbiddenWorkspaceEntitySet<'T when 'T :> ComputedData> () =
        let entities =
            Seq.delay (fun () ->
                invalidOp
                    "A validator registered for local validation attempted to enumerate the workspace entity set. Register it in the global validation domain instead.")

        EntitySet<'T>(entities)

    /// Adapts a legacy two-set validator after auditing it for local use. The
    /// workspace view deliberately fails on first access so future changes cannot
    /// silently reintroduce a full workspace enumeration on the editor path.
    let toLocalStructureValidator (validator: StructureValidator<'T>) : LocalStructureValidator<'T> =
        fun changedEntities -> validator (forbiddenWorkspaceEntitySet<'T> ()) changedEntities

    let toLocalStructureValidators
        (validators: (StructureValidator<'T> * string) list)
        : (LocalStructureValidator<'T> * string) list =
        validators |> List.map (fun (validator, name) -> toLocalStructureValidator validator, name)

    let toLocalLookupValidator (validator: LookupValidator<'T>) : LocalLookupValidator<'T> =
        fun lookup changedEntities ->
            validator lookup (forbiddenWorkspaceEntitySet<'T> ()) changedEntities

    let toLocalLookupValidators
        (validators: (LookupValidator<'T> * string) list)
        : (LocalLookupValidator<'T> * string) list =
        validators |> List.map (fun (validator, name) -> toLocalLookupValidator validator, name)


    let inline invData (code: ErrorCode) (l: IKeyPos) (data: option<string>) =
        let pos = l.Position
        let key = l.Key

        { code = code.ID
          severity = code.Severity
          range = pos
          keyLength = key.Length
          message = code.Message
          data = data
          relatedErrors = None }
    // code.ID, code.Severity, pos, key.Length, code.Message, data, None

    let inline inv (code: ErrorCode) l = invData code l None

    let invLeafValue (code: ErrorCode) (lv: LeafValue) (data: option<string>) =
        let pos = lv.Position
        let value = lv.Value.ToString()

        { code = code.ID
          severity = code.Severity
          range = pos
          keyLength = value.Length
          message = code.Message
          data = data
          relatedErrors = None }
    // code.ID, code.Severity, pos, value.Length, code.Message, data, None

    let invManual (code: ErrorCode) (pos: range) (key: string) (data: string option) =
        { code = code.ID
          severity = code.Severity
          range = pos
          keyLength = key.Length
          message = code.Message
          data = data
          relatedErrors = None }
    // code.ID, code.Severity, pos, key.Length, code.Message, data, None

    let inline invCustom l =
        invData (ErrorCodes.CustomError "default error" Severity.Error) l None
    // let inline inv (sev : Severity) (l : ^a) (s : string) =
    //     let pos = (^a : (member Position : CWTools.Parser.Position) l)
    //     let key = (^a : (member Key : string) l)
    //     sev, pos, key.Length, s

    [<AbstractClass; Sealed>]
    type internal FastInvalidId() =
        static let mutable nextThreadTag = 0L

        [<System.ThreadStatic; DefaultValue>]
        static val mutable private threadTag: int64

        [<System.ThreadStatic; DefaultValue>]
        static val mutable private localSeq: int64

        static member Next() : Guid =
            let mutable tag = FastInvalidId.threadTag
            if tag = 0L then
                tag <- System.Threading.Interlocked.Increment(&nextThreadTag)
                FastInvalidId.threadTag <- tag
            let seqNum = FastInvalidId.localSeq + 1L
            FastInvalidId.localSeq <- seqNum
            Guid(
                int seqNum,
                int16 (seqNum >>> 32),
                int16 (seqNum >>> 48),
                byte tag,
                byte (tag >>> 8),
                byte (tag >>> 16),
                byte (tag >>> 24),
                byte (tag >>> 32),
                byte (tag >>> 40),
                byte (tag >>> 48),
                byte (tag >>> 56)
            )

    let internal nextInvalidId () = FastInvalidId.Next()

    let (<&>) f1 f2 x =
        match f1 x, f2 x with
        | OK, OK -> OK
        | Invalid(_, e1), Invalid(_, e2) -> Invalid(nextInvalidId (), (e1 @ e2))
        | Invalid(g, e), OK
        | OK, Invalid(g, e) -> Invalid(g, e)

    let (<&&>) f1 f2 =
        match f1, f2 with
        | OK, OK -> OK
        | Invalid(_, e1), Invalid(_, e2) -> Invalid(nextInvalidId (), (e1 @ e2))
        | Invalid(g, e), OK
        | OK, Invalid(g, e) -> Invalid(g, e)

    let (<&&&>) e f =
        match f with
        | OK -> Invalid(nextInvalidId (), [ e ])
        | Invalid(_, es) -> Invalid(nextInvalidId (), e :: es)

    let (<&?&>) f1 f2 =
        match f1, f2 with
        | OK, OK -> OK
        | Invalid(_, e1), Invalid(_, e2) -> Invalid(nextInvalidId (), (e1 @ e2))
        | Invalid(_, e), OK -> OK
        | OK, Invalid(_, e) -> OK


    let (<&%&>) f1 f2 =
        match f1, f2 with
        | OK, OK -> OK
        | Invalid(g, e1), _ -> Invalid(g, e1)
        | OK, Invalid(g, e2) -> Invalid(g, e2)

    let mergeValidationErrors (errorcode: string) =
        fun es ->
            match es |> List.tryFind (fun error -> error.code = "CW272") with
            | Some error -> error
            | None ->
                match es with
                | [] -> failwith "mergeValidationErrors somehow got an empty error list"
                | head :: tail ->
                    let all = head :: tail
                    let messages = all |> List.map _.message |> List.distinct
                    let related =
                        all
                        |> List.collect (fun error -> error.relatedErrors |> Option.defaultValue [])
                        |> List.distinctBy (fun related -> related.message, related.location)

                    { head with
                        severity = all |> List.map _.severity |> List.max
                        message = String.concat "\nor\n" messages
                        relatedErrors = if related.IsEmpty then None else Some related }

    let private combineValidationResults (results: seq<ValidationResult>) =
        let mutable collected: ResizeArray<CWError> | null = null
        let mutable firstInvalid = OK

        for r in results do
            match r with
            | OK -> ()
            | Invalid(_, []) -> ()
            | Invalid(_, errs) as inv ->
                if isNull collected then
                    match firstInvalid with
                    | OK -> firstInvalid <- inv
                    | Invalid(_, prev) ->
                        let list = ResizeArray<CWError>(prev.Length + errs.Length)
                        list.AddRange(prev)
                        list.AddRange(errs)
                        collected <- list
                else
                    collected.AddRange(errs)

        if not (isNull collected) then
            Invalid(nextInvalidId (), List.ofSeq collected)
        else
            firstInvalid

    // Parallelising something this small makes it slower!
    let (<&!!&>) es f = es |> PSeq.map f |> combineValidationResults
    let (<&!&>) es f = es |> Seq.map f |> combineValidationResults
    let applyToAll es f e = es |> Seq.fold f e

    let (<&??&>) es f = es |> Seq.map f |> Seq.reduce (<&?&>)

    let inline checkNonNull argName arg =
        match box arg with
        | null -> nullArg argName
        | _ -> ()

    let takeWhileOne predicate (source: seq<_>) =
        checkNonNull "source" source

        seq {
            use e = source.GetEnumerator()
            let latest = ref Unchecked.defaultof<_>

            if e.MoveNext() then
                latest := e.Current
                yield !latest

                while e.MoveNext()
                      && (let x = predicate !latest in
                          latest := e.Current
                          x) do
                    yield !latest
            else
                ()
        }

    let merger original news =
        match original, news with
        | _, Invalid(_, []) -> None
        | _, Invalid(_, [ res ]) -> Some res
        | Invalid(_, []), Invalid(_, es)
        | OK, Invalid(_, es) -> Some(mergeValidationErrors "CW240" es)
        | Invalid(_, head :: _), Invalid(_, es) ->
            let t = List.takeWhile ((<>) head) es

            match t with
            | [] -> None
            | [ res ] -> Some res
            | _ -> Some(mergeValidationErrors "CW240" t)
        | _, OK -> None

    let isSameObject = LanguagePrimitives.PhysicalEquality


    let inline lazyErrorMerge rs f ([<InlineIfLambda>] defValue) (errors: ValidationResult) merge =
        let mutable foundOK = false
        let mutable any = false
        let mutable res = errors
        use e = (rs: seq<_>).GetEnumerator()

        while not foundOK && e.MoveNext() do
            let x = f e.Current res

            if x.Equals res then
                foundOK <- true
                res <- x
            else
                any <- true
                res <- x

        match foundOK, any, merge with
        | true, _, _ -> errors
        | _, false, _ -> defValue ()
        | _, true, true ->
            (merger errors res)
            |> Option.map (fun e -> e <&&&> errors)
            |> Option.defaultValue errors
        | _, true, false -> res
// if foundOK then errors else (if any then state else defValue())
// let t = es |> Seq.map f  |> takeWhileOne (fun e -> e |> function |OK -> false |Invalid er -> true) |> List.ofSeq
// t |> Seq.tryHead |> Option.map (fun s -> Seq.fold (<&?&>) s t) |> Option.defaultValue (defValue())
// let inline lazyErrorMerge es f defValue merge =
//     let t = es |> Seq.map f  |> takeWhileOne (fun e -> e |> function |OK -> false |Invalid er -> true) |> List.ofSeq
//     t |> Seq.tryHead |> Option.map (fun s -> Seq.fold (<&?&>) s t |>  (fun f -> if merge then mergeValidationErrors "CW240" f else f )) |> Option.defaultValue (defValue())
//     // if t |> Seq.cache |> Seq.isEmpty then defValue() else Seq.reduce (<&?&>) t |> (fun f -> if merge then mergeValidationErrors "CW240" f else f )
