module ContractTests

open TestHelpers

open System
open System.IO
open System.Reflection
open CWTools.Common.STLConstants
open CWTools.Games
open CWTools.Games.Stellaris
open CWTools.Parser
open CWTools.Parser.CKPrinter
open CWTools.Parser.DocsParser
open CWTools.Utilities
open CWTools.Utilities.Position
open CWTools.Utilities.Utils
open CWTools
open CWTools.Validation
open Expecto
open Expecto.Logging
open Expecto.Logging.Message
open CWTools.Common
open CWTools.Process
open CWTools.Process.Localisation
open CWTools.Process.ProcessCore
open CWTools.Games.Files
open System.Threading
open System.Globalization
open System.Text
open FParsec
open LogCaptureTest
open MBrace.FsPickler



[<Tests>]
let crossGameIncrementalCapabilityTests =
    test "all game adapters expose cross-game incremental capabilities" {
        let adapters =
            [ typeof<CWTools.Games.Stellaris.STLGame>
              typeof<CWTools.Games.HOI4.HOI4Game>
              typeof<CWTools.Games.EU4.EU4Game>
              typeof<CWTools.Games.EU5.EU5Game>
              typeof<CWTools.Games.CK2.CK2Game>
              typeof<CWTools.Games.CK3.CK3Game>
              typeof<CWTools.Games.IR.IRGame>
              typeof<CWTools.Games.VIC2.VIC2Game>
              typeof<CWTools.Games.VIC3.VIC3Game>
              typeof<CWTools.Games.Custom.CustomGame> ]

        for adapter in adapters do
            Expect.isTrue
                (typeof<IIncrementalTypeIndex>.IsAssignableFrom adapter)
                $"{adapter.Name} must expose staged type-index refresh"
            Expect.isTrue
                (typeof<IIncrementalLocalisation>.IsAssignableFrom adapter)
                $"{adapter.Name} must expose incremental localisation refresh and deletion"
            Expect.isTrue
                (typeof<ISemanticDeltaProvider>.IsAssignableFrom adapter)
                $"{adapter.Name} must expose a semantic contribution signature"
    }

[<Tests>]
let carrierScopeContractTests =
    let makeCarrierEntity logicalpath text =
        match CKParser.parseString text logicalpath with
        | Success(statements, _, _) ->
            let node = STLProcess.shipProcess.ProcessNode () "root" (mkZeroFile logicalpath) statements
            { filepath = logicalpath
              logicalpath = logicalpath
              rawEntity = node
              entity = node
              validate = true
              entityType = EntityType.Other
              overwrite = Overwrite.No }
        | Failure(error, _, _) -> failwith error

    testList
        "carrier scope contracts"
        [ test "carrier inherits contracts supported by either planet or ship" {
              let planet = Scope(10uy)
              let ship = Scope(11uy)
              let carrier = Scope(12uy)
              let country = Scope(13uy)
              let normalize = STLGameFunctions.normalizeCarrierScopeSet planet ship carrier

              Expect.sequenceEqual
                  (normalize [ planet; ship; country ])
                  [ planet; ship; country; carrier ]
                  "shared planet/ship contracts should accept carrier"

              Expect.sequenceEqual
                  (normalize [ planet; carrier; country ])
                  [ planet; country; carrier ]
                  "planet contracts should accept the Carrier union"

              Expect.sequenceEqual
                  (normalize [ ship; carrier; country ])
                  [ ship; country; carrier ]
                  "ship contracts should accept the Carrier union" }

          test "carrier invalidation classifies semantic contributors" {
              Expect.isFalse
                  (ResourceManagerEager.isCarrierRelevantPath "common/buildings/example.txt")
                  "ordinary definition files should keep the current Carrier snapshot"
              Expect.isTrue
                  (ResourceManagerEager.isCarrierRelevantPath "common/on_actions/example.txt")
                  "on_action changes can alter Carrier event callers"
              Expect.isTrue
                  (ResourceManagerEager.isCarrierRelevantPath "events/example.txt")
                  "root-level event paths must be classified without a leading slash"
              Expect.isTrue
                  (ResourceManagerEager.isCarrierRelevantNodeKey "country_event")
                  "event calls and definitions contribute to Carrier propagation"
              Expect.isTrue
                  (ResourceManagerEager.isCarrierRelevantNodeKey "start_situation")
                  "situation target propagation contributes to Carrier inference"
              Expect.isFalse
                  (ResourceManagerEager.isCarrierRelevantNodeKey "planet_modifier")
                  "unrelated keys should not advance the Carrier epoch" }

          test "carrier contribution fingerprint ignores formatting but tracks semantics" {
              let baseline =
                  makeCarrierEntity "events/test.txt" "country_event = { id = test.1 }"
              let commentOnly =
                  makeCarrierEntity "events/test.txt" "# formatting\ncountry_event = { id = test.1 }"
              let changed =
                  makeCarrierEntity "events/test.txt" "country_event = { id = test.2 }"

              Expect.equal
                  (CarrierContribution.semanticFingerprint baseline)
                  (CarrierContribution.semanticFingerprint commentOnly)
                  "comments and positions must not invalidate the Carrier snapshot"
              Expect.notEqual
                  (CarrierContribution.semanticFingerprint baseline)
                  (CarrierContribution.semanticFingerprint changed)
                  "event identity changes must invalidate the Carrier snapshot" }

          test "carrier scheduler keeps only the newest A-B-C request" {
              let scheduled = System.Collections.Generic.Queue<unit -> unit>()
              let mutable captured = "A"
              let builds = ResizeArray<string>()
              let gate =
                  STLGameFunctions.CarrierSnapshotBuildGate<string, string, string>(
                      (fun () -> struct (builds.Count, [| captured |])),
                      (fun _ key _ entities cancellationToken ->
                          cancellationToken.ThrowIfCancellationRequested()
                          let result = $"%s{key}:%s{entities[0]}"
                          builds.Add result
                          result),
                      schedule = scheduled.Enqueue)

              let a = gate.Request "A"
              captured <- "B"
              let b = gate.Request "B"
              captured <- "C"
              let c = gate.Request "C"

              Expect.equal scheduled.Count 1 "only A may occupy the scheduler"
              Expect.isTrue b.retry.Value.IsCompleted "C must release the superseded B retry"
              Expect.isFalse c.retry.Value.IsCompleted "C waits for the active A owner to exit"
              scheduled.Dequeue() ()
              Expect.isTrue a.task.Value.IsCanceled "A is cancelled when B supersedes it"
              Expect.isTrue c.retry.Value.IsCompleted "A exit releases the newest C retry"

              let cBuild = gate.Request "C"
              Expect.equal scheduled.Count 1 "the newest request starts exactly once"
              scheduled.Dequeue() ()
              Expect.equal cBuild.task.Value.Result "C:C" "C captures the newest entity view"
              let published = gate.Request "C"
              Expect.equal published.exact (Some "C:C") "only C is published"
              Expect.sequenceEqual builds [ "C:C" ] "neither stale A nor superseded B may build"
              (gate :> IDisposable).Dispose() }

          test "carrier scheduler coalesces same-key callers" {
              let scheduled = System.Collections.Generic.Queue<unit -> unit>()
              let mutable captures = 0
              let gate =
                  STLGameFunctions.CarrierSnapshotBuildGate<int, int, int>(
                      (fun () ->
                          captures <- captures + 1
                          struct (captures, [| captures |])),
                      (fun _ key _ entities _ -> key + entities[0]),
                      schedule = scheduled.Enqueue)

              let first = gate.Request 10
              let second = gate.Request 10
              Expect.equal captures 1 "same-key callers share one captured entity view"
              Expect.equal scheduled.Count 1 "same-key callers schedule one worker"
              Expect.isTrue
                  (obj.ReferenceEquals(first.task.Value, second.task.Value))
                  "same-key callers observe the same completion task"
              scheduled.Dequeue() ()
              Expect.equal first.task.Value.Result 11 "the shared build completes normally"
              Expect.equal (gate.Request 10).exact (Some 11) "the shared result is published once"
              (gate :> IDisposable).Dispose() }

          test "carrier invalidation is a publication barrier" {
              use started = new ManualResetEventSlim(false)
              use release = new ManualResetEventSlim(false)
              let mutable result = "old"
              let gate =
                  STLGameFunctions.CarrierSnapshotBuildGate<int, unit, string>(
                      (fun () -> struct (0, [| () |])),
                      (fun _ _ _ _ _ ->
                          started.Set()
                          release.Wait()
                          result),
                      schedule = (fun work -> System.Threading.Tasks.Task.Run(Action work) |> ignore))

              let stale = gate.Request 1
              Expect.isTrue (started.Wait(TimeSpan.FromSeconds 2.0)) "the stale build must start"
              gate.Invalidate()
              release.Set()
              Expect.throwsT<AggregateException>
                  (fun () -> stale.task.Value.Wait())
                  "the invalidated worker completes as cancelled"
              result <- "new"
              let afterBarrier = gate.Request 1
              Expect.isNone afterBarrier.exact "invalidation must bar publication of the old result"
              Expect.equal afterBarrier.task.Value.Result "new" "the next generation builds afresh"
              Expect.equal (gate.Request 1).exact (Some "new") "only the new generation is published"
              (gate :> IDisposable).Dispose() }

          test "carrier shutdown cancels and joins an active build" {
              use started = new ManualResetEventSlim(false)
              let gate =
                  STLGameFunctions.CarrierSnapshotBuildGate<int, unit, int>(
                      (fun () -> struct (0, [| () |])),
                      (fun _ _ _ _ cancellationToken ->
                          started.Set()
                          cancellationToken.WaitHandle.WaitOne() |> ignore
                          cancellationToken.ThrowIfCancellationRequested()
                          1))

              let active = gate.Request 1
              Expect.isTrue (started.Wait(TimeSpan.FromSeconds 2.0)) "the active build must start"
              let shutdown = gate.ShutdownAsync()
              Expect.isTrue (shutdown.Wait(TimeSpan.FromSeconds 2.0)) "shutdown waits for worker cancellation"
              Expect.isTrue active.task.Value.IsCanceled "the active caller observes cancellation"
              Expect.throwsT<ObjectDisposedException>
                  (fun () -> gate.Request 1 |> ignore)
                  "shutdown rejects new work"
              (gate :> IDisposable).Dispose() }

          test "carrier shutdown preserves active build faults" {
              use started = new ManualResetEventSlim(false)
              use release = new ManualResetEventSlim(false)
              let failure = InvalidOperationException("carrier build failed")
              let gate =
                  STLGameFunctions.CarrierSnapshotBuildGate<int, unit, int>(
                      (fun () -> struct (0, [| () |])),
                      (fun _ _ _ _ _ ->
                          started.Set()
                          release.Wait()
                          raise failure))

              gate.Request 1 |> ignore
              Expect.isTrue (started.Wait(TimeSpan.FromSeconds 2.0)) "the faulting build must start"
              let shutdown = gate.ShutdownAsync()
              release.Set()
              let observed =
                  try
                      shutdown.GetAwaiter().GetResult()
                      None
                  with :? InvalidOperationException as error ->
                      Some error
              Expect.isSome observed "shutdown must surface a worker fault"
              Expect.equal observed.Value.Message failure.Message "shutdown preserves the original fault"
              Expect.throwsT<InvalidOperationException>
                  (fun () -> (gate :> IDisposable).Dispose())
                  "synchronous disposal preserves the same fault" } ]

[<Tests>]
let localValidationContractTests =
    testList
        "local validation contracts"
        [ test "audited local validators cannot enumerate the workspace view" {
              let validator: StructureValidator<STLComputedData> =
                  fun workspace _changed ->
                      workspace.All |> ignore
                      OK
              let local = ValidationCore.toLocalStructureValidator validator
              let changed = EntitySet<STLComputedData>(Seq.empty)

              Expect.throws
                  (fun () -> local changed |> ignore)
                  "misclassified project-wide validators must fail before a hot-path enumeration" }

          test "audited local validators receive changed entities normally" {
              let validator: StructureValidator<STLComputedData> =
                  fun _workspace _changed -> OK
              let local = ValidationCore.toLocalStructureValidator validator
              let changed = EntitySet<STLComputedData>(Seq.empty)

              Expect.equal (local changed) OK "a validator that ignores the workspace view remains local" } ]

[<Tests>]
let nameSuggestionTests =
    testList
        "name suggestions"
        [ test "levenshtein cutoff is case insensitive" {
              Expect.equal
                  (NameSuggestion.levenshteinWithin 1 "Planet" "plant")
                  (ValueSome 1)
                  "one deletion should be within the cutoff"

              Expect.equal
                  (NameSuggestion.levenshteinWithin 2 "country" "planet")
                  ValueNone
                  "distant names should stop outside the cutoff" }

          test "closest suggestion reuses the same distance semantics" {
              Expect.equal
                  (NameSuggestion.suggestClosest "planrt" [ "country"; "planet"; "fleet" ])
                  (Some "planet")
                  "the closest candidate should still be selected" } ]

[<Tests>]
let stringResourceManagerTests =
    testList
        "string resource manager"
        [ test "parallel first use allocates one exact token" {
              let manager = StringResourceManager()

              let tokens =
                  Array.Parallel.init 10000 (fun _ -> manager.InternIdentifierToken "ConcurrentKey")

              Expect.isTrue
                  (tokens |> Array.forall ((=) tokens[0]))
                  "parallel callers should receive the same token"

              Expect.equal manager.StringCount 2 "only exact and lowercase keys should be retained"
              Expect.equal manager.IntCount 2 "racing factories must not leak integer mappings"
              Expect.equal manager.TokenIdCounter 2 "racing factories must not consume unused IDs" }

          test "deserialized manager rebuilds insertion locks" {
              let manager = StringResourceManager()
              let original = manager.InternIdentifierToken "MixedCase"
              let serializer = FsPickler.CreateBinarySerializer(picklerResolver = Serializer.picklerCache)
              let restored = manager |> serializer.Pickle |> serializer.UnPickle<StringResourceManager>
              let existing = restored.InternIdentifierToken "MixedCase"
              let variant = restored.InternIdentifierToken "MIXEDCASE"
              Expect.equal existing original "existing tokens should survive serialization"
              Expect.equal variant.lower original.lower "new case variants should reuse the lowercase token" }
 ]

[<Tests>]
let scriptedTriggerScopeInferenceTests =
    testSequenced
    <| testList
        "scripted trigger scope inference"
        [ test "fixed-width scope intersections preserve strict and relaxed inference" {
              let inputs =
                  Array.init 130 (fun i ->
                      let name = sprintf "scope_%03d" i

                      { ScopeInput.name = name
                        aliases = [ name ]
                        isSubscopeOf = []
                        dataTypeName = None })

              try
                  scopeManager.ReInit(inputs, [||])
                  let parseScope name = scopeManager.ParseScope () name
                  let low = parseScope "scope_003"
                  let shared = parseScope "scope_068"
                  let high = parseScope "scope_120"
                  let token name = StringResource.stringManager.InternIdentifierToken name
                  let vanilla = Collections.Generic.Dictionary<StringToken, Scope list>()
                  vanilla[(token "left").normal] <- [ low; shared ]
                  vanilla[(token "right").normal] <- [ shared; high ]
                  let noNewEffects: Map<StringToken, Scope list> = Map.empty
                  let noScopedEffects: Map<StringToken, Scope list> = Map.empty

                  let infer strict text =
                      match CKParser.parseString text "common/scripted_triggers/test.txt" with
                      | Success(statements, _, _) ->
                          let root = STLProcess.shipProcess.ProcessNode () "root" range.Zero statements
                          let trigger = root.Children |> List.exactlyOne

                          STLProcess.scriptedTriggerScope
                              strict
                              vanilla
                              noNewEffects
                              noScopedEffects
                              trigger.Key
                              trigger
                      | Failure(error, _, _) -> failtest error

                  let known =
                      infer
                          true
                          "test_trigger = { left = yes AND = { right = yes } }"

                  let withControlBlocks =
                      infer
                          true
                          "test_trigger = { custom_tooltip = { left = yes } while = { limit = { left = yes } right = yes } }"

                  let withUnknown =
                      "test_trigger = { left = yes AND = { right = yes unknown = yes } }"

                  Expect.equal known (Set.singleton shared) "known scopes should intersect across mask words"
                  Expect.equal withControlBlocks (Set.singleton shared) "control blocks like custom_tooltip/while/limit should recursively infer scopes"
                  Expect.isEmpty (infer true withUnknown) "strict inference should reject an unknown trigger"

                  Expect.equal
                      (infer false withUnknown)
                      (Set.singleton shared)
                      "first-pass inference should treat an unknown trigger as unconstrained"
              finally
                  UtilityParser.initializeScopes None (Some(defaultScopeInputs ())) } ]

[<Tests>]
let scriptedDefinitionCommentTests =
    testList
        "scripted definition comments"
        [ test "single-pass lookup preserves first-key and comment ordering semantics" {
              let text =
                  "# first\n\
                   # second\n\
                   duplicate = { }\n\
                   separator = yes\n\
                   # later\n\
                   duplicate = { }\n\
                   # other\n\
                   distinct = { }"

              match CKParser.parseString text "common/scripted_effects/test.txt" with
              | Success(statements, _, _) ->
                  let root = STLProcess.shipProcess.ProcessNode () "root" range.Zero statements
                  let definitions = STLLookup.getChildrenWithComments root
                  Expect.equal definitions.Length 3 "all top-level nodes should be returned"

                  let firstComments = definitions[0] |> snd
                  let duplicateComments = definitions[1] |> snd
                  let distinctComments = definitions[2] |> snd
                  Expect.equal firstComments [ " second"; " first" ] "adjacent comments retain their prior order"

                  Expect.equal
                      duplicateComments
                      firstComments
                      "duplicate keys should continue to use the first definition's comments"

                  Expect.equal distinctComments [ " other" ] "non-node children should reset pending comments"
              | Failure(error, _, _) -> failtest error } ]

[<Tests>]
let stagedConfigRulesTests =
    testSequenced
    <| testList
        "staged config rules"
        [ testWithCapturedLogs "replacement rules prepare without mutating live state and commit atomically" <| fun () ->
              let folder = Path.Combine(Path.GetTempPath(), "cwtools-staged-rules-" + Guid.NewGuid().ToString("N"))
              let itemFolder = Path.Combine(folder, "common", "test_items")
              let itemFile = Path.Combine(itemFolder, "items.txt")
              Directory.CreateDirectory(itemFolder) |> ignore
              File.WriteAllText(itemFile, "first_item = { old_value = 1 }")
              let rules oldField =
                  $"""types = {{
    type[test_item] = {{ path = "game/common/test_items" }}
}}
test_item = {{
    {oldField} = int
}}
"""
              let rulesPath = Path.Combine(folder, "rules.cwt")
              try
                  let initial = [ rulesPath, rules "old_value" ]
                  let game =
                      CWTools.Games.Custom.CustomGame(
                          crossGameSettings<JominiLookup> folder initial [| Lang.Custom CustomLang.English |],
                          "custom") :> IGame
                  let before = game.ValidationErrors() |> List.map _.message
                  let staged = game.PrepareConfigRules [ rulesPath, rules "new_value" ]
                  Expect.isSome staged "replacement rules must prepare outside publication"
                  Expect.equal (game.ValidationErrors() |> List.map _.message) before "prepare must leave live validation unchanged"
                  Expect.isTrue (game.CommitConfigRules staged.Value) "the current candidate must commit"
                  let after = game.ValidationErrors()
                  Expect.isTrue (after |> List.exists (fun error -> error.message.Contains("old_value"))) "committed rules must reject the old field"
              finally
                  try Directory.Delete(folder, true) with _ -> () ]

[<Tests>]
let crossGameIncrementalEquivalenceTests =
    testSequenced
    <| (testWithCapturedLogs "all game adapters match full refresh for shared incremental operations"
    <| fun () ->
        let folder =
            Path.Combine(Path.GetTempPath(), "cwtools-cross-game-incremental-" + Guid.NewGuid().ToString("N"))
        let scriptFolder = Path.Combine(folder, "common", "test_items")
        let scriptFile = Path.Combine(scriptFolder, "items.txt")
        Directory.CreateDirectory(scriptFolder) |> ignore
        File.WriteAllText(scriptFile, "first_item = { value = 1 }")

        let rules =
            """
types = {
    type[test_item] = {
        path = "game/common/test_items"
    }
}
test_item = {
    value = int
}
"""
        let ruleFiles = [ Path.Combine(folder, "rules.cwt"), rules ]

        let factories: (string * string * (unit -> IGame)) list =
            [ "Stellaris", ".yml", fun () ->
                  STLGame(crossGameSettings<STLLookup> folder ruleFiles [| Lang.STL STLLang.English |]) :> IGame
              "HOI4", ".yml", fun () ->
                  CWTools.Games.HOI4.HOI4Game(crossGameSettings<HOI4Lookup> folder ruleFiles [| Lang.HOI4 HOI4Lang.English |]) :> IGame
              "EU4", ".yml", fun () ->
                  CWTools.Games.EU4.EU4Game(crossGameSettings<EU4Lookup> folder ruleFiles [| Lang.EU4 EU4Lang.English |]) :> IGame
              "EU5", ".yml", fun () ->
                  CWTools.Games.EU5.EU5Game(crossGameSettings<JominiLookup> folder ruleFiles [| Lang.EU5 EU5Lang.English |]) :> IGame
              "CK2", ".csv", fun () ->
                  CWTools.Games.CK2.CK2Game(crossGameSettings<CK2Lookup> folder ruleFiles [| Lang.CK2 CK2Lang.English |]) :> IGame
              "CK3", ".yml", fun () ->
                  CWTools.Games.CK3.CK3Game(crossGameSettings<JominiLookup> folder ruleFiles [| Lang.CK3 CK3Lang.English |]) :> IGame
              "Imperator", ".yml", fun () ->
                  CWTools.Games.IR.IRGame(crossGameSettings<IRLookup> folder ruleFiles [| Lang.IR IRLang.English |]) :> IGame
              "VIC2", ".yml", fun () ->
                  CWTools.Games.VIC2.VIC2Game(crossGameSettings<VIC2Lookup> folder ruleFiles [| Lang.VIC2 VIC2Lang.English |]) :> IGame
              "VIC3", ".yml", fun () ->
                  CWTools.Games.VIC3.VIC3Game(crossGameSettings<JominiLookup> folder ruleFiles [| Lang.VIC3 VIC3Lang.English |]) :> IGame
              "Custom", ".yml", fun () ->
                  CWTools.Games.Custom.CustomGame(
                      crossGameSettings<JominiLookup> folder ruleFiles [| Lang.Custom CustomLang.English |],
                      "custom"
                  )
                  :> IGame ]

        let typeFacts (game: IGame) =
            game.Types()
            |> Map.tryFind "test_item"
            |> Option.defaultValue [||]
            |> Array.map _.id
            |> Array.sort

        try
            for gameName, localisationExtension, createGame in factories do
                File.WriteAllText(scriptFile, "first_item = { value = 1 }")
                let incrementalGame = createGame ()
                let fullGame = createGame ()
                incrementalGame.UpdateFile false scriptFile (Some "first_item = { value = 1 }") |> ignore
                fullGame.UpdateFile false scriptFile (Some "first_item = { value = 1 }") |> ignore
                let index = incrementalGame :?> IIncrementalTypeIndex
                let localisation = incrementalGame :?> IIncrementalLocalisation
                let semantics = incrementalGame :?> ISemanticDeltaProvider

                Expect.isTrue
                    (localisation.IsLocalisationFile("test" + localisationExtension))
                    $"{gameName} must recognise its declared localisation extension"
                Expect.isFalse
                    (localisation.IsLocalisationFile("test.txt"))
                    $"{gameName} must not classify scripts as localisation"
                Expect.isSome
                    (semantics.SemanticSignatureForFile scriptFile)
                    $"{gameName} must expose a semantic signature for a loaded script"
                Expect.contains
                    (typeFacts incrementalGame)
                    "first_item"
                    $"{gameName} fixture must contribute a real CWT-derived type"

                let renamed = "second_item = { value = 2 }"
                incrementalGame.UpdateFile false scriptFile (Some renamed) |> ignore
                let typeStage = index.PrepareTypeIndex [ scriptFile ]
                Expect.isSome typeStage $"{gameName} must prepare a type-index stage"
                Expect.isTrue
                    (index.CommitTypeIndex typeStage.Value)
                    $"{gameName} must commit its type-index stage"
                fullGame.UpdateFile false scriptFile (Some renamed) |> ignore
                fullGame.RefreshCaches()
                Expect.equal
                    (typeFacts incrementalGame)
                    (typeFacts fullGame)
                    $"{gameName} incremental type rename must match full refresh"

                let scripted = "third_item = { value = 3 }"
                incrementalGame.UpdateFile false scriptFile (Some scripted) |> ignore
                let scriptedStage = incrementalGame.PrepareScriptedTypes([ scriptFile ], true)
                Expect.isSome scriptedStage $"{gameName} must prepare scripted services"
                Expect.isTrue
                    (incrementalGame.CommitScriptedTypes scriptedStage.Value)
                    $"{gameName} must commit scripted services"
                fullGame.UpdateFile false scriptFile (Some scripted) |> ignore
                fullGame.RefreshCaches()
                Expect.equal
                    (typeFacts incrementalGame)
                    (typeFacts fullGame)
                    $"{gameName} incremental scripted refresh must match full refresh"

                let deleteStage = incrementalGame.PrepareFileDeletion([ scriptFile ], false)
                Expect.isSome deleteStage $"{gameName} must prepare a staged file deletion"
                Expect.isTrue
                    (incrementalGame.CommitFileDeletion deleteStage.Value)
                    $"{gameName} must commit a staged file deletion"
                fullGame.UpdateFile false scriptFile (Some "") |> ignore
                fullGame.RefreshCaches()
                Expect.equal
                    (typeFacts incrementalGame)
                    (typeFacts fullGame)
                    $"{gameName} incremental type deletion must match full refresh"

                let localisationFolder = Path.Combine(folder, "localisation")
                Directory.CreateDirectory(localisationFolder) |> ignore
                let localisationFile =
                    Path.Combine(localisationFolder, "cross_game" + localisationExtension)
                let localisationText key value =
                    if gameName = "CK2" || gameName = "VIC2" then
                        $"#CODE;ENGLISH;FRENCH;GERMAN;;SPANISH;;;;;;;;;x{Environment.NewLine}{key};{value};French;German;;Spanish;;;;;;;;;x"
                    else
                        $"l_english:\n {key}:0 \"{value}\"\n"

                let originalLocalisation = localisationText "cross_old" "Old"
                File.WriteAllText(localisationFile, originalLocalisation)
                incrementalGame.UpdateFile false localisationFile (Some originalLocalisation) |> ignore
                fullGame.UpdateFile false localisationFile (Some originalLocalisation) |> ignore
                incrementalGame.RefreshLocalisationCaches()
                fullGame.RefreshLocalisationCaches()
                incrementalGame.LocalisationErrors(true, true) |> ignore
                fullGame.LocalisationErrors(true, true) |> ignore

                let renamedLocalisation = localisationText "cross_new" "New"
                File.WriteAllText(localisationFile, renamedLocalisation)
                incrementalGame.UpdateFile false localisationFile (Some renamedLocalisation) |> ignore
                let renamePeek = localisation.PeekLocalisationDelta "cross-game-contract"
                let renameBatch =
                    match renamePeek with
                    | Result.Ok(Some batch) -> batch
                    | other -> failtestf $"{gameName} localisation rename must produce an incremental delta, got %A{other}"
                Expect.containsAll
                    renameBatch.delta.changedKeys
                    [| "cross_old"; "cross_new" |]
                    $"{gameName} localisation rename must invalidate old and new keys"
                Expect.contains
                    renameBatch.delta.affectedLocalisationFiles
                    localisationFile
                    $"{gameName} detached rename payload must include its file replacement"
                let renameStage =
                    match localisation.PrepareLocalisationRefresh "cross-game-contract" with
                    | Result.Ok(Some staged) -> staged
                    | other -> failtestf $"{gameName} localisation rename must prepare, got %A{other}"
                let incrementalLocalisationErrors =
                    match localisation.TryCommitLocalisationRefresh renameStage with
                    | StagedLocalisationCommitResult.Committed result -> result
                    | other -> failtestf $"{gameName} localisation rename stage must commit, got %A{other}"
                fullGame.UpdateFile false localisationFile (Some renamedLocalisation) |> ignore
                fullGame.RefreshLocalisationCaches()
                let affectedAfterRename = incrementalLocalisationErrors.affectedFiles |> Set.ofArray
                let fullRenameErrors =
                    fullGame.LocalisationErrors(true, true)
                    |> List.filter (fun error -> affectedAfterRename.Contains error.range.FileName)
                let errorFacts errors =
                    errors
                    |> List.map (fun error ->
                        error.code,
                        error.range.FileName,
                        error.range.StartLine,
                        error.range.StartColumn,
                        error.message)
                    |> Set.ofList
                Expect.equal
                    (errorFacts incrementalLocalisationErrors.errors)
                    (errorFacts fullRenameErrors)
                    $"{gameName} incremental localisation rename diagnostics must match full refresh"

                File.Delete(localisationFile)
                let deletionResult = localisation.RemoveLocalisationFile localisationFile
                Expect.contains
                    deletionResult.affectedFiles
                    localisationFile
                    $"{gameName} localisation deletion must invalidate the removed path"
                Expect.isFalse
                    (incrementalGame.AllLoadedLocalisation()
                     |> List.exists (fun value -> value.Contains localisationFile))
                    $"{gameName} localisation deletion must remove the provider"
                let fullAfterDelete = createGame ()
                let affectedAfterDelete = deletionResult.affectedFiles |> Set.ofArray
                let fullDeleteErrors =
                    fullAfterDelete.LocalisationErrors(true, true)
                    |> List.filter (fun error -> affectedAfterDelete.Contains error.range.FileName)
                Expect.equal
                    (errorFacts deletionResult.errors)
                    (errorFacts fullDeleteErrors)
                    $"{gameName} incremental localisation deletion diagnostics must match full refresh"
        finally
            try Directory.Delete(folder, true) with _ -> ()
    )/// The TypeReferenceIndex and the FindAllRefsByType fallback memo are both
/// derived state cached under the resource epoch. Neither may survive a commit/// The TypeReferenceIndex and the FindAllRefsByType fallback memo are both
/// derived state cached under the resource epoch, so neither may outlive an
/// incremental commit. The fallback memo is the observable half: it is repeated on
/// the SAME game across an epoch move, so a memo keyed without the epoch replays
/// the pre-edit answer (verified by breaking the key). The index assertions pin
/// the "incremental == full refresh" contract.
///
/// Note on coverage: CommitTypeIndexForFiles dropping the index cache is not
/// separable through the public API. A type-index commit advances only the
/// type-rules epoch, but it also cannot change what the index is built from
/// (entities, their computed-data lazies are not re-forced, and the InfoService is
/// not rebuilt), and every current caller moves the resource epoch either just
/// before it (UpdateFileInteractive / removeFile) or just after it
/// (CommitRemoveFiles). So the clear is hardening that removes a hidden coupling
/// rather than a fix for an observable divergence today.
[<Tests>]
let typeReferenceInvalidationTests =
    testWithCapturedLogs
    <| "type reference caches track the resource epoch and type-index commits"
    <| fun () ->
        let folder =
            Path.Combine(Path.GetTempPath(), "cwtools-type-ref-invalidation-" + Guid.NewGuid().ToString("N"))
        let itemFolder = Path.Combine(folder, "common", "test_items")
        let itemFile = Path.Combine(itemFolder, "items.txt")
        let holderFolder = Path.Combine(folder, "common", "test_holders")
        let holderFile = Path.Combine(holderFolder, "holder.txt")
        let callerFolder = Path.Combine(folder, "common", "test_caller")
        let callerFile = Path.Combine(callerFolder, "caller.txt")
        Directory.CreateDirectory(itemFolder) |> ignore
        Directory.CreateDirectory(holderFolder) |> ignore
        Directory.CreateDirectory(callerFolder) |> ignore

        // value[test_item] is what makes the rules emit TypeDef references, which
        // is what gives TypeReferenceIndex a non-empty body to assert on.
        let rules =
            """
types = {
    type[test_item] = {
        path = "game/common/test_items"
    }
    type[test_holder] = {
        path = "game/common/test_holders"
    }
}
test_item = {
    value = int
}
test_holder = {
    item = value[test_item]
}
"""
        let ruleFiles = [ Path.Combine(folder, "rules.cwt"), rules ]

        let createGame () =
            CWTools.Games.Custom.CustomGame(
                crossGameSettings<JominiLookup> folder ruleFiles [| Lang.Custom CustomLang.English |],
                "custom")
            :> IGame

        // Positions, not file names: the fallback matches by value text, so a
        // second occurrence in the same file is exactly the observable we need.
        let refFiles (game: IGame) (typeName: string) (id: string) =
            game.FindAllRefsByType typeName id
            |> List.map (fun r -> r.FileName, r.StartLine, r.StartColumn)
            |> List.sort

        let indexKeys (game: IGame) =
            game.TypeReferenceIndex().Keys |> Seq.sort |> List.ofSeq

        let typeFacts (game: IGame) =
            game.Types()
            |> Map.tryFind "test_item"
            |> Option.defaultValue [||]
            |> Array.map _.id
            |> Array.sort

        let initialItems = "first_item = { value = 1 }"
        let editedItems = "second_item = { value = 2 }"
        let twiceRenamedItems = "third_item = { value = 3 }"
        let initialCaller = "caller = { note = orphan_value }"
        let editedCaller = "caller = { note = orphan_value tail = orphan_value }"

        // The holder references the item by value, so it lands in the index under
        // ("test_item", <id>). Renaming the item must move that entry.
        let writeState (itemText: string) (holderId: string) (callerText: string) =
            File.WriteAllText(itemFile, itemText)
            File.WriteAllText(holderFile, $"holder = {{ item = {holderId} }}")
            File.WriteAllText(callerFile, callerText)

        try
            writeState initialItems "first_item" initialCaller

            let incremental = createGame ()

            // Two identical lookups in the same epoch: the second is served by the
            // memo and must agree with the first verbatim.
            let first = refFiles incremental "test_item" "orphan_value"
            let second = refFiles incremental "test_item" "orphan_value"
            Expect.equal
                second
                first
                "a repeated lookup inside one epoch must return the memoised answer"

            // Batched lookups share one workspace walk but must answer exactly like single ones,
            // including order, index hits, node keys and values that occur nowhere.
            let queries =
                [ for id in [ "orphan_value"; "first_item"; "caller"; "note"; "value"; "1"; "missing"; "\"orphan_value\"" ] ->
                      "test_item", id ]
                @ [ "test_holder.subtype", "holder" ]
            let lookUpAll () = queries |> List.map (fun (typeName, id) -> incremental.FindAllRefsByType typeName id)
            LanguageFeatures.clearTypeReferenceIndexCache ()
            let single = lookUpAll ()
            LanguageFeatures.clearTypeReferenceIndexCache ()
            (incremental :?> IBatchReferenceLookup).PrepareRefsByType queries
            Expect.equal (lookUpAll ()) single "a prepared batch must not change any lookup result"

            // A caller-only edit moves the resource epoch. The memo is keyed on
            // that epoch, so it must NOT replay the pre-edit answer.
            writeState initialItems "first_item" editedCaller
            incremental.UpdateFile false callerFile (Some editedCaller) |> ignore

            let afterCallerEdit = refFiles incremental "test_item" "orphan_value"
            Expect.isGreaterThan
                afterCallerEdit.Length
                first.Length
                "the memoised fallback must follow the resource epoch, not replay a stale answer"

            // Now the TypeIndexOnly path: a plain type-definition rename prepared
            // and committed through the incremental entry points. The comparison
            // game is constructed only afterwards, so no intervening full refresh
            // can mask a missing cache clear on the incremental one.
            writeState editedItems "second_item" editedCaller
            incremental.UpdateFile false itemFile (Some editedItems) |> ignore
            incremental.UpdateFile false holderFile (Some "holder = { item = second_item }") |> ignore

            let index = incremental :?> IIncrementalTypeIndex
            let typeStage = index.PrepareTypeIndex [ itemFile; holderFile ]
            Expect.isSome typeStage "a plain type-definition rename must prepare a type-index stage"
            Expect.isTrue (index.CommitTypeIndex typeStage.Value) "the type-index stage must commit"

            let full = createGame ()
            Expect.equal
                (typeFacts incremental)
                (typeFacts full)
                "the committed type index must match a full refresh"
            Expect.equal
                (indexKeys incremental)
                (indexKeys full)
                "the type reference index must match a full refresh after a type-index commit"
            Expect.equal
                (refFiles incremental "test_item" "orphan_value")
                (refFiles full "test_item" "orphan_value")
                "the fallback lookup must still match a full refresh after a type-index commit"

            // A second commit in the same session: the clear is per-commit, not a
            // one-shot at construction.
            writeState twiceRenamedItems "third_item" editedCaller
            incremental.UpdateFile false itemFile (Some twiceRenamedItems) |> ignore
            incremental.UpdateFile false holderFile (Some "holder = { item = third_item }") |> ignore
            let secondStage = index.PrepareTypeIndex [ itemFile; holderFile ]
            Expect.isSome secondStage "a second rename must also prepare"
            Expect.isTrue (index.CommitTypeIndex secondStage.Value) "the second type-index stage must commit"

            let afterSecond = createGame ()
            Expect.equal
                (indexKeys incremental)
                (indexKeys afterSecond)
                "repeated type-index commits must keep the index equal to a full refresh"
        finally
            try Directory.Delete(folder, true) with _ -> ()

[<Tests>]
let inlineScriptTypeOwnershipAndCw274Tests =
    testList
        "inline_script top-level type indexing and CW274 coalescing"
        [ test "expanded top-level definitions attribute TypeDefInfo range to Trivia.originalSource" {
              let templateFile = "common/inline_scripts/wsg_buildings/wsg_research_building.txt"
              let callerFile = "common/buildings/09_wsg_research_buildings.txt"
              let templatePos = mkPos 10 0
              let templateRange = mkRange templateFile templatePos (mkPos 15 1)
              let callerRange = mkRange callerFile (mkPos 1 0) (mkPos 20 1)

              let root = Node("root", mkZeroFile callerFile)
              let expandedDef = Node("building_wsg_research", templateRange)
              expandedDef.Trivia <- Some { originalSource = Some callerRange }
              root.AllArray <- [| NodeC expandedDef |]

              let entity =
                  { filepath = callerFile
                    logicalpath = callerFile
                    rawEntity = root
                    entity = root
                    validate = true
                    entityType = EntityType.Buildings
                    overwrite = Overwrite.No }

              let buildingDef: CWTools.Rules.TypeDefinition =
                  { name = "building"
                    nameField = None
                    pathOptions =
                      { paths = [| "common/buildings" |]
                        pathStrict = false
                        pathFile = None
                        pathExtension = None }
                    conditions = None
                    subtypes = []
                    typeKeyFilter = None
                    typeKeyRegex = None
                    rootCompletionFromSubtypes = false
                    skipRootKey = []
                    startsWith = None
                    type_per_file = false
                    keyPrefix = None
                    warningOnly = false
                    unique = false
                    shouldBeReferenced = CWTools.Rules.ReferenceRequirement.RefNotRequired
                    unknownKeyHandling = CWTools.Rules.UnknownKeyHandling.UnknownKeyError
                    obsoleteKeys = Map.empty
                    localisation = []
                    graphRelatedTypes = []
                    modifiers = [] }

              let types = CWTools.Rules.RulesHelpers.getTypesFromDefinitions None [ buildingDef ] [ entity ]
              let infos = types |> Map.tryFind "building" |> Option.defaultValue [||]
              Expect.equal infos.Length 1 "expanded top-level definition should be indexed as a building"
              Expect.equal infos.[0].id "building_wsg_research" "expanded key should match substituted building id"
              Expect.equal infos.[0].range callerRange "TypeDefInfo.range should point at the caller source"

              let norm (p: string) = p.Replace('\\', '/').ToLowerInvariant()
              Expect.isTrue
                  (TypeDefinitionSource.isInFiles norm (Set.ofList [ norm callerFile ]) infos.[0])
                  "TypeDefinitionSource.isInFiles must match the caller business file"
              Expect.isFalse
                  (TypeDefinitionSource.isInFiles norm (Set.ofList [ norm templateFile ]) infos.[0])
                  "TypeDefinitionSource.isInFiles must not attribute the expanded definition to the template file" }

          test "ErrorCache coalesces repeated CW274 markers on the same template line" {
              let templateFile = "common/inline_scripts/wsg_buildings/wsg_research_building.txt"
              let callerA = "common/buildings/a.txt"
              let callerB = "common/buildings/b.txt"
              let markerRange = mkRange templateFile (mkPos 38 1) (mkPos 38 14)

              let makeEntity fp =
                  let n = Node("root", mkZeroFile fp)
                  { filepath = fp
                    logicalpath = fp
                    rawEntity = n
                    entity = n
                    validate = true
                    entityType = EntityType.Buildings
                    overwrite = Overwrite.No }

              let relA = { location = mkRange callerA (mkPos 1 0) (mkPos 1 10); message = "building_gray_a unexpected" }
              let relB = { location = mkRange callerB (mkPos 2 0) (mkPos 2 10); message = "building_gray_b unexpected" }

              let markerA =
                  { code = "CW274"
                    severity = Severity.Warning
                    range = markerRange
                    keyLength = 13
                    message = "This usage of inline_script results in an error, see related"
                    data = None
                    relatedErrors = Some [ relA ] }

              let markerB =
                  { markerA with
                      severity = Severity.Error
                      relatedErrors = Some [ relA; relB ] }

              let cache = ErrorCache()
              cache.AddErrorsGeneratedByFile(makeEntity callerA, [ markerA ]) |> ignore
              cache.AddErrorsGeneratedByFile(makeEntity callerB, [ markerB ]) |> ignore

              let merged = cache.GetErrorsForFile templateFile |> Option.defaultValue []
              let cw274s = merged |> List.filter (fun e -> e.code = "CW274")
              Expect.equal cw274s.Length 1 "same-location CW274 markers from multiple callers should coalesce to one"
              Expect.equal cw274s.[0].severity Severity.Error "coalesced marker must keep the most severe level"
              let related = cw274s.[0].relatedErrors |> Option.defaultValue []
              Expect.equal related.Length 2 "distinct relatedErrors should be preserved without duplicates" }

          test "CW292 flags top-level inline_script only in unsupported 4.6 folders" {
              let parseEntity logicalpath text =
                  match CKParser.parseString text logicalpath with
                  | Success(statements, _, _) ->
                      let node = STLProcess.shipProcess.ProcessNode () "root" (mkZeroFile logicalpath) statements
                      { filepath = logicalpath
                        logicalpath = logicalpath
                        rawEntity = node
                        entity = node
                        validate = true
                        entityType = EntityType.Other
                        overwrite = Overwrite.No }
                  | Failure(error, _, _) -> failwith error

              let makeSet items =
                  let wrapped = items |> List.map (fun e -> struct (e, lazy Unchecked.defaultof<STLComputedData>))
                  EntitySet<STLComputedData>(wrapped)

              let badBlock = parseEntity "common/component_templates/bad.txt" "inline_script = { script = foo/bar }"
              let badLeaf = parseEntity "common/on_actions/bad.txt" "inline_script = foo/bar"
              let goodNested = parseEntity "common/component_templates/good.txt" "utility_component_template = { key = \"t\" inline_script = { script = foo/bar } }"
              let goodBuilding = parseEntity "common/buildings/good.txt" "inline_script = { script = wsg_buildings/wsg_research_building }"
              let goodEvent = parseEntity "events/good.txt" "inline_script = { script = wsg_events/wsg_ranking_notice_event }"

              let result =
                  CWTools.Validation.Stellaris.STLValidation.validateTopLevelInlineScriptUnsupported
                      (makeSet [])
                      (makeSet [ badBlock; badLeaf; goodNested; goodBuilding; goodEvent ])

              let errors =
                  match result with
                  | OK -> []
                  | Invalid(_, es) -> es

              Expect.equal errors.Length 2 "only top-level inline_script in unsupported folders should emit CW292"
              Expect.isTrue (errors |> List.forall (fun e -> e.code = "CW292" && e.severity = Severity.Error)) "all emitted diagnostics must be CW292 errors"
              let files = errors |> List.map (fun e -> e.range.FileName) |> Set.ofList
              Expect.equal
                  files
                  (Set.ofList [ "common/component_templates/bad.txt"; "common/on_actions/bad.txt" ])
                  "CW292 must point to the offending unsupported folders and skip nested or supported ones" }

          test "CW293 flags inline_script only inside unsupported string-list fields" {
              let parseEntity logicalpath text =
                  match CKParser.parseString text logicalpath with
                  | Success(statements, _, _) ->
                      let node = STLProcess.shipProcess.ProcessNode () "root" (mkZeroFile logicalpath) statements
                      { filepath = logicalpath
                        logicalpath = logicalpath
                        rawEntity = node
                        entity = node
                        validate = true
                        entityType = EntityType.Other
                        overwrite = Overwrite.No }
                  | Failure(error, _, _) -> failwith error

              let makeSet items =
                  let wrapped = items |> List.map (fun e -> struct (e, lazy Unchecked.defaultof<STLComputedData>))
                  EntitySet<STLComputedData>(wrapped)

              let badConvertTo = parseEntity "common/districts/bad.txt" "district_x = { convert_to = { inline_script = foo/bar } }"
              let badBuildingSets = parseEntity "common/buildings/bad.txt" "building_x = { building_sets = { inline_script = { script = foo/bar } } }"
              let badTemplate = parseEntity "common/inline_scripts/bad_tpl.txt" "upgrades = { inline_script = foo/bar }"
              let goodOuterBlock = parseEntity "common/buildings/good.txt" "building_x = { inline_script = \"buildings/wg_building_sets_all\" }"
              let goodSibling = parseEntity "common/districts/good.txt" "district_x = { convert_to = { district_city } inline_script = { script = wsg_districts/sub/extra } }"

              let result =
                  CWTools.Validation.Stellaris.STLValidation.validateInlineScriptInsideStringList
                      (makeSet [])
                      (makeSet [ badConvertTo; badBuildingSets; badTemplate; goodOuterBlock; goodSibling ])

              let errors =
                  match result with
                  | OK -> []
                  | Invalid(_, es) -> es

              Expect.equal errors.Length 3 "only inline_script directly inside unsupported string-list fields should emit CW293"
              Expect.isTrue (errors |> List.forall (fun e -> e.code = "CW293" && e.severity = Severity.Error)) "all emitted diagnostics must be CW293 errors"
              let files = errors |> List.map (fun e -> e.range.FileName) |> Set.ofList
              Expect.equal
                  files
                  (Set.ofList [ "common/districts/bad.txt"; "common/buildings/bad.txt"; "common/inline_scripts/bad_tpl.txt" ])
                  "CW293 must report offending business files and inline_script templates while allowing outer-level field replacement" }

          test "InlineArithmetic matches Stellaris 4.6 NMathParser behavior" {
              let vars =
                  Map.ofList
                      [ "@base", "10"
                        "@neg", "-5"
                        "@Base", "20"
                        "@_underscore", "7"
                        "@non_num", "yes" ]

              let eval expr = CWTools.Utilities.InlineArithmetic.tryEvaluate vars expr

              // 基础四则、取模、优先级、括号、空白与数字负号前缀
              Expect.equal (eval "2 + 3 * 4") (Some 14M) "precedence"
              Expect.equal (eval "(2 + 3) * 4") (Some 20M) "parentheses"
              Expect.equal (eval "10 % 3") (Some 1M) "modulo"
              Expect.equal (eval "5.5 % 2") (Some 1.5M) "decimal modulo"
              Expect.equal (eval "3 * -1") (Some -3M) "negative literal after operator"
              Expect.equal (eval "2 + -4") (Some -2M) "negative literal after plus"
              Expect.equal (eval "base - neg") (Some 15M) "subtract negative variable"
              Expect.equal (eval "-base") (Some -10M) "negated positive variable after substitution"
              Expect.equal (eval "Base - base") (Some 10M) "variable lookup is case-sensitive"
              Expect.equal (eval "\tbase\n+\r\n2 ") (Some 12M) "all whitespace skipped"
              Expect.equal (eval ".5 * 4") (Some 2M) "leading dot decimal"

              // 绝对值 |...|：单层、同层并列与跨括号层级嵌套
              Expect.equal (eval "|-5|") (Some 5M) "simple abs"
              Expect.equal (eval "|3 - 10| % 4") (Some 3M) "abs with modulo"
              Expect.equal (eval "|-3| + |2 - 7|") (Some 8M) "sibling abs bars at same paren depth"
              Expect.equal (eval "|(|-3| - 5)| * 2") (Some 4M) "nested abs wrapped in parens"
              Expect.equal (eval "|-3| - 1") (Some 2M) "binary minus after right abs bar"

              // 4.6 源码中确实不支持或失败的写法（严禁误求值）
              Expect.isNone (eval "||-3| - 5|") "same-depth nested abs fails in 4.6 NMathParser"
              Expect.isNone (eval "-(1 + 2)") "unary minus before paren does not negate in 4.6"
              Expect.isNone (eval "--5") "double minus does not negate in 4.6"
              Expect.isNone (eval "-neg") "minus before negative variable becomes --5"
              Expect.isNone (eval "+5") "unary plus is not supported in 4.6"
              Expect.isNone (eval "10 / 0") "division by zero returns None"
              Expect.isNone (eval "10 % 0") "modulo by zero returns None"
              Expect.isNone (eval "2 ^ 3") "power operator unsupported"
              Expect.isNone (eval "_underscore + 1") "leading underscore variable disallowed"
              Expect.isNone (eval "non_num + 1") "non-numeric variable returns None"
              Expect.isNone (eval "unknown + 1") "unknown variable returns None"
              Expect.isNone (eval "(1 + 2") "unclosed paren returns None"
              Expect.isNone (eval "|1 + 2") "unclosed abs bar returns None"

              // STLValidation 变量校验应正确识别 |var| 与 (var % 3) 中的变量
              let parsed =
                  match CKParser.parseString "a = @[ |base| + (missing_var % 3) ]" "test.txt" with
                  | Success(statements, _, _) ->
                      STLProcess.shipProcess.ProcessNode () "root" (mkZeroFile "test.txt") statements
                  | Failure(err, _, _) -> failwith err
              let res =
                  CWTools.Validation.Stellaris.STLValidation.checkUsedVariables
                      parsed
                      (Set.ofList [ "@base" ])
                      (Map.ofList [ "@base", "10" ])
              match res with
              | OK -> failtest "expected missing_var inside modulo expression to be reported"
              | Invalid(_, errs) ->
                  Expect.equal errs.Length 1 "only missing_var should be reported"
                  Expect.stringContains errs.[0].message "@missing_var" "error should mention @missing_var" }

          test "CW294 flags quotes that break evaluation or remain inside script_value pipes" {
              let parseEntity logicalpath text =
                  match CKParser.parseString text logicalpath with
                  | Success(statements, _, _) ->
                      let node = STLProcess.shipProcess.ProcessNode () "root" (mkZeroFile logicalpath) statements
                      { filepath = logicalpath
                        logicalpath = logicalpath
                        rawEntity = node
                        entity = node
                        validate = true
                        entityType = EntityType.Other
                        overwrite = Overwrite.No }
                  | Failure(error, _, _) -> failwith error

              let makeSet items =
                  let wrapped = items |> List.map (fun e -> struct (e, lazy Unchecked.defaultof<STLComputedData>))
                  EntitySet<STLComputedData>(wrapped)

              let bad =
                  parseEntity
                      "common/buildings/bad_quotes.txt"
                      (String.concat "\n"
                          [ "@bad_num = \"123\""
                            "@good_str = \"hello world\""
                            "b = {"
                            "    base_buildtime = \"@[ 1 + 2 ]\""
                            "    cost = { minerals = \"@base_cost\" }"
                            "    mult = value:my_sv|ARG|\"2\"|"
                            "    mult_escaped = \"value:my_sv|ARG|\\\"2\\\"|\""
                            "    log = \"@[ 1 + 2 ]\""
                            "    name = \"@literal_display\""
                            "    good_val = @[ 1 + 2 ]"
                            "    good_pipe = value:my_sv|ARG|2|"
                            "    good_outer_pipe = \"value:my_sv|ARG|2|\""
                            "}" ])

              let badTpl =
                  parseEntity
                      "common/inline_scripts/bad_at.txt"
                      "cost = { minerals = \"@$WSG_COST$\" }"

              let result =
                  CWTools.Validation.Stellaris.STLValidation.validateQuotedParameterBreaksEvaluation
                      (makeSet [])
                      (makeSet [ bad; badTpl ])

              let errors =
                  match result with
                  | OK -> []
                  | Invalid(_, es) -> es

              Expect.equal errors.Length 6 "expected 6 CW294 errors (quoted numeric @var, quoted @[], quoted @var ref, unquoted split pipe arg, escaped quoted pipe arg, quoted @$PARAM$)"
              Expect.isTrue (errors |> List.forall (fun e -> e.code = "CW294" && e.severity = Severity.Error)) "all CW294 findings must be Error" }

          test "CW295 hints only on non-text pure quoted macro parameters in template folders" {
              let parseEntity logicalpath text =
                  match CKParser.parseString text logicalpath with
                  | Success(statements, _, _) ->
                      let node = STLProcess.shipProcess.ProcessNode () "root" (mkZeroFile logicalpath) statements
                      { filepath = logicalpath
                        logicalpath = logicalpath
                        rawEntity = node
                        entity = node
                        validate = true
                        entityType = EntityType.Other
                        overwrite = Overwrite.No }
                  | Failure(error, _, _) -> failwith error

              let makeSet items =
                  let wrapped = items |> List.map (fun e -> struct (e, lazy Unchecked.defaultof<STLComputedData>))
                  EntitySet<STLComputedData>(wrapped)

              let tpl =
                  parseEntity
                      "common/inline_scripts/wsg_test.txt"
                      (String.concat "\n"
                          [ "b = {"
                            "    prerequisites = { \"$WSG_PREREQ$\" }"
                            "    icon = \"$WSG_ICON$\""
                            "    title = \"$WSG_TITLE$\""
                            "    desc = \"$WSG_DESC$\""
                            "    name = \"$WSG_NAME$\""
                            "    log = \"$WSG_MSG$\""
                            "    unquoted = $WSG_OK$"
                            "}" ])

              let nonTemplate =
                  parseEntity
                      "events/non_tpl.txt"
                      "country_event = { icon = \"$ethic_authoritarian$\" }"

              let result =
                  CWTools.Validation.Stellaris.STLValidation.validateRedundantQuotedParameter
                      (makeSet [])
                      (makeSet [ tpl; nonTemplate ])

              let infos =
                  match result with
                  | OK -> []
                  | Invalid(_, es) -> es

              Expect.equal infos.Length 2 "only non-text pure quoted params in template folders should emit CW295"
              Expect.isTrue (infos |> List.forall (fun e -> e.code = "CW295" && e.severity = Severity.Information)) "CW295 must be Information severity" }

          test "CW296 enforces Stellaris 4.6 PostInit depths (effect 5, trigger 10, value 10) and cycles" {
              let parseEntity logicalpath text =
                  match CKParser.parseString text logicalpath with
                  | Success(statements, _, _) ->
                      let node = STLProcess.shipProcess.ProcessNode () "root" (mkZeroFile logicalpath) statements
                      { filepath = logicalpath
                        logicalpath = logicalpath
                        rawEntity = node
                        entity = node
                        validate = true
                        entityType = EntityType.Other
                        overwrite = Overwrite.No }
                  | Failure(error, _, _) -> failwith error

              let makeSet items =
                  let wrapped = items |> List.map (fun e -> struct (e, lazy Unchecked.defaultof<STLComputedData>))
                  EntitySet<STLComputedData>(wrapped)

              let eff6 =
                  parseEntity
                      "common/scripted_effects/deep.txt"
                      (String.concat "\n"
                          [ "e1 = { e2 = yes }"
                            "e2 = { e3 = yes }"
                            "e3 = { e4 = yes }"
                            "e4 = { e5 = yes }"
                            "e5 = { e6 = yes }"
                            "e6 = { }" ])

              let effCycle =
                  parseEntity
                      "common/scripted_effects/cycle.txt"
                      (String.concat "\n"
                          [ "ca = { cb = yes }"
                            "cb = { ca = yes }" ])

              let trig10 =
                  parseEntity
                      "common/scripted_triggers/ok10.txt"
                      (String.concat "\n"
                          [ "t1 = { t2 = yes }"
                            "t2 = { t3 = yes }"
                            "t3 = { t4 = yes }"
                            "t4 = { t5 = yes }"
                            "t5 = { t6 = yes }"
                            "t6 = { t7 = yes }"
                            "t7 = { t8 = yes }"
                            "t8 = { t9 = yes }"
                            "t9 = { t10 = yes }"
                            "t10 = { always = yes }" ])

              let sv11 =
                  parseEntity
                      "common/script_values/deep11.txt"
                      (String.concat "\n"
                          [ "v1 = { base = 1 add = value:v2 }"
                            "v2 = { base = 1 add = value:v3 }"
                            "v3 = { base = 1 add = value:v4 }"
                            "v4 = { base = 1 add = value:v5 }"
                            "v5 = { base = 1 add = value:v6 }"
                            "v6 = { base = 1 add = value:v7 }"
                            "v7 = { base = 1 add = value:v8 }"
                            "v8 = { base = 1 add = value:v9 }"
                            "v9 = { base = 1 add = value:v10 }"
                            "v10 = { base = 1 add = value:v11 }"
                            "v11 = { base = 1 }" ])

              let result =
                  CWTools.Validation.Stellaris.STLValidation.validateScriptedRecursionDepth
                      (makeSet [])
                      (makeSet [ eff6; effCycle; trig10; sv11 ])

              let errors =
                  match result with
                  | OK -> []
                  | Invalid(_, es) -> es

              Expect.isTrue (errors |> List.forall (fun e -> e.code = "CW296" && e.severity = Severity.Error)) "all CW296 findings must be Error"
              let msgs = errors |> List.map (fun e -> e.message)
              Expect.isTrue (msgs |> List.exists (fun m -> m.Contains("scripted_effect 'e1'") && m.Contains("depth 6"))) "e1 should exceed depth 5"
              Expect.isTrue (msgs |> List.exists (fun m -> m.Contains("recursive cycle"))) "cycle ca <-> cb should be reported"
              Expect.isFalse (msgs |> List.exists (fun m -> m.Contains("scripted_trigger 't1'"))) "10-level trigger chain must stay within limit"
              Expect.isTrue (msgs |> List.exists (fun m -> m.Contains("script_value 'v1'") && m.Contains("depth 11"))) "v1 should exceed depth 10" }

          test "CW297 isolates inline_script local scripted variables from caller and parent files" {
              let parseEntity logicalpath text =
                  match CKParser.parseString text logicalpath with
                  | Success(statements, _, _) ->
                      let node = STLProcess.shipProcess.ProcessNode () "root" (mkZeroFile logicalpath) statements
                      { filepath = logicalpath
                        logicalpath = logicalpath
                        rawEntity = node
                        entity = node
                        validate = true
                        entityType = EntityType.Other
                        overwrite = Overwrite.No }
                  | Failure(error, _, _) -> failwith error

              let makeSet items =
                  let wrapped = items |> List.map (fun e -> struct (e, lazy Unchecked.defaultof<STLComputedData>))
                  EntitySet<STLComputedData>(wrapped)

              let globals =
                  parseEntity
                      "common/scripted_variables/00_globals.txt"
                      "@global_cost = 100"

              let parentTpl =
                  parseEntity
                      "common/inline_scripts/test_parent.txt"
                      (String.concat "\n"
                          [ "@parent_local = 42"
                            "days = @parent_local"
                            "inline_script = test_child" ])

              let childTpl =
                  parseEntity
                      "common/inline_scripts/test_child.txt"
                      (String.concat "\n"
                          [ "count = @caller_local"
                            "bonus = @[ parent_local * 2 ]"
                            "ok_global = @global_cost"
                            "missing = @totally_missing" ])

              let hostRaw =
                  parseEntity
                      "common/megastructures/host.txt"
                      (String.concat "\n"
                          [ "@caller_local = 4"
                            "@scale_time_Annihilator = 1000"
                            "ms_test = {"
                            "  host_ok = @caller_local"
                            "  host_leak = @tpl_only_var"
                            "  inline_script = test_child"
                            "}" ])

              let tplWithOwnVar =
                  parseEntity
                      "common/inline_scripts/test_own.txt"
                      (String.concat "\n"
                          [ "@tpl_only_var = 7"
                            "own_ok = @tpl_only_var" ])

              let hostExpandedNode = STLProcess.shipProcess.ProcessNode () "root" (mkZeroFile "common/megastructures/host.txt") []
              let hostLocalDef =
                  Leaf("@caller_local", Value.Int 4, mkZeroFile "common/megastructures/host.txt", Operator.Equals)
              let hostLocalScaleDef =
                  Leaf("@scale_time_Annihilator", Value.Int 1000, mkZeroFile "common/megastructures/host.txt", Operator.Equals)
              let msNode = Node("ms_test", mkZeroFile "common/megastructures/host.txt")
              let hostOkLeaf = Leaf("host_ok", Value.String(StringResource.stringManager.InternIdentifierToken "@caller_local"), mkZeroFile "common/megastructures/host.txt", Operator.Equals)
              let hostLeakLeaf = Leaf("host_leak", Value.String(StringResource.stringManager.InternIdentifierToken "@tpl_only_var"), mkZeroFile "common/megastructures/host.txt", Operator.Equals)
              let expandedDynamicLeaf = Leaf("build_time", Value.String(StringResource.stringManager.InternIdentifierToken "@scale_time_Annihilator"), mkZeroFile "common/inline_scripts/test_child.txt", Operator.Equals)
              expandedDynamicLeaf.Trivia <- Some { originalSource = Some(mkZeroFile "common/megastructures/host.txt") }
              let expandedOwnDefLeaf = Leaf("@tpl_only_var", Value.Int 7, mkZeroFile "common/inline_scripts/test_own.txt", Operator.Equals)
              expandedOwnDefLeaf.Trivia <- Some { originalSource = Some(mkZeroFile "common/megastructures/host.txt") }
              let expandedOwnUseLeaf = Leaf("own_ok", Value.String(StringResource.stringManager.InternIdentifierToken "@tpl_only_var"), mkZeroFile "common/inline_scripts/test_own.txt", Operator.Equals)
              expandedOwnUseLeaf.Trivia <- Some { originalSource = Some(mkZeroFile "common/megastructures/host.txt") }
              msNode.AllArray <- [| LeafC hostOkLeaf; LeafC hostLeakLeaf; LeafC expandedDynamicLeaf; LeafC expandedOwnDefLeaf; LeafC expandedOwnUseLeaf |]
              hostExpandedNode.AllArray <- [| LeafC hostLocalDef; LeafC hostLocalScaleDef; NodeC msNode |]
              let host = { hostRaw with entity = hostExpandedNode }

              let result =
                  CWTools.Validation.Stellaris.STLValidation.validateVariables
                      (makeSet [])
                      (makeSet [ globals; parentTpl; childTpl; tplWithOwnVar; host ])

              let errors =
                  match result with
                  | OK -> []
                  | Invalid(_, es) -> es

              let cw297s = errors |> List.filter (fun e -> e.code = "CW297")
              let cw101s = errors |> List.filter (fun e -> e.code = "CW101")

              Expect.isTrue (cw297s |> List.forall (fun e -> e.severity = Severity.Error)) "all CW297 findings must be Error"
              let msgs297 = cw297s |> List.map (fun e -> e.message)
              Expect.isTrue (msgs297 |> List.exists (fun m -> m.Contains("@caller_local") && m.Contains("common/megastructures/host.txt"))) "child template referencing caller local var must emit CW297"
              Expect.isTrue (msgs297 |> List.exists (fun m -> m.Contains("@parent_local") && m.Contains("common/inline_scripts/test_parent.txt"))) "child template referencing parent template local var inside @[] must emit CW297"
              Expect.isTrue (msgs297 |> List.exists (fun m -> m.Contains("@scale_time_Annihilator") && m.Contains("common/megastructures/host.txt"))) "expanded dynamic @scale_time_$SHIP$ referencing host local var must emit CW297"
              Expect.isTrue (msgs297 |> List.exists (fun m -> m.Contains("@tpl_only_var") && m.Contains("common/inline_scripts/test_own.txt"))) "host referencing template-local var must emit CW297"
              Expect.isFalse (msgs297 |> List.exists (fun m -> m.Contains("@global_cost"))) "global scripted variable must remain allowed"
              Expect.equal cw101s.Length 1 "only truly undefined @totally_missing should emit CW101"
              Expect.stringContains cw101s.Head.message "@totally_missing" "CW101 must identify @totally_missing" }

          test "inline_script expansion resolves caller-local @var arguments without CW297 while flagging direct references" {
              let folder = Path.Combine(Path.GetTempPath(), "cwtools_inline_local_var_" + Guid.NewGuid().ToString("N"))
              try
                  let megaDir = Path.Combine(folder, "common", "megastructures")
                  let inlineDir = Path.Combine(folder, "common", "inline_scripts")
                  let varDir = Path.Combine(folder, "common", "scripted_variables")
                  Directory.CreateDirectory megaDir |> ignore
                  Directory.CreateDirectory inlineDir |> ignore
                  Directory.CreateDirectory varDir |> ignore

                  File.WriteAllText(
                      Path.Combine(varDir, "00_vars.txt"),
                      "@global_time = 500\n",
                      Encoding.UTF8)

                  File.WriteAllText(
                      Path.Combine(inlineDir, "ship_tpl.txt"),
                      (String.concat "\n"
                          [ "cost = $COST$"
                            "bonus = $BONUS$"
                            "global_time = @global_time"
                            "bad_direct = @scale_time_$SHIP$" ]),
                      Encoding.UTF8)

                  File.WriteAllText(
                      Path.Combine(megaDir, "shipyard.txt"),
                      (String.concat "\n"
                          [ "@local_cost = 250"
                            "@local_base = 10"
                            "@local_bonus = @[ local_base * 3 ]"
                            "@scale_time_Annihilator = 1000"
                            "test_mega = {"
                            "  inline_script = {"
                            "    script = ship_tpl"
                            "    COST = @local_cost"
                            "    BONUS = @local_bonus"
                            "    SHIP = Annihilator"
                            "  }"
                            "}" ]),
                      Encoding.UTF8)

                  let game =
                      STLGame(crossGameSettings<STLLookup> folder [] [| Lang.STL STLLang.English |]) :> IGame
                  let errors = game.ValidationErrors()
                  let cw297s = errors |> List.filter (fun e -> e.code = "CW297")
                  let msgs = cw297s |> List.map (fun e -> e.message)
                  Expect.isTrue (msgs |> List.exists (fun m -> m.Contains("@scale_time_Annihilator"))) "direct dynamic @scale_time_$SHIP$ referencing host local var must emit CW297"
                  Expect.isFalse (msgs |> List.exists (fun m -> m.Contains("@local_cost"))) "caller-local @var passed as parameter must resolve before substitution"
                  Expect.isFalse (msgs |> List.exists (fun m -> m.Contains("@local_bonus"))) "caller-local @[...] var passed as parameter must evaluate before substitution"
                  Expect.isFalse (msgs |> List.exists (fun m -> m.Contains("@global_time"))) "global scripted variable must remain valid"
              finally
                  try
                      if Directory.Exists folder then
                          Directory.Delete(folder, true)
                  with _ -> () } ]
