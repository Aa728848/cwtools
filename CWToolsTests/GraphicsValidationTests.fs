module GraphicsValidationTests

open Expecto
open FParsec
open CWTools
open CWTools.Common
open CWTools.Common.STLConstants
open CWTools.Games
open CWTools.Games.Stellaris
open CWTools.Parser
open CWTools.Process
open CWTools.Utilities.Position
open CWTools.Utilities.Utils
open CWTools.Validation
open CWTools.Validation.Stellaris

let private makeEntity entityType logicalpath text =
    match CKParser.parseString text logicalpath with
    | Success(statements, _, _) ->
        let node = STLProcess.shipProcess.ProcessNode () "root" (mkZeroFile logicalpath) statements

        { filepath = logicalpath
          logicalpath = logicalpath
          rawEntity = node
          entity = node
          validate = true
          entityType = entityType
          overwrite = Overwrite.No }
    | Failure(error, _, _) -> failwith error

let private makeSet entities =
    entities
    |> List.map (fun entity ->
        struct (
            entity,
            lazy (STLComputedData(None, None, None, false, None, None, None))
        ))
    |> EntitySet

[<Tests>]
let graphicalCultureFallbackChainTests =
    testList
        "graphical culture fallback chains"
        [ testCase "preserves acyclic fallback order" <| fun _ ->
              let resolved =
                  Graphics.resolveGraphicalCultureFallbacks
                      [ "child", "parent"
                        "parent", "root"
                        "root", "" ]

              Expect.equal
                  resolved
                  [ "child", [ "parent"; "root" ]
                    "parent", [ "root" ]
                    "root", [] ]
                  "every distinct fallback should remain in resolution order"

          testCase "terminates on a self-referential fallback" <| fun _ ->
              let resolved =
                  Graphics.resolveGraphicalCultureFallbacks [ "biogenesis_fe", "biogenesis_fe" ]

              Expect.equal
                  resolved
                  [ "biogenesis_fe", [] ]
                  "a culture must not list itself as its own fallback"

          testCase "terminates on a multi-culture cycle" <| fun _ ->
              let resolved =
                  Graphics.resolveGraphicalCultureFallbacks
                      [ "alpha", "beta"
                        "beta", "gamma"
                        "gamma", "beta" ]

              Expect.equal
                  resolved
                  [ "alpha", [ "beta"; "gamma" ]
                    "beta", [ "gamma" ]
                    "gamma", [ "beta" ] ]
                  "each unique fallback should appear once before the cycle closes" ]

[<Tests>]
let graphicalCultureValidatorCycleTests =
    let oldEntities () =
        let cultures =
            makeEntity
                EntityType.GraphicalCulture
                "mod/common/graphical_culture/zofe_graphical_culture.txt"
                "biogenesis_fe = { fallback = biogenesis_fe }"

        let assets =
            makeEntity
                EntityType.GfxAsset
                "mod/gfx/models/entities/cycle_test.asset"
                "biogenesis_fe_entity = { name = biogenesis_fe_entity }\n\
                 test_ship_size_entity = { name = test_ship_size_entity }\n\
                 test_component_entity = { name = test_component_entity }"

        makeSet [ cultures; assets ]

    testSequenced
    <| testList
        "graphical culture validators tolerate fallback cycles"
        [ testCase "section graphics ignore a self fallback once an asset matches" <| fun _ ->
              let shipSizes =
                  makeEntity
                      EntityType.ShipSizes
                      "mod/common/ship_sizes/cycle_test.txt"
                      "test_ship_size = { graphical_culture = biogenesis_fe }"

              let result = Graphics.valSectionGraphics (oldEntities ()) (makeSet [ shipSizes ])
              Expect.equal result OK "a matching asset must validate without expanding an infinite fallback chain"

          testCase "component graphics ignore a self fallback once an asset matches" <| fun _ ->
              let components =
                  makeEntity
                      EntityType.ComponentTemplates
                      "mod/common/component_templates/cycle_test.txt"
                      "test_component = { entity = test_component_entity }"

              let result = Graphics.valComponentGraphics (oldEntities ()) (makeSet [ components ])
              Expect.equal result OK "a matching component asset must validate without expanding an infinite fallback chain"

          testCase "megastructure graphics terminate for self fallback and still report missing assets" <| fun _ ->
              let validMega =
                  makeEntity
                      EntityType.Megastructures
                      "mod/common/megastructures/cycle_test.txt"
                      "test_mega = { entity = biogenesis_fe_entity }"

              Expect.equal
                  (Graphics.valMegastructureGraphics (oldEntities ()) (makeSet [ validMega ]))
                  OK
                  "a matching megastructure asset must validate"

              let missingMega =
                  makeEntity
                      EntityType.Megastructures
                      "mod/common/megastructures/cycle_missing_test.txt"
                      "missing_mega = { entity = missing_entity }"

              match Graphics.valMegastructureGraphics (oldEntities ()) (makeSet [ missingMega ]) with
              | Invalid(_, errors) ->
                  Expect.exists errors (fun error -> error.code = "CW233") "a missing entity asset should still be reported"
              | OK -> failtest "a missing megastructure entity asset should produce CW233" ]
