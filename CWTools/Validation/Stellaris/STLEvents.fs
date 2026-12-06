namespace CWTools.Validation.Stellaris

open CWTools.Validation
open CWTools.Validation.ValidationCore
open CWTools.Process
open CWTools.Process.ProcessCore
open CWTools.Utilities.Utils
open System
open QuickGraph
open CWTools.Common

module STLEventValidation =
    type 'a Node = 'a * 'a list
    type 'a Edge = 'a * 'a

    type 'a Graph = 'a list * 'a Edge list

    type 'a AdjacencyGraph = 'a Node list

    type Vertex<'a> = { string: 'a }

    let connectedComponents (g: 'a Graph) =
        match g with
        | _, [] -> []
        | _, es ->
            let edges =
                List.map ((fun x -> ({ string = fst x }, { string = snd x })) >> Edge<Vertex<'a>>) es

            let undirGraph = edges.ToUndirectedGraph()

            let algo =
                QuickGraph.Algorithms.ConnectedComponents.ConnectedComponentsAlgorithm(undirGraph)

            algo.Compute()

            let res =
                algo.Components
                |> Seq.groupBy (fun kv -> kv.Value)
                |> Seq.map (fun (_, vertices) -> vertices |> Seq.map (fun kv -> kv.Key) |> List.ofSeq)
                |> List.ofSeq

            res |> List.map (fun vs -> vs |> List.map (fun v -> v.string))

    let findAllReferencedEvents (projects: (Node * string) list) (event: Node) =
        let eventEffectKeys =
            [ "ship_event"
              "pop_event"
              "pop_group_event"
              "fleet_event"
              "pop_faction_event"
              "country_event"
              "planet_event"
              "colony_event"
              "carrier_event"
              "situation_event"
              "leader_event"
              "system_event"
              "starbase_event"
              "first_contact_event"
              "espionage_operation_event"
              "agreement_event"
              "astral_rift_event"
              "bypass_event"
              "observer_event"
              "cosmic_storm_event"
              "cosmic_storm_influence_field_event" ]

        let fNode =
            (fun (x: Node) children ->
                match x.Key with
                | k when eventEffectKeys |> List.exists (fun f -> f == k) -> x.TagText "id" :: children
                | _ -> children)

        let fpNode =
            (fun (x: Node) children ->
                match x.Key with
                | "enable_special_project" -> [ x.TagText "name" ]
                | _ -> children)

        let directCalls = event.Children |> List.collect (foldNode7 fNode) // |> List.fold (@) []
        let referencedProjects = event.Children |> List.collect (foldNode7 fpNode)
        //log "%s projs %A" (event.ID) referencedProjects
        let projectKeys =
            [ "on_success"
              "on_fail"
              "on_start"
              "on_progress_25"
              "on_progress_50"
              "on_progress_75" ]

        let getProjectTarget (n: Node) =
            n.Children
            |> List.filter (fun c -> List.contains c.Key projectKeys)
            |> List.collect (foldNode7 fNode)

        let projectTargets =
            projects
            |> List.filter (fun (_, pk) -> List.contains pk referencedProjects)
            |> List.collect (fun (p, _) -> getProjectTarget p)
        //log "%s proj targets %A" (event.ID) projectTargets
        directCalls @ projectTargets

    /// Substitute parameters in a string. Parameters are in the form $PARAM$ or $PARAM|default$
    let substituteParams = STLProcess.substituteParams
    let private eventTargetName = STLProcess.eventTargetName
    let findAllUsedEventTargetsWithParams = STLProcess.findAllUsedEventTargetsWithParams
    let findAllUsedEventTargets = STLProcess.findAllUsedEventTargets
    let findAllSavedEventTargetsWithParams = STLProcess.findAllSavedEventTargetsWithParams
    let findAllSavedEventTargets = STLProcess.findAllSavedEventTargets
    let findAllExistsEventTargetsWithParams = STLProcess.findAllExistsEventTargetsWithParams
    let findAllExistsEventTargets = STLProcess.findAllExistsEventTargets
    let findAllSavedGlobalEventTargets = STLProcess.findAllSavedGlobalEventTargets

    /// Local and global event targets saved by scripted-effect calls inside an
    /// arbitrary effect block, with call-site parameters substituted (e.g.
    /// `hire_effect = { GLOBAL_EVENT_TARGET = ganthuata }` where the callee does
    /// `save_global_event_target_as = $GLOBAL_EVENT_TARGET$`). Unresolved
    /// `$param$` placeholders are dropped.
    let findSubstitutedCallSaves (effectsByName: Map<_, ScriptedEffect>) (node: Node) =
        let substitutedSaves (callParams: (string * string) list) (effect: ScriptedEffect) =
            effect.SavedEventTargets @ effect.GlobalEventTargets
            |> List.map (substituteParams callParams)
            |> List.filter (fun target -> not (target.Contains("$")))

        let fNode =
            (fun (x: Node) children ->
                let leafCalls =
                    x.Values
                    |> List.collect (fun l ->
                        match Map.tryFind l.KeyId.lower effectsByName with
                        | Some e -> substitutedSaves [] e
                        | None -> [])

                let nodeCalls =
                    x.Nodes
                    |> Seq.collect (fun n ->
                        match Map.tryFind n.KeyId.lower effectsByName with
                        | Some e ->
                            let callParams =
                                n.Values |> List.map (fun l -> ("$" + l.Key + "$", l.ValueText))

                            substitutedSaves callParams e
                        | None -> [])
                    |> List.ofSeq

                leafCalls @ nodeCalls @ children)

        node |> (foldNode2 fNode (@) []) |> Set.ofList

    let private buildEffectsFirstByLower (effects: ScriptedEffect list) =
        let d = System.Collections.Generic.Dictionary<int, ScriptedEffect>()
        for eff in effects do
            if not (d.ContainsKey eff.Name.lower) then
                d.[eff.Name.lower] <- eff
        d

    let private addScriptedEffectTargetsWithDict
        (effectsFirstByLower: System.Collections.Generic.Dictionary<int, ScriptedEffect>)
        (((eid, e), s, u, r, x): (string * Node) * Set<string> * Set<string> * string list * Set<string>)
        =
        let extractCallParams (callNode: Node) =
            let leaves = callNode.Leaves
            if leaves.Length = 0 then
                []
            else
                let mutable acc = []
                for i = leaves.Length - 1 downto 0 do
                    let l = leaves.[i]
                    acc <- ("$" + l.Key + "$", l.ValueText) :: acc
                acc

        let addTargets (callParams: (string * string) list) (effect: ScriptedEffect) (savedSet: Set<string>, usedSet: Set<string>) =
            let mutable sAcc = savedSet
            for target in effect.SavedEventTargets do
                let resolved = if List.isEmpty callParams then target else substituteParams callParams target
                if resolved.IndexOf('$') < 0 then
                    sAcc <- Set.add resolved sAcc

            let mutable uAcc = usedSet
            for target in effect.UsedEventTargets do
                let resolved = (if List.isEmpty callParams then target else substituteParams callParams target) |> eventTargetName
                if resolved.IndexOf('$') < 0 then
                    uAcc <- Set.add resolved uAcc

            sAcc, uAcc

        let mutable s2 = s
        let mutable u2 = u

        let rec visit (node: Node) =
            let leaves = node.Leaves
            let nodes = node.Nodes

            for i = 0 to leaves.Length - 1 do
                let leaf = leaves.[i]
                match effectsFirstByLower.TryGetValue leaf.KeyId.lower with
                | true, eff when not (List.isEmpty eff.SavedEventTargets && List.isEmpty eff.UsedEventTargets) ->
                    let mutable callParams = []
                    let mutable j = 0
                    let mutable found = false
                    while not found && j < nodes.Length do
                        if nodes.[j].KeyId.lower = leaf.KeyId.lower then
                            callParams <- extractCallParams nodes.[j]
                            found <- true
                        j <- j + 1
                    let ns, nu = addTargets callParams eff (s2, u2)
                    s2 <- ns
                    u2 <- nu
                | _ -> ()

            match effectsFirstByLower.TryGetValue node.KeyId.lower with
            | true, eff when not (List.isEmpty eff.SavedEventTargets && List.isEmpty eff.UsedEventTargets) ->
                let ns, nu = addTargets (extractCallParams node) eff (s2, u2)
                s2 <- ns
                u2 <- nu
            | _ -> ()

            for i = 0 to nodes.Length - 1 do
                visit nodes.[i]

        visit e
        ((eid, e), s2, u2, r, x)

    let addScriptedEffectTargets
        (effects: ScriptedEffect list)
        (item: (string * Node) * Set<string> * Set<string> * string list * Set<string>)
        =
        addScriptedEffectTargetsWithDict (buildEffectsFirstByLower effects) item

    let private addSystemInitializerWithDict
        (sinitDict: System.Collections.Generic.Dictionary<string, Node>)
        (sinitTargetsCache: System.Collections.Generic.Dictionary<Node, Set<string> * Set<string>>)
        (((eid, e), s, u, r, x): (string * Node) * Set<string> * Set<string> * string list * Set<string>)
        =
        let mutable s2 = s
        let mutable u2 = u

        let rec visit (node: Node) =
            if node.Key = "spawn_system" then
                let initializer = node.TagText "initializer"
                match sinitDict.TryGetValue initializer with
                | true, sys ->
                    let sysSaved, sysUsed =
                        match sinitTargetsCache.TryGetValue sys with
                        | true, cached -> cached
                        | false, _ ->
                            let computed = findAllSavedEventTargets sys, findAllUsedEventTargets sys
                            sinitTargetsCache.[sys] <- computed
                            computed
                    s2 <- Set.union s2 sysSaved
                    u2 <- Set.union u2 sysUsed
                | false, _ -> ()

            let nodes = node.Nodes
            for i = 0 to nodes.Length - 1 do
                visit nodes.[i]

        visit e
        ((eid, e), s2, u2, r, x)

    let addSystemInitializer
        (sinits: Node list)
        (item: (string * Node) * Set<string> * Set<string> * string list * Set<string>)
        =
        let d = System.Collections.Generic.Dictionary<string, Node>(StringComparer.OrdinalIgnoreCase)
        for f in sinits do
            if not (d.ContainsKey f.Key) then
                d.[f.Key] <- f
        addSystemInitializerWithDict d (System.Collections.Generic.Dictionary<Node, Set<string> * Set<string>>(HashIdentity.Reference)) item

    let checkEventChain
        (effects: ScriptedEffect list)
        (sinits: Node list)
        (projects: (Node * string) list)
        (globals: Set<string>)
        (events: Node list)
        =
        let effectsFirstByLower = buildEffectsFirstByLower effects
        let sinitDict = System.Collections.Generic.Dictionary<string, Node>(StringComparer.OrdinalIgnoreCase)
        for f in sinits do
            if not (sinitDict.ContainsKey f.Key) then
                sinitDict.[f.Key] <- f
        let sinitTargetsCache = System.Collections.Generic.Dictionary<Node, Set<string> * Set<string>>(HashIdentity.Reference)

        let filterParams = Set.filter (fun (s: string) -> s.IndexOf('$') < 0)
        let mutable current =
            events
            |> List.map (fun e ->
                ((e.TagText "id", e),
                 findAllSavedEventTargets e |> filterParams,
                 findAllUsedEventTargets e |> filterParams,
                 findAllReferencedEvents projects e,
                 findAllExistsEventTargets e |> filterParams)
                |> addScriptedEffectTargetsWithDict effectsFirstByLower
                |> addSystemInitializerWithDict sinitDict sinitTargetsCache
                |> fun (ev, s, u, r, x) -> ev, s, s, Set.difference u s, r, x, x)

        let mutable i = 0

        let step es =
            i <- i + 1
            let byId = System.Collections.Generic.Dictionary<string, Set<string> * Set<string>>(StringComparer.Ordinal)
            for ((e2id, _), _, _, u2, _, _, x2) in current do
                if not (byId.ContainsKey e2id) then
                    byId.[e2id] <- (u2, x2)

            let mutable changed = false
            let next =
                es
                |> List.map (fun ((e, os, s, u, r, ox, x) as item) ->
                    if List.isEmpty r then
                        item
                    else
                        let mutable req = u
                        let mutable allExists = x
                        let inter = ResizeArray<Set<string> * Set<string>>()
                        for refId in r do
                            match byId.TryGetValue refId with
                            | true, ((u2, x2) as pair) ->
                                req <- Set.union req u2
                                allExists <- Set.union allExists (Set.union u2 x2)
                                inter.Add(pair)
                            | false, _ -> ()

                        let nextU = Set.difference req os
                        let mutable nextX = allExists
                        for k = 0 to inter.Count - 1 do
                            let u2, x2 = inter.[k]
                            for nx in u2 do
                                if not (Set.contains nx x2) then
                                    nextX <- Set.remove nx nextX
                        let finalX = Set.union x nextX
                        if nextU <> u || finalX <> x then
                            changed <- true
                            e, os, s, nextU, r, ox, finalX
                        else
                            item)

            current <- next
            not changed || i > 100

        while not (step current) do
            ()
        //current |> List.iter (fun (e, s, u, r) -> log "event %s has %A and needs %A" (e.ID) s u)

        // let getSourceSetTargets (ids : string list) =
        //     let inner = (fun (x : string) -> current |> List.pick (fun (e2, s2, _, _) -> if e2.ID = x then Some (s2) else None))
        //     match ids with
        //     |[] -> Set.empty
        //     | xs -> xs |> List.map inner |> List.reduce (Set.intersect)
        let getSourceSetTargets (id: string) =
            let inner =
                (fun (x: string) ->
                    current
                    |> List.choose (fun ((e2id, e2), _, s2, _, r2, _, _) ->
                        if List.contains x r2 && e2id <> x then Some s2 else None))

            inner id

        let getSourceExistsTargets (id: string) =
            let inner =
                (fun (x: string) ->
                    current
                    |> List.choose (fun ((e2id, e2), _, _, _, r2, _, x2) ->
                        if List.contains x r2 && e2id <> x then Some x2 else None))

            inner id

        let downOptimistic ((eid, e): string * Node, os, s, u, r, ox, x) =
            (eid, e),
            os,
            Set.union
                os
                (getSourceSetTargets eid
                 |> (fun f ->
                     if List.isEmpty f then
                         Set.empty
                     else
                         List.reduce Set.union f)),
            u,
            r,
            ox,
            //x
            Set.union
                x
                (getSourceExistsTargets eid
                 |> (fun f ->
                     if List.isEmpty f then
                         Set.empty
                     else
                         List.reduce Set.union f))

        let mutable i = 0

        let step es =
            //log "%A" current
            i <- i + 1
            let before = current
            current <- es |> List.map downOptimistic
            current = before || i > 100

        while not (step current) do
            ()

        let downPessimistic ((eid, e): string * Node, os, s, u, r, ox, x) =
            (eid, e),
            os,
            Set.union
                os
                (getSourceSetTargets eid
                 |> (fun f ->
                     if List.isEmpty f then
                         Set.empty
                     else
                         List.reduce Set.intersect f)),
            u,
            r,
            ox,
            //x
            Set.union
                x
                (getSourceExistsTargets eid
                 |> (fun f ->
                     if List.isEmpty f then
                         Set.empty
                     else
                         List.reduce Set.intersect f))

        let mutable i = 0

        let step es =
            //log "%A" i
            i <- i + 1
            let before = current
            current <- es |> List.map downPessimistic
            current = before || i > 100

        while not (step current) do
            ()
        //current |> List.iter (fun (e, s, u, r) -> log "event %s has %A and needs %A" (e.ID) s u)
        // current |> List.iter (fun (e, s, u, r) -> log "event %s is missing %A" (e.ID) (Set.difference u s))
        // current |> List.iter (fun (e, os, s, u, r, ox, x) -> log "%s %A %A %A %A" e.ID s u r x;)

        let globalDynamicPrefixes =
            let trie = CWTools.Utilities.Utils2.PrefixOptimisedStringSet()
            globals |> Set.iter (fun (t: string) ->
                let atIdx = t.IndexOf('@')
                if atIdx > 0 then trie.Add(t.Substring(0, atIdx))
            )
            trie

        let matchesDynamicPrefix (usedTarget: string) (local1: Set<string>) (local2: Set<string>) =
            let matched = globalDynamicPrefixes.LongestPrefixMatch(usedTarget.AsSpan())
            if not (String.IsNullOrEmpty matched) && usedTarget.Length > matched.Length then true
            else
                let hasIn (set: Set<string>) =
                    set |> Set.exists (fun (t: string) ->
                        let atIdx = t.IndexOf('@')
                        atIdx > 0
                        && usedTarget.Length > atIdx
                        && usedTarget.AsSpan().StartsWith(t.AsSpan(0, atIdx), StringComparison.OrdinalIgnoreCase))
                hasIn local1 || hasIn local2

        let computeUnresolvedParts (s: Set<string>) (x: Set<string>) (u: Set<string>) =
            if u.IsEmpty then Set.empty
            else
                u |> Set.filter (fun usedTarget ->
                    not (globals.Contains usedTarget || s.Contains usedTarget || x.Contains usedTarget || matchesDynamicPrefix usedTarget s x))

        let missing =
            current
            |> List.filter (fun (e, os, s, u, r, ox, x) ->
                not (computeUnresolvedParts s x u |> Set.isEmpty))

        let maybeMissing =
            current
            |> List.filter (fun (e, os, s, u, r, ox, x) ->
                not (computeUnresolvedParts s Set.empty u |> Set.isEmpty)
                && (computeUnresolvedParts s x u |> Set.isEmpty))

        let createError ((eid, e): string * Node, os, s, u, _, _, x) =
            let needed = computeUnresolvedParts s x u |> Set.toList |> String.concat ", "
            Invalid(Guid.NewGuid(), [ inv (ErrorCodes.UnsavedEventTarget eid needed) e ])

        let createWarning ((eid, e): string * Node, os, s, u, _, _, _) =
            let needed = computeUnresolvedParts s Set.empty u |> Set.toList |> String.concat ", "
            Invalid(Guid.NewGuid(), [ inv (ErrorCodes.MaybeUnsavedEventTarget eid needed) e ])

        missing <&!&> createError <&&> (maybeMissing <&!&> createWarning)



    let getEventChains: LookupValidator<_> =
        fun lu os es ->
            let reffects = lu.effects
            // 过滤掉 inline_scripts 目录中的文件，因为这些模板文件包含未替换的参数（如 $CURRENT$）
            // 它们会在被调用者展开时进行参数替换，不应作为独立事件进行验证
            let events =
                es.GlobMatchChildren("**/events/*.txt")
                |> List.filter (fun e ->
                    let pos = e.Position
                    not (pos.FileName.Contains("inline_scripts")))
            let eids = events |> List.map (fun e -> e.TagText "id", e) |> Map.ofList

            let projects =
                os.GlobMatchChildren("**/common/special_projects/*.txt")
                @ es.GlobMatchChildren("**/common/special_projects/*.txt")

            let projectsWithTags = projects |> List.map (fun p -> p, p.TagText("key"))

            let eventIds =
                events |> List.map (fun f -> f.TagText "id")

            let chainIds =
                events
                |> List.collect (fun event ->
                    findAllReferencedEvents projectsWithTags event
                    |> List.map (fun f -> event.TagText "id", f))
                |> List.filter (fun (_, f) -> Map.containsKey f eids)
                //|> (fun f -> log "%A" f; f)
                |> List.collect (fun (s, t) -> [ s, t; t, s ])
                //|> (fun f -> log "%A" f; f)
                //|> (fun es -> (graph2AdjacencyGraph (eventIds, es)))
                |> (fun es -> (eventIds, es))
                |> connectedComponents
                //|> (fun f -> log "%A" f; f)

            let idsInChains =
                chainIds |> List.collect id |> Set.ofList

            let singletonChainIds =
                eventIds
                |> List.filter (fun eventId -> not (idsInChains.Contains eventId))
                |> List.map (fun eventId -> [ eventId ])

            let chains =
                (chainIds @ singletonChainIds)
                |> List.map (fun set -> set |> List.map (fun event -> eids.[event]))

            if chains |> List.isEmpty then
                OK
            else
                let seffects =
                    reffects
                    |> List.choose (function
                        | :? ScriptedEffect as e -> Some e
                        | _ -> None)

                let effects = os.AllEffects @ es.AllEffects

                let globalScriptedEffects =
                    seffects |> List.collect (fun se -> se.GlobalEventTargets) |> Set.ofList

                // Global targets are workspace-wide once saved anywhere; scan raw mod trees too,
                // not just EffectBlocks, so saves under scope guards (owner? = { ... }) aren't missed.
                let globalSaveSources =
                    effects
                    @ events
                    @ es.GlobMatchChildren("**/common/**/*.txt")

                let globalSavedTargets =
                    globalSaveSources
                    |> List.map findAllSavedGlobalEventTargets
                    |> List.fold Set.union Set.empty

                // Also collect ALL save_event_target_as from all effect blocks in the workspace.
                // This prevents false positives when targets are set in on_actions, decisions,
                // scripted effects, or events outside the current chain.
                let allSavedTargets =
                    effects
                    |> List.map findAllSavedEventTargets
                    |> List.fold Set.union Set.empty

                // Saves performed through parameterised scripted-effect calls anywhere
                // in the workspace (local and global), substituted with each call
                // site's arguments — e.g. `hire_effect = { GLOBAL_EVENT_TARGET = x }`
                // where the callee does `save_global_event_target_as = $GLOBAL_EVENT_TARGET$`.
                let effectsByName =
                    seffects |> List.map (fun se -> se.Name.lower, se) |> Map.ofList

                let substitutedCallSaves =
                    effects
                    |> List.map (findSubstitutedCallSaves effectsByName)
                    |> List.fold Set.union Set.empty

                let globals =
                    Set.union globalScriptedEffects globalSavedTargets
                    |> Set.union allSavedTargets
                    |> Set.union substitutedCallSaves

                let sinits =
                    os.GlobMatchChildren("**\\common\\solar_system_initializers\\**\\*.txt")
                    @ es.GlobMatchChildren("**\\common\\solar_system_initializers\\**\\*.txt")
                //log "%s" (globals |> Set.toList |> String.concat ", ")
                let filteredChains =
                    chains |> List.choose (fun c -> if c.Length > 500 then None else Some c)

                filteredChains <&!!&> checkEventChain seffects sinits projectsWithTags globals
