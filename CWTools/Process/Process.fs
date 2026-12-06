namespace CWTools.Process

open System
open CWTools.Common.STLConstants
open CWTools.Parser.Types
open CWTools.Utilities.Position
open CWTools.Utilities.Utils
open CWTools.Utilities
open CWTools.Common.NewScope


module List =
    let replace f sub xs =
        let rec finish acc =
            function
            | [] -> acc
            | x :: xs -> finish (x :: acc) xs

        let rec search acc =
            function
            | [] -> None
            | x :: xs ->
                if f x then
                    Some(finish ((sub x) :: xs) acc)
                else
                    search (x :: acc) xs

        search [] xs

    let replaceOrAdd f sub add xs =
        let result = replace f sub xs

        match result with
        | Some ls -> ls
        | None -> add :: xs

type Trivia = { originalSource: range option }

type IKeyPos =
    abstract member Key: string
    abstract member KeyId: StringTokens
    abstract member Position: range
    abstract member Trivia: Trivia option with get, set

type IClause =
    inherit IKeyPos
    abstract member Nodes: Node seq
    abstract member LeafValues: LeafValue seq
    abstract member Leaves: Leaf seq
    abstract member ValueClauses: ValueClause seq
    abstract member AllArray: Child array
    abstract member Clauses: IClause seq
    abstract member ClauseList: IClause list
    abstract member Tag: string -> Value option
    abstract member TagText: string -> string

and [<Sealed>] Leaf =
    val mutable KeyId: StringTokens
    // val mutable Key : string
    val mutable private _valueId: StringTokens
    val mutable private _value: Value
    val mutable Position: range
    val mutable Operator: Operator
    val mutable Trivia: Trivia option

    member this.Key
        with get () =
            let s = StringResource.stringManager.GetStringForID(this.KeyId.normal)
            if s.Length > 0 && (s.[0] = '"' || s.[s.Length - 1] = '"') then s.Trim quoteChar else s
        and set value = this.KeyId <- StringResource.stringManager.InternIdentifierToken(value)

    member this.ValueId = this._valueId

    static member internal InternValueToken(value: Value) : StringTokens =
        match value with
        | Value.String tok -> tok
        | Value.Bool b -> StringResource.stringManager.GetBoolToken(b)
        | _ -> StringResource.stringManager.InternIdentifierToken(value.ToString())

    member this.Value
        with get () = this._value
        and set value =
            this._value <- value
            this._valueId <- Leaf.InternValueToken(value)

    member this.ValueText =
        let s = StringResource.stringManager.GetStringForID(this.ValueId.normal)
        if s.Length > 0 && (s.[0] = '"' || s.[s.Length - 1] = '"') then s.Trim quoteChar else s

    member this.ToRaw =
        KeyValue(PosKeyValue(this.Position, KeyValueItem(Key(this.Key), this.Value, this.Operator)))

    internal new(keyId: StringTokens, valueId: StringTokens, value: Value, pos: range, op: Operator, trivia: Trivia option) =
        { KeyId = keyId
          _valueId = valueId
          _value = value
          Position = pos
          Operator = op
          Trivia = trivia }

    new(key: string, value: Value, pos: range, op: Operator) =
        { KeyId = StringResource.stringManager.InternIdentifierToken(key)
          _valueId = Leaf.InternValueToken(value)
          _value = value
          Position = pos
          Operator = op
          Trivia = None }

    new(keyvalueitem: KeyValueItem, ?pos: range) =
        let (KeyValueItem(key, value, op)) = keyvalueitem
        Leaf(key, value, pos |> Option.defaultValue range.Zero, op)

    static member Create key value = LeafC(Leaf(key, value))

    interface IKeyPos with
        member this.Key = this.Key
        member this.KeyId = this.KeyId
        member this.Position = this.Position

        member this.Trivia
            with get () = this.Trivia
            and set v = this.Trivia <- v

and [<Sealed>] LeafValue(value: Value, ?pos: range) =
    member val Trivia: Trivia option = None with get, set
    member val ValueId = Leaf.InternValueToken(value) with get, set
    member val private _value = value with get, set

    member this.Value
        with get () = this._value
        and set value =
            this._value <- value
            this.ValueId <- Leaf.InternValueToken(value)

    member this.ValueText =
        let s = StringResource.stringManager.GetStringForID(this.ValueId.normal)
        if s.Length > 0 && (s.[0] = '"' || s.[s.Length - 1] = '"') then s.Trim quoteChar else s

    member this.Key =
        let s = StringResource.stringManager.GetStringForID(this.ValueId.normal)
        if s.Length > 0 && (s.[0] = '"' || s.[s.Length - 1] = '"') then s.Trim quoteChar else s

    member val Position = defaultArg pos range.Zero
    member this.ToRaw = Value(this.Position, this._value)
    static member Create value = LeafValue value

    interface IKeyPos with
        member this.Key = this.Key
        member this.KeyId = this.ValueId
        member this.Position = this.Position

        member this.Trivia
            with get () = this.Trivia
            and set v = this.Trivia <- v


and Child =
    | NodeC of node: Node
    | LeafC of leaf: Leaf
    | CommentC of comment: Comment
    | LeafValueC of leafvalue: LeafValue
    | ValueClauseC of valueclause: ValueClause

and [<Sealed>] ValueClause(keys: Value[], pos: range) =
    static let extractNodes (snapshot: Child array) : Node array =
        if snapshot.Length = 0 then Array.empty
        else
            let mutable count = 0
            for i = 0 to snapshot.Length - 1 do
                match snapshot.[i] with | NodeC _ -> count <- count + 1 | _ -> ()
            if count = 0 then Array.empty
            else
                let arr = Array.zeroCreate<Node> count
                let mutable pos = 0
                for i = 0 to snapshot.Length - 1 do
                    match snapshot.[i] with | NodeC n -> arr.[pos] <- n; pos <- pos + 1 | _ -> ()
                arr

    static let extractLeaves (snapshot: Child array) : Leaf array =
        if snapshot.Length = 0 then Array.empty
        else
            let mutable count = 0
            for i = 0 to snapshot.Length - 1 do
                match snapshot.[i] with | LeafC _ -> count <- count + 1 | _ -> ()
            if count = 0 then Array.empty
            else
                let arr = Array.zeroCreate<Leaf> count
                let mutable pos = 0
                for i = 0 to snapshot.Length - 1 do
                    match snapshot.[i] with | LeafC l -> arr.[pos] <- l; pos <- pos + 1 | _ -> ()
                arr

    let mutable _keys =
        if keys.Length = 0 then Array.empty
        else keys |> Array.map Leaf.InternValueToken

    let mutable all: Child array = Array.empty
    let mutable _leaves: Leaf array | null = null
    let mutable _nodes: Node array | null = null

    let reset () = _leaves <- null; _nodes <- null
    let nodes () =
        let cached = _nodes
        if not (isNull cached) then cached else let r = extractNodes all in _nodes <- r; r
    let leaves () =
        let cached = _leaves
        if not (isNull cached) then cached else let r = extractLeaves all in _leaves <- r; r

    static member internal ExtractNodes(snapshot: Child array) : Node array = extractNodes snapshot
    static member internal ExtractLeaves(snapshot: Child array) : Leaf array = extractLeaves snapshot

    static member internal BothFind (x: string) =
        function | NodeC n when n.Key == x -> true | LeafC l when l.Key == x -> true | _ -> false

    static member internal ValueToTagText = function | QString s -> s.GetString() | s -> s.ToString()

    static member internal TryFindTag (x: string) (leaves: Leaf array) =
        let mutable i = 0
        let mutable res = None
        while res.IsNone && i < leaves.Length do
            let l = leaves.[i]
            if l.Key == x then res <- Some l.Value
            i <- i + 1
        res

    static member internal TryFindChild (x: string) (nodes: Node array) =
        let mutable i = 0
        let mutable res = None
        while res.IsNone && i < nodes.Length do
            let c = nodes.[i]
            if c.Key == x then res <- Some c
            i <- i + 1
        res

    static member internal FilterLeafs (x: string) (leaves: Leaf array) =
        leaves |> Array.filter (fun l -> l.Key == x) |> Array.toSeq

    static member internal FilterTagsArray (x: string) (leaves: Leaf array) =
        leaves |> Array.choose (fun l -> if l.Key == x then Some l.Value else None)

    static member internal FilterChilds (x: string) (nodes: Node array) =
        nodes |> Array.filter (fun c -> c.Key == x) |> Array.toSeq

    static member internal RawChildren (all: Child array) : Statement list =
        let children = ResizeArray<Statement>(all.Length)
        for i = 0 to all.Length - 1 do
            match all.[i] with
            | CommentC c -> children.Add(CommentStatement c)
            | NodeC n -> children.Add(n.ToRaw)
            | LeafValueC lv -> children.Add(lv.ToRaw)
            | LeafC l -> children.Add(l.ToRaw)
            | ValueClauseC vc ->
                for k in vc.Keys do children.Add(Value(range.Zero, Value.String k))
                children.Add(Value(vc.Position, Value.Clause vc.ToRaw))
        List.ofSeq children

    new() = ValueClause([||], range.Zero)

    member val Position = pos
    member val Scope: Scope = scopeManager.AnyScope with get, set
    member val Trivia: Trivia option = None with get, set
    member _.AllChildren = all |> ResizeArray<Child>

    member _.AllChildren
        with set (value: ResizeArray<Child>) =
            all <- (value |> Seq.toArray)
            reset ()

    member _.AllArray = all

    member _.AllArray
        with set value =
            all <- value
            reset ()

    member this.All = all |> List.ofSeq

    member this.All
        with set (value: Child list) =
            all <- (value |> List.toArray)
            reset ()

    member _.Nodes = nodes ()

    member _.Children = nodes () |> Array.toList

    member _.Leaves = leaves ()

    member _.Values = leaves () |> Array.toList

    member this.Comments =
        seq {
            for child in all do
                match child with
                | CommentC comment -> yield comment
                | _ -> ()
        }

    member this.LeafValues =
        seq {
            for child in all do
                match child with
                | LeafValueC leafValue -> yield leafValue
                | _ -> ()
        }

    member this.ValueClauses =
        seq {
            for child in all do
                match child with
                | ValueClauseC valueClause -> yield valueClause
                | _ -> ()
        }

    member this.Clauses =
        seq {
            for child in all do
                match child with
                | ValueClauseC vc -> yield vc :> IClause
                | NodeC n -> yield n :> IClause
                | _ -> ()
        }

    member this.Has x = all |> Array.exists (ValueClause.BothFind x)
    member _.Tag x = ValueClause.TryFindTag x (leaves ())
    member _.Leafs x = ValueClause.FilterLeafs x (leaves ())
    member _.Tags x = ValueClause.FilterTagsArray x (leaves ()) |> Array.toSeq
    member this.TagText x = this.Tag x |> Option.map ValueClause.ValueToTagText |> Option.defaultValue ""
    member this.TagsText x = this.Tags x |> Seq.map ValueClause.ValueToTagText
    member this.SetTag x v =
        this.All <- this.AllChildren |> List.ofSeq |> List.replaceOrAdd (ValueClause.BothFind x) (fun _ -> v) v
    member this.Child x = ValueClause.TryFindChild x (nodes ())
    member this.Childs x = ValueClause.FilterChilds x (nodes ())

    member this.FirstKey =
        if _keys.Length > 0 then Some(StringResource.stringManager.GetStringForID _keys.[0].normal) else None

    member this.FirstKeyId = if _keys.Length > 0 then Some _keys.[0] else None

    member this.SecondKey =
        if _keys.Length > 1 then Some(StringResource.stringManager.GetStringForID _keys.[1].normal) else None

    member _.Keys
        with get () = _keys
        and set value = _keys <- value

    member this.ToRaw: Statement list = ValueClause.RawChildren this.AllArray

    static member Create() = ValueClause()

    interface IKeyPos with
        member this.Key = this.FirstKey |> Option.defaultValue "clause"

        member this.KeyId =
            this.FirstKeyId
            |> Option.defaultValue (StringResource.stringManager.InternIdentifierToken(""))

        member this.Position = this.Position

        member this.Trivia
            with get () = this.Trivia
            and set v = this.Trivia <- v

    interface IClause with
        member this.Nodes = this.Nodes
        member this.Leaves = this.Leaves
        member this.LeafValues = this.LeafValues
        member this.ValueClauses = this.ValueClauses
        member this.AllArray = this.AllArray
        member this.Clauses = this.Clauses
        member this.ClauseList = this.Clauses |> List.ofSeq
        member this.TagText x = this.TagText x
        member this.Tag x = this.Tag x


and [<Sealed>] Node private (keyId: StringTokens, pos: range) =
    let bothFindId (x: StringLowerToken) =
        function
        | NodeC n when n.KeyId.lower = x -> true
        | LeafC l when l.KeyId.lower = x -> true
        | _ -> false

    let mutable all: Child array = Array.empty
    let mutable _leaves: Leaf array | null = null
    let mutable _nodes: Node array | null = null

    let reset () = _leaves <- null; _nodes <- null
    let nodes () =
        let cached = _nodes
        if not (isNull cached) then cached else let r = ValueClause.ExtractNodes all in _nodes <- r; r
    let leaves () =
        let cached = _leaves
        if not (isNull cached) then cached else let r = ValueClause.ExtractLeaves all in _leaves <- r; r

    new(key: string, pos: range) = Node(StringResource.stringManager.InternIdentifierToken(key), pos)
    new(key: string) = Node(StringResource.stringManager.InternIdentifierToken(key), range.Zero)
    static member internal CreateWithKeyId(keyId: StringTokens, pos: range) = Node(keyId, pos)

    member val KeyId: StringTokens = keyId with get, set

    member this.Key
        with get () =
            let s = StringResource.stringManager.GetStringForID(this.KeyId.normal)
            if s.Length > 0 && (s.[0] = '"' || s.[s.Length - 1] = '"') then s.Trim quoteChar else s
        and set value = this.KeyId <- StringResource.stringManager.InternIdentifierToken(value)

    member val Position = pos
    member val Scope: Scope = scopeManager.AnyScope with get, set
    member val Trivia: Trivia option = None with get, set

    member val KeyPrefixId: StringTokens option = None with get, set

    member this.KeyPrefix
        with get () =
            this.KeyPrefixId
            |> Option.map (fun pkid -> StringResource.stringManager.GetStringForID(pkid.normal))
        and set value =
            this.KeyPrefixId <-
                value
                |> Option.map (fun value -> StringResource.stringManager.InternIdentifierToken(value))

    member val ValuePrefixId: StringTokens option = None with get, set

    member this.ValuePrefix
        with get () =
            this.ValuePrefixId
            |> Option.map (fun pkid -> StringResource.stringManager.GetStringForID(pkid.normal))
        and set value =
            this.ValuePrefixId <-
                value
                |> Option.map (fun value -> StringResource.stringManager.InternIdentifierToken(value))

    member this.IsComplex = this.KeyPrefixId.IsSome || this.ValuePrefixId.IsSome

    member _.AllChildren = all |> ResizeArray<Child>

    member _.AllChildren
        with set (value: ResizeArray<Child>) =
            all <- (value |> Seq.toArray)
            reset ()

    member _.AllArray = all

    member _.AllArray
        with set value =
            all <- value
            reset ()

    member this.All = all |> List.ofSeq

    member this.All
        with set (value: Child list) =
            all <- (value |> List.toArray)
            reset ()

    member _.Nodes = nodes ()

    member _.Children = nodes () |> Array.toList

    member _.Leaves = leaves ()

    member _.Values = leaves () |> Array.toList

    member this.Comments =
        seq {
            for child in all do
                match child with
                | CommentC comment -> yield comment
                | _ -> ()
        }

    member this.LeafValues =
        seq {
            for child in all do
                match child with
                | LeafValueC leafValue -> yield leafValue
                | _ -> ()
        }

    member this.ValueClauses =
        seq {
            for child in all do
                match child with
                | ValueClauseC valueClause -> yield valueClause
                | _ -> ()
        }

    member this.Clauses =
        seq {
            for child in all do
                match child with
                | ValueClauseC vc -> yield vc :> IClause
                | NodeC n -> yield n :> IClause
                | _ -> ()
        }

    member this.Has x = all |> Array.exists (ValueClause.BothFind x)
    member this.HasById x = all |> (Array.exists (bothFindId x))
    member _.Tag x = ValueClause.TryFindTag x (leaves ())

    member _.TagById x =
        let ls = leaves ()
        let mutable i = 0
        let mutable res = None
        while res.IsNone && i < ls.Length do
            let l = ls.[i]
            if l.KeyId.lower = x then res <- Some l.ValueId
            i <- i + 1
        res

    member _.Leafs x = ValueClause.FilterLeafs x (leaves ())
    member _.LeafsById x = leaves () |> Array.filter (fun l -> l.KeyId.lower = x) |> Array.toSeq
    member _.Tags x = ValueClause.FilterTagsArray x (leaves ())
    member this.TagText x = this.Tag x |> Option.map ValueClause.ValueToTagText |> Option.defaultValue ""
    member this.TagsText(leafKey: string) : string array = this.Tags leafKey |> Array.map ValueClause.ValueToTagText
    member this.SetTag x v = this.All <- this.All |> List.replaceOrAdd (ValueClause.BothFind x) (fun _ -> v) v
    member this.Child x = ValueClause.TryFindChild x (nodes ())
    member this.Childs x = ValueClause.FilterChilds x (nodes ())
    member this.ToRaw: Statement =
        KeyValue(PosKeyValue(this.Position, KeyValueItem(Key this.Key, Clause(ValueClause.RawChildren this.AllArray), Operator.Equals)))

    static member Create key = Node(key)

    interface IKeyPos with
        member this.Key = this.Key
        member this.KeyId = this.KeyId
        member this.Position = this.Position

        member this.Trivia
            with get () = this.Trivia
            and set v = this.Trivia <- v

    interface IClause with
        member this.Nodes = this.Nodes
        member this.Leaves = this.Leaves
        member this.LeafValues = this.LeafValues
        member this.ValueClauses = this.ValueClauses
        member this.AllArray = this.AllArray
        member this.Clauses = this.Clauses
        member this.ClauseList = this.Clauses |> List.ofSeq
        member this.TagText x = this.TagText x
        member this.Tag x = this.Tag x

module ProcessCore =

    let processNode (postinit: Node -> Node) inner (key: string) (pos: range) (sl: Statement list) : Node =
        let node = Node(key, pos) |> postinit //  |> postinit// :?> Node |> postinit
        let children = sl |> List.map inner
        node.All <- children
        node

    type LookupContext =
        { complete: bool
          parents: string list
          scope: string
          previous: string
          entityType: EntityType }

    let processNodeSimple _ = processNode id

    type BaseProcess() =
        let rec nodeWindowFun context (backtwo: Statement option, backone: Statement option, acc) (next: Statement) =
            //eprintfn "%A %A %A" backtwo backone next
            match backtwo, backone, next with
            | Some(Value(_, Clause _)), _, _
            | Some(Value _), Some(KeyValue(PosKeyValue(_, KeyValueItem(_, Clause _, _)))), Value(_, Clause _)
            | _, Some(Value(_, Clause _)), _ -> backone, Some next, (processNodeInner context next) :: acc
            | Some(Value(_, v2)), Some(Value(_, v1)), Value(pos, Clause sl) ->
                None, None, (lookupVC pos context sl [| v2; v1 |]) :: (acc |> List.skip 2)
            | Some(Value(_, v2)), Some(KeyValue(PosKeyValue(_, KeyValueItem(key, v1, _)))), Value(pos, Clause sl) ->
                let node: Node = lookupNode key pos context sl
                node.KeyPrefix <- Some(v2.ToRawString())
                node.ValuePrefix <- Some(v1.ToRawString())
                None, None, (NodeC node) :: (acc |> List.skip 2)
            | _, Some(Value(pos, v2)), KeyValue(PosKeyValue(pos2, KeyValueItem(key, Clause sl, _))) when
                pos.StartLine = pos2.StartLine
                ->
                let node = lookupNode key pos2 context sl
                node.KeyPrefix <- Some(v2.ToRawString())
                None, None, (NodeC node) :: (acc |> List.skip 1)
            | _ -> backone, Some next, (processNodeInner context next) :: acc

        and lookupNode =
            (fun (key: string) (pos: range) (context: LookupContext) (sl: Statement list) ->
                let n = Node(key, pos)

                let children =
                    sl
                    |> List.fold (nodeWindowFun context) (None, None, [])
                    |> (fun (_, _, ls) -> ls |> List.rev)

                n.All <- children
                n)

        and lookupVC =
            (fun (pos: range) (context: LookupContext) (sl: Statement list) keys ->
                let vc = ValueClause(keys, pos)

                let children =
                    sl
                    |> List.fold (nodeWindowFun context) (None, None, [])
                    |> (fun (_, _, ls) -> ls |> List.rev)

                vc.All <- children
                ValueClauseC vc)

        and processNodeInner (c: LookupContext) statement =
            //log "%A" node.Key
            match statement with
            | KeyValue(PosKeyValue(pos, KeyValueItem(key, Clause(sl), _))) -> NodeC(lookupNode key pos c sl)
            | KeyValue(PosKeyValue(pos, kv)) -> LeafC(Leaf(kv, pos))
            | CommentStatement(comment) -> CommentC(comment)
            | Value(pos, Value.Clause sl) -> lookupVC pos c sl [||]
            | Value(pos, v) -> LeafValueC(LeafValue(v, pos))

        member _.ProcessNode() =
            (fun key pos sl ->
                lookupNode
                    key
                    pos
                    { complete = false
                      parents = []
                      scope = ""
                      previous = ""
                      entityType = EntityType.Other }
                    sl)

        member _.ProcessNode(entityType: EntityType) =
            (fun key pos sl ->
                lookupNode
                    key
                    pos
                    { complete = false
                      parents = []
                      scope = ""
                      previous = ""
                      entityType = entityType }
                    sl)

    let processNodeBasic = BaseProcess().ProcessNode()

    let rec foldNode fNode acc (node: Node) : 'r =
        let mutable state = fNode acc node
        let children = node.Nodes
        for i = 0 to children.Length - 1 do
            state <- foldNode fNode state children.[i]
        state

    let foldNode2 fNode fCombine acc (node: Node) =
        let rec loop (nodes: Node array) (idx: int) cont =
            if idx < nodes.Length then
                let x = nodes.[idx]
                loop x.Nodes 0 (fun accChildren ->
                    let resNode = fNode x accChildren
                    loop nodes (idx + 1) (fun accTail -> cont (fCombine resNode accTail)))
            else
                cont acc

        loop [| node |] 0 id

    let foldClause2 fNode fCombine acc (node: IClause) =
        let rec loop nodes cont =
            match nodes with
            | x: IClause :: tail ->
                loop (x.Clauses |> List.ofSeq) (fun accChildren ->
                    let resNode = fNode x accChildren
                    loop tail (fun accTail -> cont (fCombine resNode accTail)))
            | [] -> cont acc

        loop [ node ] id

    let foldNode7 fNode (node: Node) =
        let rec loop acc (node: Node) =
            let mutable state = fNode node acc
            let children = node.Nodes
            for i = 0 to children.Length - 1 do
                state <- loop state children.[i]
            state

        loop [] node

    let rec foldNodeWithState fNode acc (node: Node) =
        let recurse = foldNodeWithState fNode
        let newAcc, res = fNode acc node

        match res with
        | None -> (node.Children |> List.collect (recurse newAcc))
        | Some e -> e :: (node.Children |> List.collect (recurse newAcc))
