namespace CWTools.Process.Scopes

open System
open System.Collections.Frozen
open System.Linq
open CSharpHelpers
open CWTools.Common
open CWTools.Utilities
open CWTools.Utilities.Utils
open CWTools.Utilities.Utils2


// type EffectMapSparseTrie() =
//     inherit
//         AbstractTrie<string, char, Effect>(
//             (fun s -> s.ToLower(CultureInfo.InvariantCulture)),
//             new SparseCharacterTrieNode<Effect>(null, Unchecked.defaultof<char>)
//         )
//
//     override this.CreateRoot(key) =
//         new SparseCharacterTrieNode<Effect>(null, key)
//     member this.TryFind(key) =
//         let res = this.Find(key)
//         if res <> null && res.HasValue then Some res.Value else None
//     static member FromList<'a when 'a :> Effect> (effects : 'a seq) =
//         let tree = EffectMapSparseTrie()
//         effects |> Seq.iter (fun x -> tree.Add(x.Name, x))
//         tree
type varPrefixFunc = delegate of ReadOnlySpan<char> -> struct (string * bool)

type EffectDictionary(effects: Effect seq) =

    let mutable dictionary: FrozenDictionary<int, Effect> =
        FrozenDictionary<int, Effect>.Empty

    let mutable byName: FrozenDictionary<string, Effect> =
        FrozenDictionary<string, Effect>.Empty

    do
        let tempDict = System.Collections.Generic.Dictionary<int, Effect>()
        let tempByName = System.Collections.Generic.Dictionary<string, Effect>(StringComparer.OrdinalIgnoreCase)

        for e in effects do
            tempDict[e.Name.lower] <- e
            tempByName[e.Name.GetString()] <- e

        dictionary <- tempDict.ToFrozenDictionary()
        byName <- tempByName.ToFrozenDictionary(StringComparer.OrdinalIgnoreCase)

    new() = EffectDictionary(Seq.empty)

    member this.TryFind(key: StringTokens) : Effect option =
        let found, value = dictionary.TryGetValue key.lower
        if found then Some value else None

    member this.TryFind(key: string) =
        if isNull key then
            None
        elif key.Length >= 2 && key.[0] = '"' && key.[key.Length - 1] = '"' then
            let s = StringResource.stringManager.InternIdentifierToken key
            this.TryFind s
        else
            let found, value = byName.TryGetValue key
            if found then Some value else None

    member this.Values = dictionary.Values

    static member FromList(effects: #Effect seq) : EffectDictionary =
        EffectDictionary(effects |> Seq.cast<Effect>)

type EffectMap = EffectDictionary

[<RequireQualifiedAccess>]
module FromPath =
    /// Marks a callback frame whose FROM/FROMFROM/... names are fixed slots.
    [<Literal>]
    let FixedSlots = -1

    let usesFixedSlots depth = depth = FixedSlots

type ScopeContext =
    { Root: Scope
      From: Scope list
      /// Number of relative FROM hops already taken, or FromPath.FixedSlots for
      /// a callback contract whose named FROM slots are absolute.
      FromDepth: int
      /// FROM cursor saved for each previous scope frame, in the same order as
      /// the tail of Scopes. PREV restores the cursor from this stack.
      FromDepthStack: int list
      Scopes: Scope list }

    member this.CurrentScope =
        match this.Scopes with
        | [] -> this.Root.AnyScope
        | x :: _ -> x

    member this.PopScope: Scope list =
        match this.Scopes with
        | [] -> []
        | _ :: xs -> xs

    member this.PushScope(scope: Scope, fromDepth: int) =
        { this with
            FromDepth = fromDepth
            FromDepthStack = this.FromDepth :: this.FromDepthStack
            Scopes = scope :: this.Scopes }

    member this.PushScopeReset(scope: Scope) =
        let fromDepth =
            if FromPath.usesFixedSlots this.FromDepth then FromPath.FixedSlots else 0

        this.PushScope(scope, fromDepth)

    member this.ReplaceCurrentScope(scope: Scope, fromDepth: int) =
        { this with
            FromDepth = fromDepth
            Scopes = scope :: this.PopScope }

    member this.ReplaceCurrentScopeReset(scope: Scope) =
        let fromDepth =
            if FromPath.usesFixedSlots this.FromDepth then FromPath.FixedSlots else 0

        this.ReplaceCurrentScope(scope, fromDepth)

    member this.PopScopeContext =
        let previousDepth, remainingDepths =
            match this.FromDepthStack with
            | previous :: remaining -> previous, remaining
            | [] ->
                (if FromPath.usesFixedSlots this.FromDepth then FromPath.FixedSlots else 0), []

        { this with
            FromDepth = previousDepth
            FromDepthStack = remainingDepths
            Scopes = this.PopScope }

    member this.GetFrom i =
        if i >= 1 && this.From.Length >= i then
            (this.From.Item(i - 1))
        else
            this.Root.AnyScope

type ScopeResult =
    | NewScope of newScope: ScopeContext * ignoreKeys: string list * refHint: ReferenceHint option
    | WrongScope of command: string * scope: Scope * expected: Scope list * refHint: ReferenceHint option
    | NotFound
    | VarFound
    | VarNotFound of var: string
    | ValueFound of refHint: ReferenceHint option

type ChangeScope =
    delegate of
        bool *
        bool *
        EffectMap *
        EffectMap *
        ScopedEffect list *
        PrefixOptimisedStringSet *
        ReadOnlySpan<char> *
        ScopeContext ->
            ScopeResult

module Scopes =

    let defaultContext =
        { Root = scopeManager.AnyScope
          From = []
          FromDepth = 0
          FromDepthStack = []
          Scopes = [] }

    let noneContext =
        { Root = scopeManager.InvalidScope
          From = []
          FromDepth = 0
          FromDepthStack = []
          Scopes = [ scopeManager.InvalidScope ] }

    // type EffectMap<'T> = Map<string, Effect<'T>, InsensitiveStringComparer>
    let simpleVarPrefixFun (prefix: string) =
        varPrefixFunc (fun key ->
            if key.StartsWith(prefix, StringComparison.OrdinalIgnoreCase) then
                key.Slice(prefix.Length).ToString(), true
            else
                key.ToString(), false)

    let complexVarPrefixFun (prefix1: string) (prefix2: string) : varPrefixFunc =
        varPrefixFunc (fun key ->
            if key.StartsWith(prefix1, StringComparison.OrdinalIgnoreCase) then
                key.Slice(prefix1.Length).ToString(), true
            else if key.StartsWith(prefix2, StringComparison.OrdinalIgnoreCase) then
                key.Slice(prefix2.Length).ToString(), true
            else
                key.ToString(), false)

    let private applyTargetContext (scope: Scope option) (context: ScopeContext) =
        match scope with
        | None -> context
        | Some ps -> context.PushScopeReset ps

    let private groupStartChars = System.Buffers.SearchValues.Create("([{")

    let private splitOnDotsOutsideGroups (key: string) =
        let firstDot = key.IndexOf('.')
        if firstDot < 0 then
            [| key |]
        elif key.AsSpan().IndexOfAny(groupStartChars) < 0 then
            let secondDot = key.IndexOf('.', firstDot + 1)
            if secondDot < 0 then
                [| key.Substring(0, firstDot); key.Substring(firstDot + 1) |]
            else
                key.Split('.')
        else
            let parts = ResizeArray<string>(4)
            let mutable depth = 0
            let mutable start = 0

            for i = 0 to key.Length - 1 do
                match key.[i] with
                | '('
                | '['
                | '{' -> depth <- depth + 1
                | ')'
                | ']'
                | '}' when depth > 0 -> depth <- depth - 1
                | '.' when depth = 0 ->
                    parts.Add(key.Substring(start, i - start))
                    start <- i + 1
                | _ -> ()

            parts.Add(key.Substring start)
            parts.ToArray()

    let private splitScopePath (key: string) =
        let atIndex = key.IndexOf('@')

        if atIndex < 0 then
            splitOnDotsOutsideGroups key
        else
            let prefix = key.Substring(0, atIndex)

            if String.IsNullOrEmpty prefix then
                [| key |]
            else
                let parts = splitOnDotsOutsideGroups prefix
                let last = parts.Length - 1
                parts.[last] <- parts.[last] + key.Substring(atIndex)
                parts

    let private splitScopePathWithLast (key: string) =
        if key.IndexOf('.') < 0 then
            [| key, true |]
        else
            let keys = splitScopePath key
            let keylength = keys.Length - 1
            let res = Array.zeroCreate<string * bool> keys.Length
            for i = 0 to keylength do
                res.[i] <- keys.[i], i = keylength
            res

    let createJominiChangeScope oneToOneScopes (varPrefixFun: varPrefixFunc) =
        ChangeScope
            (fun
                (varLHS: bool)
                (skipEffect: bool)
                (eventTargetLinks: EffectMap)
                (valueTriggers: EffectMap)
                (wildcardLinks: ScopedEffect list)
                (vars: PrefixOptimisedStringSet)
                (key: ReadOnlySpan<char>)
                (source: ScopeContext) ->
                let key =
                    if key.StartsWith("hidden:", StringComparison.OrdinalIgnoreCase) then
                        key.Slice(7)
                    else
                        key

                if
                    key.StartsWith("event_target:", StringComparison.OrdinalIgnoreCase)
                    || key.StartsWith("parameter:", StringComparison.OrdinalIgnoreCase)
                    || key.StartsWith('@')
                then
                    NewScope(
                        source.PushScopeReset source.Root.AnyScope,
                        [],
                        None
                    )
                else
                    let struct (key, varOnly) = varPrefixFun.Invoke(key)

                    let afterAmp, hasAmp =
                        if key.IndexOf('@') >= 0 then
                            let x = key.Split('@', 2) in x[1], true
                        else
                            "", false

                    let keys = splitScopePathWithLast key

                    let inner (context: ScopeContext, changed: bool) (nextKey: string) (last: bool) =
                        // Strip trailing '?' for optional scope syntax (e.g., owner? = { ... })
                        let nextKey = if nextKey.EndsWith('?') then nextKey.Substring(0, nextKey.Length - 1) else nextKey
                        let onetoone = oneToOneScopes |> List.tryFind (fun (k, _) -> k == nextKey)

                        match onetoone with
                        | Some(_, f) ->
                            let next = f (context, false)
                            next, NewScope(fst next, [], None)
                        | None ->
                            let eventTargetLinkMatch =
                                eventTargetLinks.TryFind nextKey
                                |> Option.bind (function
                                    | :? ScopedEffect as e -> Some e
                                    | _ -> None)

                            let valueScopeMatch = valueTriggers.TryFind nextKey

                            let wildcardScopeMatch =
                                wildcardLinks
                                |> List.tryFind (fun l ->
                                    nextKey.StartsWith(
                                        StringResource.stringManager.GetStringForID l.Name.normal,
                                        StringComparison.OrdinalIgnoreCase
                                    ))

                            match eventTargetLinkMatch |> Option.orElse wildcardScopeMatch, valueScopeMatch with
                            | _, Some e ->
                                if last then
                                    let possibleScopes = e.Scopes
                                    let currentScope = context.CurrentScope
                                    let exact = possibleScopes |> List.exists (fun x -> currentScope.IsOfScope x)
                                    let refHint = e.RefHint

                                    match context.CurrentScope, possibleScopes, exact with
                                    | x, _, _ when x = source.Root.AnyScope -> (context, false), ValueFound refHint
                                    | _, [], _ -> (context, false), NotFound
                                    | _, _, true -> (context, false), ValueFound refHint
                                    | current, ss, false -> (context, false), WrongScope(nextKey, current, ss, refHint)
                                else
                                    (context, false), NotFound
                            | None, _ ->
                                if last && vars.Contains nextKey then
                                    (context, false), VarFound
                                else if varOnly then
                                    (context, false), VarNotFound nextKey
                                else
                                    (context, false), NotFound
                            | Some e, _ ->
                                let possibleScopes = e.Scopes
                                let currentScope = context.CurrentScope
                                let exact = possibleScopes |> List.exists (fun x -> currentScope.IsOfScope x)
                                let refHint = e.RefHint

                                match context.CurrentScope, possibleScopes, exact, e.IsScopeChange with
                                | x, _, _, true when x.Equals source.Root.AnyScope ->
                                    let targetContext = applyTargetContext e.Target context
                                    (targetContext, true), NewScope(targetContext, e.IgnoreChildren, refHint)
                                | x, _, _, false when x.Equals source.Root.AnyScope ->
                                    (context, false), NewScope(context, e.IgnoreChildren, refHint)
                                | _, [], _, _ -> (context, false), NotFound
                                | _, _, true, true ->
                                    let targetContext = applyTargetContext e.Target context
                                    (targetContext, true), NewScope(targetContext, e.IgnoreChildren, refHint)
                                | _, _, true, false -> (context, false), NewScope(context, e.IgnoreChildren, refHint)
                                | current, ss, false, _ -> (context, false), WrongScope(nextKey, current, ss, refHint)

                    let inner2 = fun a b l -> inner a b l |> (fun (c, d) -> c, Some d)

                    let res =
                        keys
                        |> Array.fold
                            (fun ((c, b), r) (k, l) ->
                                match r with
                                | None -> inner2 (c, b) k l
                                | Some(NewScope(x, i, rh)) -> inner2 (x, b) k l
                                | Some x -> (c, b), Some x)
                            ((source, false), None)

                    let res2 =
                        match res with
                        | (_, _), None -> NotFound
                        | (_, true), Some r ->
                            r
                            |> function
                                | NewScope(x, i, rh) ->
                                    NewScope(source.PushScope(x.CurrentScope, x.FromDepth), i, rh)
                                | x -> x
                        | (_, false), Some r -> r

                    if hasAmp then
                        let keys = afterAmp.Split('.')
                        let keylength = keys.Length - 1
                        let keys = keys |> Array.mapi (fun i k -> k, i = keylength)

                        let tres =
                            keys
                            |> Array.fold
                                (fun ((c, b), r) (k, l) ->
                                    match r with
                                    | None -> inner2 (c, b) k l
                                    | Some(NewScope(x, i, rh)) -> inner2 (x, b) k l
                                    | Some x -> (c, b), Some x)
                                ((source, false), None)

                        let tres2 =
                            match tres with
                            | (_, _), None -> NotFound
                            | (_, true), Some r ->
                                r
                                |> function
                                    | NewScope(x, i, rh) ->
                                        NewScope(source.PushScope(x.CurrentScope, x.FromDepth), i, rh)
                                    | x -> x
                            | (_, false), Some r -> r

                        match res2, tres2 with
                        | _, NotFound -> NotFound
                        | _, VarNotFound s -> VarNotFound s
                        | VarFound, _ -> VarFound
                        | _, _ -> NotFound
                    else
                        res2)

    let createChangeScope
        (oneToOneScopes: (string * (ScopeContext * struct (bool * bool) -> ScopeContext * struct (bool * bool))) list)
        (varPrefixFun: varPrefixFunc)
        (hoi4TargetedHardcodedVariables: bool)
        =
        ChangeScope
            (fun
                (varLHS: bool)
                (skipEffect: bool)
                (eventTargetLinks: EffectMap)
                (valueTriggers: EffectMap)
                (_: ScopedEffect list)
                (vars: PrefixOptimisedStringSet)
                (key: ReadOnlySpan<char>)
                (source: ScopeContext) ->
                let key =
                    if key.StartsWith("hidden:", StringComparison.OrdinalIgnoreCase) then
                        key.Slice(7)
                    else
                        key

                if
                    key.StartsWith("parameter:", StringComparison.OrdinalIgnoreCase)
                    || key.StartsWith('@')
                then
                    NewScope(
                        source.PushScopeReset source.Root.AnyScope,
                        [],
                        None
                    )
                else
                    let struct (key, varOnly) = varPrefixFun.Invoke(key)

                    let inner
                        (context: ScopeContext, struct (first: bool, changed: bool))
                        (nextKey: string)
                        (last: bool)
                        =
                        // Strip trailing '?' for optional scope syntax (e.g., owner? = { ... })
                        let nextKey = if nextKey.EndsWith('?') then nextKey.Substring(0, nextKey.Length - 1) else nextKey
                        let onetoone = oneToOneScopes |> List.tryFind (fun (k, _) -> k == nextKey)

                        match onetoone with
                        | Some(_, f) ->
                            f (context, struct (first, false)),
                            NewScope(f (context, struct (false, false)) |> fst, [], None)
                        | None ->
                            let eventTargetLinkMatch =
                                eventTargetLinks.TryFind nextKey
                                |> Option.bind (function
                                    | :? ScopedEffect as e -> Some e
                                    | _ -> None)

                            let valueScopeMatch = valueTriggers.TryFind nextKey

                            match
                                // event_target lookups resolve globally, so they are valid at any
                                // position in a scope chain (e.g. prevprev.event_target:x)
                                nextKey.StartsWith("event_target:", StringComparison.OrdinalIgnoreCase),
                                eventTargetLinkMatch,
                                valueScopeMatch
                            with
                            | true, None, _ ->
                                let targetContext = context.PushScopeReset source.Root.AnyScope
                                (targetContext, struct (true, true)),
                                NewScope(targetContext, [], None)
                            | _, _, Some e ->
                                if last then
                                    let possibleScopes = e.Scopes
                                    let currentScope = context.CurrentScope
                                    let exact = possibleScopes |> List.exists (fun x -> currentScope.IsOfScope x)
                                    let refHint = e.RefHint

                                    match context.CurrentScope, possibleScopes, exact with
                                    | x, _, _ when x.Equals source.Root.AnyScope ->
                                        (context, struct (false, false)), ValueFound refHint
                                    | _, [], _ -> (context, struct (false, false)), NotFound
                                    | _, _, true -> (context, struct (false, false)), ValueFound refHint
                                    | current, ss, false ->
                                        (context, struct (false, false)), WrongScope(nextKey, current, ss, refHint)
                                else
                                    (context, struct (false, false)), NotFound
                            | _, None, _ ->
                                if last && (vars.Contains nextKey) then
                                    (context, struct (false, false)), VarFound
                                else if varOnly then
                                    (context, struct (false, false)), VarNotFound nextKey
                                else
                                    (context, struct (false, false)), NotFound
                            | _, Some e, _ ->
                                let possibleScopes = e.Scopes
                                let currentScope = context.CurrentScope
                                let exact = possibleScopes |> List.exists currentScope.IsOfScope

                                match context.CurrentScope, possibleScopes, exact, e.IsScopeChange with
                                | x, _, _, true when x.Equals source.Root.AnyScope ->
                                    let targetContext = applyTargetContext e.Target context
                                    (targetContext, struct (false, true)), NewScope(targetContext, e.IgnoreChildren, None)
                                | x, _, _, false when x.Equals source.Root.AnyScope ->
                                    (context, struct (false, false)), NewScope(context, e.IgnoreChildren, None)
                                | _, [], _, _ -> (context, struct (false, false)), NotFound
                                | _, _, true, true ->
                                    let targetContext = applyTargetContext e.Target context
                                    (targetContext, struct (false, true)), NewScope(targetContext, e.IgnoreChildren, None)
                                | _, _, true, false ->
                                    (context, struct (false, false)), NewScope(context, e.IgnoreChildren, None)
                                | current, ss, false, _ ->
                                    (context, struct (false, false)), WrongScope(nextKey, current, ss, None)

                    let inner2 = fun a b l -> inner a b l |> (fun (c, d) -> c, Some d)
                    let hasAt = key.IndexOf('@') >= 0
                    let hasDot = key.IndexOf('.') >= 0

                    let rawRes2 =
                        if hoi4TargetedHardcodedVariables then
                            let rawRes =
                                if not hasDot then
                                    inner2 (source, struct (true, false)) key true
                                else
                                    splitScopePathWithLast key
                                    |> Array.fold
                                        (fun ((c, b), r) (k, l) ->
                                            match r with
                                            | None -> inner2 (c, b) k l
                                            | Some(NewScope(x, i, _)) -> inner2 (x, b) k l
                                            | Some x -> (c, b), Some x)
                                        ((source, struct (true, false)), None)

                            match rawRes with
                            | (_, _), None -> NotFound
                            | (_, struct (_, true)), Some r ->
                                r
                                |> function
                                    | NewScope(x, i, _) ->
                                        NewScope(source.PushScope(x.CurrentScope, x.FromDepth), i, None)
                                    | x -> x
                            | (_, struct (_, false)), Some r -> r
                        else
                            NotFound

                    match rawRes2 with
                    | NotFound
                    | VarNotFound _
                        when hoi4TargetedHardcodedVariables
                             && not hasAt
                             && (not hasDot || key.AsSpan().IndexOfAny(groupStartChars) < 0) ->
                        rawRes2
                    | NotFound
                    | VarNotFound _ ->

                        let ampersandSplit = key.Split('@', 2)
                        let keys = ampersandSplit.[0].Split('.')
                        let keylength = keys.Length - 1
                        let keys = keys |> Array.mapi (fun i k -> k, i = keylength)

                        let res =
                            keys
                            |> Array.fold
                                (fun ((c, b), r) (k, l) ->
                                    match r with
                                    | None -> inner2 (c, b) k l
                                    | Some(NewScope(x, i, _)) -> inner2 (x, b) k l
                                    | Some x -> (c, b), Some x)
                                ((source, struct (true, false)), None)

                        let res2 =
                            match res with
                            | (_, _), None -> NotFound
                            | (_, struct (_, true)), Some r ->
                                r
                                |> function
                                    | NewScope(x, i, _) ->
                                        NewScope(source.PushScope(x.CurrentScope, x.FromDepth), i, None)
                                    | x -> x
                            | (_, struct (_, false)), Some r -> r

                        if ampersandSplit.Length > 1 then
                            if vars.Contains key then
                                VarFound
                            else
                                let keys = ampersandSplit.[1].Split('.')
                                let keylength = keys.Length - 1
                                let keys = keys |> Array.mapi (fun i k -> k, i = keylength)

                                let tres =
                                    keys
                                    |> Array.fold
                                        (fun ((c, b), r) (k, l) ->
                                            match r with
                                            | None -> inner2 (c, b) k l
                                            | Some(NewScope(x, i, _)) -> inner2 (x, b) k l
                                            | Some x -> (c, b), Some x)
                                        ((source, (true, false)), None)

                                let tres2 =
                                    match tres with
                                    | (_, _), None -> NotFound
                                    | (_, (_, true)), Some r ->
                                        r
                                        |> function
                                            | NewScope(x, i, _) ->
                                                NewScope(source.PushScope(x.CurrentScope, x.FromDepth), i, None)
                                            | x -> x
                                    | (_, (_, false)), Some r -> r

                                match res2, tres2 with
                                | _, NotFound -> NotFound
                                | _, VarNotFound s -> VarNotFound s
                                | VarFound, _ -> VarFound
                                | _, _ -> NotFound
                        else
                            res2
                    | _ -> rawRes2)

    let defaultDesc = "Scope (/context) switch"

    let jominiOneToOneScopes =
        let from i =
            fun (s, change) ->
                { s with
                    Scopes = (s.GetFrom i) :: s.Scopes },
                true

        let prev = fun (s, change) -> { s with Scopes = s.PopScope }, true
        let root = fun (s, change) -> { s with Scopes = s.Root :: s.Scopes }, true

        [ "THIS", id
          "ROOT", root
          "ROOT_FROM", root >> from 1
          "ROOT_FROMFROM", root >> from 2
          "ROOT_FROMFROMFROM", root >> from 3
          "ROOT_FROMFROMFROMFROM", root >> from 4
          "FROM", from 1
          "FROMFROM", from 2
          "FROMFROMFROM", from 3
          "FROMFROMFROMFROM", from 4
          "PREV", prev
          "PREVPREV", prev >> prev
          "PREVPREVPREV", prev >> prev >> prev
          "PREVPREVPREVPREV", prev >> prev >> prev >> prev ]

    let jominiOneToOneScopesNames = List.map fst jominiOneToOneScopes

    let jominiChangeScope: ChangeScope =
        createJominiChangeScope jominiOneToOneScopes (complexVarPrefixFun "variable:from:" "variable:")
