module BugPropertyTests

open System
open System.Globalization
open System.Threading
open System.Collections.Generic
open Expecto
open FParsec
open CWTools.Common
open CWTools.Common.STLConstants
open CWTools.CwtLanguage
open CWTools.Games
open CWTools.Games.Files
open CWTools.Games.PdxShaderPreprocessor
open CWTools.Localisation
open CWTools.Parser
open CWTools.Parser.Types
open CWTools.Process
open CWTools.Process.ProcessCore
open CWTools.Process.Scopes
open CWTools.Rules
open CWTools.Utilities
open CWTools.Utilities.Position
open CWTools.Utilities.Utils
open CWTools.Utilities.Utils2
open CWTools.Validation
open CWTools.Validation.Common.CommonValidation

let private makeRng (seed: int) =
    let r = Random(seed)
    let str (alphabet: string) minLen maxLen =
        let len = r.Next(minLen, maxLen + 1)
        String.init len (fun _ -> string alphabet.[r.Next(alphabet.Length)])
    r, str

let private identAlpha = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_"
let private lowerAlpha = "abcdefghijklmnopqrstuvwxyz0123456789_"
let private digits = "0123456789"

let private withCulture (cultureName: string) (action: unit -> unit) =
    let prev = Thread.CurrentThread.CurrentCulture
    let prevUi = Thread.CurrentThread.CurrentUICulture
    try
        let c = CultureInfo(cultureName)
        Thread.CurrentThread.CurrentCulture <- c
        Thread.CurrentThread.CurrentUICulture <- c
        action ()
    finally
        Thread.CurrentThread.CurrentCulture <- prev
        Thread.CurrentThread.CurrentUICulture <- prevUi

[<Tests>]
let bugDerivedPropertyTests =
    testList "bug-derived property tests & invariant guards (CWTools)" [
        test "[INV-24] CharacterComparer-backed LowerStringSparseTrie preserves full case-insensitive equivalence and empty-input safety [commit e21988fd]" {
            let r, randStr = makeRng 0xe21988fd
            let trie = LowerStringSparseTrie()
            let model = HashSet<string>(StringComparer.OrdinalIgnoreCase)

            // Empty string / empty span safety
            Expect.isFalse (trie.Contains "") "empty string must not match"
            Expect.isFalse (trie.Contains ReadOnlySpan.Empty) "empty span must not match"
            Expect.isNull (trie.LongestPrefixMatch ReadOnlySpan.Empty) "empty span longest prefix must be null"
            Expect.isNull (trie.FindFirstByPrefix ReadOnlySpan.Empty) "empty span find first must be null"

            trie.AddWithIDs ""
            Expect.equal trie.Count 0 "adding empty string must be a no-op"

            let alpha = "abcABCxyzXYZ012_$"
            for _ = 1 to 250 do
                let s = randStr alpha 1 12
                trie.AddWithIDs s
                model.Add s |> ignore

            Expect.equal trie.Count model.Count "distinct case-insensitive count matches HashSet"

            for _ = 1 to 500 do
                let q =
                    if r.NextDouble() < 0.5 && model.Count > 0 then
                        let raw = model |> Seq.item (r.Next(model.Count))
                        String.init raw.Length (fun i ->
                            string (if r.NextDouble() < 0.5 then Char.ToUpperInvariant raw.[i] else Char.ToLowerInvariant raw.[i]))
                    else
                        randStr alpha 0 14

                let expected = q <> "" && model.Contains q
                Expect.equal (trie.Contains q) expected $"Contains({q})"
                Expect.equal (trie.Contains(q.AsSpan())) expected $"ContainsSpan({q})"

                let lpm = trie.LongestPrefixMatch(q.AsSpan())
                if not (isNull lpm) then
                    Expect.isTrue (model.Contains lpm) "longest prefix must be inserted"
                    Expect.isTrue (q.StartsWith(lpm, StringComparison.OrdinalIgnoreCase)) "query must start with lpm"
                    let anyLonger =
                        model |> Seq.exists (fun m -> m.Length > lpm.Length && q.StartsWith(m, StringComparison.OrdinalIgnoreCase))
                    Expect.isFalse anyLonger "no longer inserted prefix may match query"
        }

        test "[INV-02b / commit 10146930] CwtProjectIndex rejects empty roots, Windows drive paths, UNC paths, and escapes" {
            let r, randStr = makeRng 0x10146930
            Expect.isFalse (CwtProjectIndex.isPathWithin "" "/etc/passwd") "empty root rejected"
            Expect.isFalse (CwtProjectIndex.isPathWithin "   " "/etc/passwd") "whitespace root rejected"
            Expect.isFalse (CwtProjectIndex.isPathWithin "/rules" "") "empty candidate rejected"

            let tempRoot = System.IO.Path.GetFullPath(System.IO.Path.Combine(System.IO.Path.GetTempPath(), "cwt-pbt-root"))
            for _ = 1 to 200 do
                let drive = char (int 'A' + r.Next(26))
                let rest = randStr lowerAlpha 1 8
                let winAbs = $"{drive}:\\{rest}.cwt"
                let winRel = $"{drive}:{rest}.cwt"
                let unc = $"\\\\server\\share\\{rest}.cwt"
                let escape = $"../../{rest}.cwt"
                Expect.isNone (CwtProjectIndex.tryResolveInjectSource tempRoot winAbs) $"reject {winAbs}"
                Expect.isNone (CwtProjectIndex.tryResolveInjectSource tempRoot winRel) $"reject {winRel}"
                Expect.isNone (CwtProjectIndex.tryResolveInjectSource tempRoot unc) $"reject {unc}"
                Expect.isNone (CwtProjectIndex.tryResolveInjectSource tempRoot escape) $"reject {escape}"
        }

        test "[commit 582bb2e4] comparePathForPlatform defines a strict total order on slash-normalized paths" {
            let r, randStr = makeRng 0x582bb2e4
            let genPath () =
                let segs = [ for _ in 1 .. r.Next(1, 5) -> randStr "abAB01_" 1 4 ]
                let sep = if r.NextDouble() < 0.5 then "/" else "\\"
                String.concat sep segs

            for isWin in [ true; false ] do
                let cmp a b = Math.Sign(ScriptedVariableContribution.comparePathForPlatform isWin a b)
                for _ = 1 to 250 do
                    let a, b, c = genPath (), genPath (), genPath ()
                    Expect.equal (cmp a a) 0 "reflexive"
                    Expect.equal (cmp a b) -(cmp b a) "antisymmetric"
                    if cmp a b <= 0 && cmp b c <= 0 then
                        Expect.isLessThanOrEqual (cmp a c) 0 "transitive"
                    let normEq = String.Equals(a.Replace('\\', '/'), b.Replace('\\', '/'), StringComparison.Ordinal)
                    Expect.equal (cmp a b = 0) normEq "zero iff slash-normalized ordinal equal"
        }

        test "[commit 15408808] leading-zero digit literals stay Value.String without stripping zeros" {
            let _, randStr = makeRng 0x15408808
            for _ = 1 to 200 do
                let body = randStr digits 1 10
                let literal = "0" + body
                match CKParser.parseString $"k = {literal}" "pbt.txt" with
                | Success([ KeyValue(PosKeyValue(_, KeyValueItem(_, v, _))) ], _, _) ->
                    match v with
                    | Value.String s -> Expect.equal (s.GetString()) literal "leading zeros preserved"
                    | other -> failtest $"expected Value.String for {literal}, got {other}"
                | other -> failtest $"unexpected parse result for {literal}: {other}"

            // Single zero stays Int 0L
            match CKParser.parseString "k = 0" "pbt.txt" with
            | Success([ KeyValue(PosKeyValue(_, KeyValueItem(_, Value.Int 0L, _))) ], _, _) -> ()
            | other -> failtest $"expected Int 0L, got {other}"
        }

        test "[commit e826fe1c] 64-bit integer parsing round-trips without Int32 truncation and Span matches String" {
            let r, randStr = makeRng 0xe826fe1c
            let edges = [ Int64.MinValue; Int64.MaxValue; int64 Int32.MinValue - 1L; int64 Int32.MaxValue + 1L; 0L; 80_000_000_000_000L; -80_000_000_000_000L ]
            let samples =
                edges @ [ for _ in 1 .. 250 -> r.NextInt64(Int64.MinValue, Int64.MaxValue) ]

            for n in samples do
                let s = n.ToString(CultureInfo.InvariantCulture)
                Expect.equal (TryParser.parseInt64 s) (ValueSome n) $"parseInt64({s})"
                Expect.equal (TryParser.parseInt64Span (s.AsSpan())) (ValueSome n) $"parseInt64Span({s})"
                match CKParser.parseString $"k = {s}" "pbt.txt" with
                | Success([ KeyValue(PosKeyValue(_, KeyValueItem(_, Value.Int parsed, _))) ], _, _) ->
                    Expect.equal parsed n $"CKParser int64({s})"
                | other -> failtest $"expected Int {n}, got {other}"

            for _ = 1 to 200 do
                let noise = randStr "0123456789-+.abc " 0 22
                Expect.equal (TryParser.parseInt64 noise) (TryParser.parseInt64Span (noise.AsSpan())) $"span/string parity for '{noise}'"
        }

        test "[commit 27d3f9c0] Value.Float serialization is invariant across thread cultures" {
            let r, _ = makeRng 0x27d3f9c0
            let cultures = [ "en-US"; "de-DE"; "fr-FR"; "ru-RU"; "tr-TR" ]
            for _ = 1 to 100 do
                let whole = r.Next(-100000, 100000)
                let frac = r.Next(1, 9999)
                let d = decimal whole + (decimal frac / 10000m)
                let v = Value.Float d
                let expected = d.ToString(CultureInfo.InvariantCulture)
                for c in cultures do
                    withCulture c (fun () ->
                        let raw = v.ToRawString()
                        Expect.isFalse (raw.Contains ',') $"comma leaked in culture {c}: {raw}"
                        Expect.equal raw expected $"culture {c} mismatch")
        }

        test "[commit 052ef0ab] ProcessCore preserves child key ordering on arbitrary key sequences and ToRaw round-trip" {
            let r, randStr = makeRng 0x052ef0ab
            for _ = 1 to 150 do
                let count = r.Next(1, 20)
                let keys = [ for _ in 1 .. count -> "k_" + randStr lowerAlpha 1 6 ]
                let text =
                    keys
                    |> List.mapi (fun i k -> $"{k} = {i}")
                    |> String.concat "\n"
                match CKParser.parseString text "pbt.txt" with
                | Success(stmts, _, _) ->
                    let node = processNodeBasic "root" range.Zero stmts
                    let got = node.Leaves |> Seq.map _.Key |> Seq.toList
                    Expect.equal got keys "direct process preserves order"
                    let node2 = processNodeBasic "wrapper" range.Zero [ node.ToRaw ]
                    let got2 = (node2.Nodes |> Seq.head).Leaves |> Seq.map _.Key |> Seq.toList
                    Expect.equal got2 keys "ToRaw round-trip preserves order"
                | Failure(msg, _, _) -> failtest msg
        }

        test "[commit 06a549df & 879df5dd] YAMLLocalisationParser accepts multi-digit versions, embedded quotes/#, and LF==CRLF" {
            let r, randStr = makeRng 0x06a549df
            let bodyAlpha = "abcABC 0123_\"#!"
            for _ = 1 to 150 do
                let k1 = "loc_" + randStr lowerAlpha 1 8
                let k2 = "loc2_" + randStr lowerAlpha 1 8
                let hasVer = r.NextDouble() < 0.8
                let ver = if hasVer then string (r.Next(0, 99999)) else ""
                let body = randStr bodyAlpha 0 24
                let lf = $"l_english:\n {k1}:{ver} \"{body}\" # trailing\n {k2}:0 \"ok\"\n"
                let crlf = lf.Replace("\n", "\r\n")
                match YAMLLocalisationParser.parseLocText lf "pbt.yml", YAMLLocalisationParser.parseLocText crlf "pbt.yml" with
                | Success(lfLoc, _, _), Success(crlfLoc, _, _) ->
                    let lfEntries : CWTools.Localisation.Entry array = lfLoc.entries |> Seq.toArray
                    let crlfEntries : CWTools.Localisation.Entry array = crlfLoc.entries |> Seq.toArray
                    Expect.equal lfEntries.Length 2 "LF entry count"
                    Expect.equal crlfEntries.Length 2 "CRLF entry count"
                    let e1 = lfEntries.[0]
                    Expect.equal e1.key k1 "key1"
                    Expect.equal e1.value (if hasVer then Some ver else None) "version digits"
                    Expect.equal lfEntries.[1].key k2 "trailing comment must not swallow next line"
                    Expect.equal
                        (lfEntries |> Array.map (fun e -> e.key, e.value, e.desc))
                        (crlfEntries |> Array.map (fun e -> e.key, e.value, e.desc))
                        "LF == CRLF"
                | a, b -> failtest $"parse failed: LF={a}, CRLF={b}"
        }

        test "[commit c475355f] Complex(prefix,_,suffix) overlapping affixes never throw and match NE parity" {
            let r, randStr = makeRng 0xc475355f
            let alpha = "abcABC_0"
            let values = LowerStringSparseTrie()
            for _ = 1 to 30 do values.AddWithIDs(randStr alpha 1 4)
            let typesMap = Dictionary<string, PrefixOptimisedStringSet>()
            typesMap.["t"] <- values
            let frozen = System.Collections.Frozen.FrozenDictionary.ToFrozenDictionary(typesMap)
            let leaf = Leaf("k", Value.Int 0L, range.Zero, Operator.Equals)

            for _ = 1 to 400 do
                let p = randStr alpha 0 4
                let s = randStr alpha 0 4
                let v =
                    if r.NextDouble() < 0.4 then
                        // Force overlapping / short strings like p="ab", s="bc", v="abc"
                        if p.Length > 0 && s.Length > 0 then p + s.Substring(Math.Min(s.Length, r.Next(0, s.Length + 1)))
                        else randStr alpha 0 3
                    else
                        p + randStr alpha 0 4 + s

                let tt = TypeType.Complex(p, "t", s)
                let ids = StringResource.stringManager.InternIdentifierToken v
                let ne = FieldValidators.checkTypeFieldNE frozen tt ids
                let errRes = FieldValidators.checkTypeField frozen Severity.Error tt ids leaf OK
                let isOk = match errRes with | OK -> true | Invalid _ -> false
                Expect.equal isOk ne $"parity failed for p='{p}', s='{s}', v='{v}'"

                let expected =
                    v.Length > p.Length + s.Length
                    && v.StartsWith(p, StringComparison.OrdinalIgnoreCase)
                    && v.EndsWith(s, StringComparison.OrdinalIgnoreCase)
                    && values.Contains(v.Substring(p.Length, v.Length - p.Length - s.Length))
                Expect.equal ne expected $"exact spec failed for p='{p}', s='{s}', v='{v}'"
        }

        test "[commit e7df4754 & INV-27a] ScopeContext Push/Pop algebra and GetFrom totality for i <= 0" {
            let r, _ = makeRng 0xe7df4754
            let anyS = scopeManager.AnyScope
            let emptyCtx = { Root = anyS; From = []; FromDepth = 0; FromDepthStack = []; Scopes = [] }
            Expect.equal emptyCtx.PopScope [] "empty PopScope"
            Expect.equal emptyCtx.CurrentScope anyS "empty CurrentScope"

            for i = -10 to 10 do
                Expect.equal (emptyCtx.GetFrom i) anyS $"GetFrom({i}) on empty must not throw"

            let scopes =
                match scopeManager.AllScopes with
                | [] -> [ anyS ]
                | xs -> xs

            for _ = 1 to 200 do
                let fromList = [ for _ in 1 .. r.Next(0, 6) -> scopes.[r.Next(scopes.Length)] ]
                let stack = [ for _ in 1 .. r.Next(0, 6) -> scopes.[r.Next(scopes.Length)] ]
                let ctx = { Root = scopes.[0]; From = fromList; FromDepth = r.Next(-1, 4); FromDepthStack = []; Scopes = stack }
                let s = scopes.[r.Next(scopes.Length)]
                let pushed = ctx.PushScope(s, 0)
                Expect.equal pushed.CurrentScope s "Push sets CurrentScope"
                Expect.equal pushed.PopScope ctx.Scopes "Pop cancels Push"
                for i in [ Int32.MinValue; -1; 0; 1; fromList.Length; fromList.Length + 1 ] do
                    let got = ctx.GetFrom i
                    if i >= 1 && i <= fromList.Length then
                        Expect.equal got fromList.[i - 1] $"GetFrom({i})"
                    else
                        Expect.equal got anyS $"GetFrom({i}) out-of-range fallback"
        }

        test "[INV-16] PdxShaderPreprocessor.simplify is strictly idempotent over random boolean ASTs" {
            let r, _ = makeRng 0x16161616
            let rec genCond depth =
                if depth <= 0 then
                    match r.Next(4) with
                    | 0 -> Always
                    | 1 -> Never
                    | 2 -> Defined "DX11"
                    | _ -> Defined "OPENGL"
                else
                    match r.Next(5) with
                    | 0 -> Not(genCond (depth - 1))
                    | 1 -> And [ for _ in 1 .. r.Next(0, 4) -> genCond (depth - 1) ]
                    | 2 -> Or [ for _ in 1 .. r.Next(0, 4) -> genCond (depth - 1) ]
                    | 3 -> Defined(if r.Next(2) = 0 then "A" else "B")
                    | _ -> if r.Next(2) = 0 then Always else Never

            // Direct witness that failed prior to fix
            let witness = Not(And [ Defined "A"; Not(Defined "A") ])
            Expect.equal (simplify witness) Always "witness simplifies directly to Always"

            for _ = 1 to 500 do
                let c = genCond 3
                let s1 = simplify c
                let s2 = simplify s1
                Expect.equal s2 s1 $"simplify not idempotent on {c}: s1={s1}, s2={s2}"
        }

        test "[INV-20e] CarrierContribution.semanticFingerprint distinguishes nested child from sibling leaf" {
            let parseEntity (text: string) =
                match CKParser.parseString text "events/test.txt" with
                | Success(stmts, _, _) ->
                    let node = processNodeBasic "root" range.Zero stmts
                    { filepath = "events/test.txt"
                      logicalpath = "events/test.txt"
                      rawEntity = node
                      entity = node
                      validate = true
                      entityType = EntityType.Events
                      overwrite = Overwrite.No }
                | Failure(msg, _, _) -> failtest msg

            let e1 = parseEntity "country_event = { id = t.1 immediate = { owner = { save_event_target_as = x } } }"
            let e2 = parseEntity "country_event = { id = t.1 immediate = { owner = {} save_event_target_as = x } }"
            Expect.notEqual (CarrierContribution.semanticFingerprint e1) (CarrierContribution.semanticFingerprint e2) "nested vs sibling must not collide"
        }

        test "[commit 24880aa9] validateRedundantANDWithNOR matches 2-state boolean redundancy automaton" {
            let r, _ = makeRng 0x24880aa9
            let rec genTree depth =
                if depth <= 0 then
                    "always = yes"
                else
                    let count = r.Next(1, 3)
                    [ for _ in 1 .. count ->
                        match r.Next(4) with
                        | 0 -> $"AND = {{ {genTree (depth - 1)} }}"
                        | 1 -> $"OR = {{ {genTree (depth - 1)} }}"
                        | 2 -> $"NOR = {{ {genTree (depth - 1)} }}"
                        | _ -> "always = yes" ]
                    |> String.concat " "

            let rec countExpected (parentIsOr: bool) (node: Node) =
                node.Nodes
                |> Seq.sumBy (fun child ->
                    let redundant = parentIsOr && child.Key == "OR"
                    let nextIsOr = child.Key == "OR" || child.Key == "NOR"
                    (if redundant then 1 else 0) + countExpected nextIsOr child)

            let emptyEs = EntitySet<ComputedData>(Seq.empty)
            for _ in 1 .. 150 do
                let body = $"trigger = {{ {genTree 3} }}"
                match CKParser.parseString body "common/scripted_triggers/pbt.txt" with
                | Success(stmts, _, _) ->
                    let root = processNodeBasic "root" range.Zero stmts
                    let triggerNode = root.Nodes |> Seq.head
                    let expected = countExpected false triggerNode
                    let ent =
                        { filepath = "common/scripted_triggers/pbt.txt"
                          logicalpath = "common/scripted_triggers/pbt.txt"
                          rawEntity = root
                          entity = root
                          validate = true
                          entityType = EntityType.ScriptedTriggers
                          overwrite = Overwrite.No }
                    let data = lazy ComputedData(None, None, false, None, Some [ triggerNode ], None)
                    let es = EntitySet<ComputedData>([ struct (ent, data) ])
                    let res = validateRedundantANDWithNOR emptyEs es
                    let actual =
                        match res with
                        | OK -> 0
                        | Invalid(_, errs) -> errs.Length
                    Expect.equal actual expected $"mismatch for {body}"
                | Failure(msg, _, _) -> failtest msg
        }

        test "[INV-12] YAMLLocalisationParser handles leading UTF-8 BOM identically to BOM-free input" {
            let r, randStr = makeRng 0x00121212
            for _ in 1 .. 150 do
                let k = "bom_" + randStr lowerAlpha 1 10
                let v = randStr "abcABC 0123_!" 0 20
                let withComment = if r.NextDouble() < 0.5 then "# header comment\n" else ""
                let plain = $"{withComment}l_english:\n {k}:0 \"{v}\"\n"
                let withBom = "\uFEFF" + plain
                match YAMLLocalisationParser.parseLocText plain "a.yml", YAMLLocalisationParser.parseLocText withBom "a.yml" with
                | Success(p, _, _), Success(b, _, _) ->
                    Expect.equal b.key p.key "language header must not retain BOM"
                    let pe : CWTools.Localisation.Entry array = p.entries |> Seq.toArray
                    let be : CWTools.Localisation.Entry array = b.entries |> Seq.toArray
                    Expect.equal (be |> Array.map (fun e -> e.key, e.value, e.desc)) (pe |> Array.map (fun e -> e.key, e.value, e.desc)) "entries match"
                | a, b -> failtest $"BOM parse failed: plain={a}, bom={b}"

            match YAMLLocalisationParser.parseLocText "\uFEFF# only comment\n" "empty.yml" with
            | Success(e, _, _) -> Expect.equal e.entries.Count 0 "BOM empty file"
            | other -> failtest $"BOM empty file failed: {other}"
        }

        test "[INV-24c] Scope IComparable<Scope> and IComparable agree in sign and form a strict total order" {
            let scopes = [ for b in 0uy .. 31uy -> Scope(b) ]
            for a in scopes do
                let ia = box a :?> IComparable
                let ga = a :> IComparable<Scope>
                Expect.equal (Math.Sign(ga.CompareTo a)) 0 "generic reflexive"
                Expect.equal (Math.Sign(ia.CompareTo a)) 0 "nongeneric reflexive"
                for b in scopes do
                    let sg = Math.Sign(ga.CompareTo b)
                    let so = Math.Sign(ia.CompareTo b)
                    let expected = Math.Sign(a.Tag.CompareTo b.Tag)
                    Expect.equal sg so $"generic vs nongeneric mismatch for ({a.Tag},{b.Tag})"
                    Expect.equal sg expected $"ascending tag order for ({a.Tag},{b.Tag})"
                    Expect.equal sg -(Math.Sign((b :> IComparable<Scope>).CompareTo a)) "antisymmetric"
        }

        test "[INV-09c] ErrorCache.Cleanup purges stale cross-file errors from deleted source while keeping live duplicates" {
            let mkEntity path =
                let node = Node("root", range.Zero)
                { filepath = path
                  logicalpath = path
                  rawEntity = node
                  entity = node
                  validate = true
                  entityType = EntityType.Events
                  overwrite = Overwrite.No }

            let mkErr target code msg : CWError =
                { code = code
                  severity = Severity.Error
                  range = mkRange target (mkPos 1 0) (mkPos 1 4)
                  keyLength = 4
                  message = msg
                  data = None
                  relatedErrors = None }

            let cache = ErrorCache()
            let srcDead = mkEntity "events/dead.txt"
            let srcLive = mkEntity "events/live.txt"
            let tgt = "events/target.txt"
            let tgtEnt = mkEntity tgt
            let uniqueErr = mkErr tgt "CW901" "only from dead"
            let sharedErr = mkErr tgt "CW902" "from both"

            cache.AddErrorsGeneratedByFile(srcDead, [ uniqueErr; sharedErr ]) |> ignore
            cache.AddErrorsGeneratedByFile(srcLive, [ sharedErr ]) |> ignore
            Expect.equal (cache.GetNonSelfErrorsForFile tgtEnt |> Option.defaultValue []).Length 2 "both errors initially present"

            cache.Cleanup(Set.ofList [ srcLive.filepath; tgt ])
            let after = cache.GetNonSelfErrorsForFile tgtEnt |> Option.defaultValue []
            Expect.equal after [ sharedErr ] "dead-only error removed, live duplicate preserved"

            cache.Cleanup(Set.ofList [ tgt ])
            Expect.isEmpty (cache.GetNonSelfErrorsForFile tgtEnt |> Option.defaultValue []) "no errors left once all sources deleted"
        }

        test "[INV-28a] CwtProjectIndex inject cycle detection flags exact cycle edges and stays polynomial on diamond DAGs" {
            let r, _ = makeRng 0x00282828
            let root = System.IO.Path.GetFullPath(System.IO.Path.Combine(System.IO.Path.GetTempPath(), "cwt-cycle-pbt"))

            // Direct witness: A -> B -> C -> B (A -> B is a lead-in edge, NOT on a cycle)
            let files =
                [ System.IO.Path.Combine(root, "a.cwt"), "## inject = b.cwt@block/*\nblock = { a = 1 }\n"
                  System.IO.Path.Combine(root, "b.cwt"), "## inject = c.cwt@block/*\nblock = { a = 1 }\n"
                  System.IO.Path.Combine(root, "c.cwt"), "## inject = b.cwt@block/*\nblock = { a = 1 }\n" ]
            let snap = CwtProjectIndex.buildSnapshot 1L 100 100000L root files
            let c401 (f: string) =
                snap.diagnosticsByFile
                |> Map.tryFind (CwtProjectIndex.normalizePath f)
                |> Option.defaultValue []
                |> List.filter (fun d -> d.code = "CWT401")
                |> List.length
            Expect.equal (c401 (System.IO.Path.Combine(root, "a.cwt"))) 0 "lead-in edge A->B must not report CWT401"
            Expect.equal (c401 (System.IO.Path.Combine(root, "b.cwt"))) 1 "cycle edge B->C reports CWT401"
            Expect.equal (c401 (System.IO.Path.Combine(root, "c.cwt"))) 1 "cycle edge C->B reports CWT401"

            // Random 5-node directed graphs vs Floyd-Warshall ground truth
            for _ in 1 .. 60 do
                let n = 5
                let adj = Array2D.init n n (fun _ _ -> r.NextDouble() < 0.35)
                let reach = Array2D.copy adj
                for k in 0 .. n - 1 do
                    for i in 0 .. n - 1 do
                        for j in 0 .. n - 1 do
                            if reach.[i, k] && reach.[k, j] then reach.[i, j] <- true
                let gFiles =
                    [ for i in 0 .. n - 1 do
                        let lines = [ for j in 0 .. n - 1 do if adj.[i, j] then yield $"## inject = n{j}.cwt@block/*" ]
                        yield System.IO.Path.Combine(root, $"n{i}.cwt"), String.concat "\n" lines + "\nblock = { a = 1 }\n" ]
                let gSnap = CwtProjectIndex.buildSnapshot 1L 100 100000L root gFiles
                for i in 0 .. n - 1 do
                    let expected = [ for j in 0 .. n - 1 do if adj.[i, j] && (i = j || reach.[j, i]) then yield j ].Length
                    let actual =
                        gSnap.diagnosticsByFile
                        |> Map.tryFind (CwtProjectIndex.normalizePath (System.IO.Path.Combine(root, $"n{i}.cwt")))
                        |> Option.defaultValue []
                        |> List.filter (fun d -> d.code = "CWT401")
                        |> List.length
                    Expect.equal actual expected $"node n{i} cycle edge count mismatch"

            // 18-layer diamond DAG must finish without exponential blowup and report 0 cycles
            let diamond =
                [ for i in 0 .. 17 do
                    yield System.IO.Path.Combine(root, $"d{i}a.cwt"), $"## inject = d{i + 1}a.cwt@block/*\n## inject = d{i + 1}b.cwt@block/*\nblock = {{ a = 1 }}\n"
                    yield System.IO.Path.Combine(root, $"d{i}b.cwt"), $"## inject = d{i + 1}a.cwt@block/*\n## inject = d{i + 1}b.cwt@block/*\nblock = {{ a = 1 }}\n"
                  yield System.IO.Path.Combine(root, "d18a.cwt"), "block = { a = 1 }\n"
                  yield System.IO.Path.Combine(root, "d18b.cwt"), "block = { a = 1 }\n" ]
            let dSnap = CwtProjectIndex.buildSnapshot 1L 100 100000L root diamond
            let dCycles =
                dSnap.diagnosticsByFile
                |> Map.toSeq
                |> Seq.collect snd
                |> Seq.filter (fun d -> d.code = "CWT401")
                |> Seq.length
            Expect.equal dCycles 0 "diamond DAG has zero cycles"
        }

        test "[Perf-Eq] NameSuggestion.levenshteinWithin (banded + ASCII fastLower) matches full-matrix reference" {
            let r, randStr = makeRng 0x1e7e5410
            let fullRef (a: string) (b: string) =
                let la, lb = a.Length, b.Length
                let dp = Array2D.zeroCreate<int> (la + 1) (lb + 1)
                for i in 0 .. la do dp.[i, 0] <- i
                for j in 0 .. lb do dp.[0, j] <- j
                for i in 1 .. la do
                    let ca = Char.ToLowerInvariant a.[i - 1]
                    for j in 1 .. lb do
                        let cost = if ca = Char.ToLowerInvariant b.[j - 1] then 0 else 1
                        dp.[i, j] <- min (min (dp.[i - 1, j] + 1) (dp.[i, j - 1] + 1)) (dp.[i - 1, j - 1] + cost)
                dp.[la, lb]

            let alpha = "abcABCxyz_01éÉ"
            for _ in 1 .. 1000 do
                let a = randStr alpha 0 18
                let b =
                    if r.NextDouble() < 0.5 && a.Length > 0 then
                        let chars = a.ToCharArray()
                        let edits = r.Next(0, 4)
                        for _ in 1 .. edits do
                            chars.[r.Next(chars.Length)] <- alpha.[r.Next(alpha.Length)]
                        System.String(chars)
                    else
                        randStr alpha 0 18
                let maxDist = r.Next(-1, 5)
                let dist = fullRef a b
                let expected = if maxDist >= 0 && dist <= maxDist then ValueSome dist else ValueNone
                let actual = NameSuggestion.levenshteinWithin maxDist a b
                Expect.equal actual expected $"levenshteinWithin({maxDist}, '{a}', '{b}')"
        }

        test "[INV-28b] PdxShaderProject cyclic include reports closed forward-ordered cyclePath" {
            let root = System.IO.Path.GetFullPath(System.IO.Path.Combine(System.IO.Path.GetTempPath(), "shader-cycle-pbt"))
            for k in 2 .. 6 do
                let names = [ for i in 0 .. k - 1 -> if i = 0 then $"s{i}.shader" else $"s{i}.fxh" ]
                let snaps =
                    [ for i in 0 .. k - 1 do
                        let next = names.[(i + 1) % k]
                        let full = System.IO.Path.Combine(root, names.[i])
                        yield PdxShaderProject.createSnapshot PdxShaderProject.ShaderOrigin.Workspace full $"gfx/FX/{names.[i]}" $"Includes = {{\n\t\"{next}\"\n}}\n" ]
                let cu = PdxShaderProject.buildCompileUnit snaps snaps.[0]
                let cyclePaths =
                    cu.problems
                    |> List.choose (function
                        | PdxShaderProject.CyclicInclude(_, _, _, _, p) -> Some(p |> List.map System.IO.Path.GetFileName)
                        | _ -> None)
                let expected = names @ [ names.[0] ]
                Expect.equal cyclePaths [ expected ] $"cycle of length {k} must be forward-ordered & closed"
        }

        test "[Perf-Eq] YAMLLocalisationParser fast scanner matches FParsec grammar on random inputs" {
            let r, randStr = makeRng 0x10c0fa57
            let valAlpha = "abcABC 0123_\"#!$[]é中"
            for _ in 1 .. 300 do
                let bom = if r.NextDouble() < 0.3 then "\uFEFF" else ""
                let eol = if r.NextDouble() < 0.5 then "\r\n" else "\n"
                let lineCount = r.Next(0, 10)
                let bodyLines =
                    [ for _ in 1 .. lineCount do
                        match r.Next(5) with
                        | 0 -> yield " # comment " + randStr "abc:012" 0 10
                        | 1 -> yield ""
                        | _ ->
                            let k = "k_" + randStr lowerAlpha 1 8
                            let ver = if r.NextDouble() < 0.7 then string (r.Next(0, 999)) else ""
                            let sp = if r.NextDouble() < 0.5 then " " else "\t"
                            let d = randStr valAlpha 0 18
                            yield $"{sp}{k}:{ver} \"{d}\"" ]
                let text =
                    if r.NextDouble() < 0.1 then
                        bom + String.concat eol [ "# empty"; "   " ]
                    elif r.NextDouble() < 0.1 then
                        // Malformed input must trigger identical Failure fallback
                        bom + "l_english:" + eol + " broken_without_colon" + eol
                    else
                        bom + "l_english:" + eol + String.concat eol bodyLines + eol
                let fast = YAMLLocalisationParser.parseLocText text "diff.yml"
                let slow = runParserOnString YAMLLocalisationParser.file () "diff.yml" text
                match fast, slow with
                | Success(fLoc, _, _), Success(sLoc, _, _) ->
                    Expect.equal fLoc.key sLoc.key "header key parity"
                    let fe : CWTools.Localisation.Entry array = fLoc.entries |> Seq.toArray
                    let se : CWTools.Localisation.Entry array = sLoc.entries |> Seq.toArray
                    Expect.equal fe.Length se.Length "entry count parity"
                    for j in 0 .. fe.Length - 1 do
                        Expect.equal fe.[j].key se.[j].key $"entry[{j}].key"
                        Expect.equal fe.[j].value se.[j].value $"entry[{j}].value"
                        Expect.equal fe.[j].desc se.[j].desc $"entry[{j}].desc"
                        Expect.equal fe.[j].position se.[j].position $"entry[{j}].position"
                        Expect.equal fe.[j].errorRange se.[j].errorRange $"entry[{j}].errorRange"
                | Failure(fm, _, _), Failure(sm, _, _) ->
                    Expect.equal fm sm "failure message parity"
                | a, b -> failtest $"parity mismatch on '{text}': fast={a}, slow={b}"
        }

        test "[commit 637857e8] ChangeLocScope.isIdentifierShaped matches exact identifier predicate" {
            let _, randStr = makeRng 0x637857e8
            let mixed = "abcABC0129_ .:-?!$[]@é"
            Expect.isFalse (CWTools.Process.Localisation.ChangeLocScope.isIdentifierShaped "") "empty rejected"
            for _ in 1 .. 500 do
                let s = randStr mixed 0 16
                let expected =
                    s.Length > 0
                    && Char.IsLetter s.[0]
                    && (s |> Seq.forall (fun c -> Char.IsLetterOrDigit c || c = '_'))
                Expect.equal (CWTools.Process.Localisation.ChangeLocScope.isIdentifierShaped s) expected $"isIdentifierShaped('{s}')"
        }

        test "[commit aea3f5d8] computeEventFromChain inherits caller ROOT (not CurrentScope) when no scopes.from override" {
            let r, _ = makeRng 0x0aea3f5d
            let scopes = [ for b in 1uy .. 8uy -> Scope(b) ]
            let resolver (_ctx: ScopeContext) (expr: string) =
                match expr with
                | "override_a" -> scopes.[6]
                | "override_b" -> scopes.[7]
                | _ -> scopes.[0]

            for _ in 1 .. 250 do
                let rootS = scopes.[r.Next(scopes.Length)]
                let stackLen = r.Next(1, 6)
                let stack = [ for _ in 1 .. stackLen -> scopes.[r.Next(scopes.Length)] ]
                let fromList = [ for _ in 0 .. r.Next(0, 4) - 1 -> scopes.[r.Next(scopes.Length)] ]
                let ctx = { Root = rootS; From = fromList; FromDepth = 0; FromDepthStack = []; Scopes = stack }

                // Plain event call without `scopes = { ... }` must prepend Root regardless of CurrentScope
                let plainCall = Node("country_event", range.Zero)
                plainCall.AllArray <- [| LeafC(Leaf("id", Value.String(StringResource.stringManager.InternIdentifierToken "t.1"), range.Zero, Operator.Equals)) |]
                let plainChain = CWTools.Games.Stellaris.STLGameFunctions.computeEventFromChain resolver ctx plainCall
                Expect.equal plainChain (rootS :: fromList) "default FROM chain prepends caller Root, not iterator CurrentScope"

                // Explicit `scopes = { from = override_a }` replaces only slot 0 and truncates at 4
                let overrideCall = Node("country_event", range.Zero)
                let scopesBlock = Node("scopes", range.Zero)
                scopesBlock.AllArray <- [| LeafC(Leaf("from", Value.String(StringResource.stringManager.InternIdentifierToken "override_a"), range.Zero, Operator.Equals)) |]
                overrideCall.AllArray <- [| NodeC scopesBlock |]
                let ovChain = CWTools.Games.Stellaris.STLGameFunctions.computeEventFromChain resolver ctx overrideCall
                Expect.isLessThanOrEqual ovChain.Length 4 "override chain bounded to 4"
                Expect.equal ovChain.[0] scopes.[6] "slot 0 replaced by explicit scopes.from"
                let expectedTail = (rootS :: fromList) |> List.tail |> List.truncate 3
                Expect.equal ovChain.Tail expectedTail "remaining FROM slots preserved"
        }

        test "[commit 1fd38b10] ValueType.CK2DNA and CK2DNAProperty match exact predicate across checkValidValue and NE" {
            let _, randStr = makeRng 0x1fd38b10
            let emptyVars = System.Collections.Frozen.FrozenDictionary.ToFrozenDictionary(Dictionary<string, PrefixOptimisedStringSet>())
            let emptyEnums = System.Collections.Frozen.FrozenDictionary.ToFrozenDictionary(Dictionary<string, string * PrefixOptimisedStringSet>())
            let leaf = Leaf("dna", Value.Int 0L, range.Zero, Operator.Equals)
            let alpha = "abcXYZ0129_-"

            for _ in 1 .. 300 do
                let s = randStr alpha 1 42
                let ids = StringResource.stringManager.InternIdentifierToken s
                let isDnaChar c = Char.IsLetter c || c = '0'
                let allOk = s |> Seq.forall isDnaChar

                let dnaErr = FieldValidators.checkValidValue emptyVars emptyEnums [||] Severity.Error ValueType.CK2DNA ids leaf OK
                let dnaNe = FieldValidators.checkValidValueNE emptyVars emptyEnums [||] ValueType.CK2DNA ids
                let dnaOk = match dnaErr with | OK -> true | Invalid _ -> false
                Expect.equal dnaOk dnaNe $"CK2DNA parity for '{s}'"
                Expect.equal dnaNe (s.Length = 11 && allOk) $"CK2DNA spec for '{s}'"

                let propErr = FieldValidators.checkValidValue emptyVars emptyEnums [||] Severity.Error ValueType.CK2DNAProperty ids leaf OK
                let propNe = FieldValidators.checkValidValueNE emptyVars emptyEnums [||] ValueType.CK2DNAProperty ids
                let propOk = match propErr with | OK -> true | Invalid _ -> false
                Expect.equal propOk propNe $"CK2DNAProperty parity for '{s}'"
                Expect.equal propNe (s.Length <= 39 && allOk) $"CK2DNAProperty spec for '{s}'"
        }

        test "[INV-19] ScriptedParamsSnapshot.refreshFile matches full build across random global var updates and deletions" {
            let r, _ = makeRng 0x00191919
            let filePool =
                [| "common/scripted_variables/00_a.txt"
                   "common/scripted_variables/01_b.txt"
                   "common/scripted_variables/02_c.txt"
                   "events/non_global.txt" |]
            let varPool = [| "@x"; "@y"; "@z" |]
            let rm =
                ResourceManager<ComputedData>(
                    (fun _ -> ComputedData(None, None, false, None, None, None)),
                    (fun _ _ -> ()),
                    System.Text.Encoding.UTF8,
                    System.Text.Encoding.UTF8,
                    false
                )
            let api = rm.Api
            let lu = Lookup()
            let mutable snap = ScriptedParamsSnapshot.build api lu

            for step in 1 .. 150 do
                let fp = filePool.[r.Next(filePool.Length)]
                if r.NextDouble() < 0.35 then
                    api.RemoveFile fp |> ignore
                else
                    let count = r.Next(0, 4)
                    let text =
                        [ for _ in 1 .. count -> $"{varPool.[r.Next(varPool.Length)]} = {r.Next(1, 99)}" ]
                        |> String.concat "\n"
                    let input =
                        EntityResourceInput
                            { scope = "mod"
                              filepath = fp
                              logicalpath = fp
                              filetext = text
                              validate = true }
                    api.UpdateFile input |> ignore
                snap <- ScriptedParamsSnapshot.refreshFile api lu snap fp
                let rebuilt = ScriptedParamsSnapshot.build api lu
                Expect.equal snap.globalVarValues rebuilt.globalVarValues $"step {step} globalVarValues diverged after editing {fp}"
                Expect.equal snap.fileLocalVariables rebuilt.fileLocalVariables $"step {step} fileLocalVariables diverged"
        }

        test "[Perf-Eq] ParameterSubstitution.replace matches legacy Regex with and without defaults" {
            let r = System.Random(0x50415241)
            let rxWithDef = System.Text.RegularExpressions.Regex(@"\$([^$|]+)(?:\|([^$]*))?\$")
            let rxNoDef = System.Text.RegularExpressions.Regex(@"\$([^$|]+)\$")
            let alphabet = [| "$"; "|"; "A"; "B"; "foo"; "bar"; "1"; "_"; " "; "\n"; "x" |]

            for trial in 1 .. 500 do
                let dict = Dictionary<string, string>(StringComparer.Ordinal)
                if r.Next(2) = 0 then dict.["A"] <- "valA"
                if r.Next(2) = 0 then dict.["B"] <- ""
                if r.Next(2) = 0 then dict.["foo"] <- "$BAR$"
                if r.Next(2) = 0 then dict.["bar"] <- "123|456"
                let len = r.Next(0, 22)
                let sb = System.Text.StringBuilder()
                for _ in 1 .. len do
                    sb.Append(alphabet.[r.Next(alphabet.Length)]) |> ignore
                let text = sb.ToString()

                let expectedWithDef =
                    rxWithDef.Replace(text, fun m ->
                        match dict.TryGetValue(m.Groups.[1].Value) with
                        | true, v -> v
                        | false, _ when m.Groups.[2].Success -> m.Groups.[2].Value
                        | false, _ -> m.Value)
                let actualWithDef = ParameterSubstitution.replace dict true text
                Expect.equal actualWithDef expectedWithDef $"trial {trial} withDef mismatch for [%s{text}]"

                let expectedNoDef =
                    rxNoDef.Replace(text, fun m ->
                        match dict.TryGetValue(m.Groups.[1].Value) with
                        | true, v -> v
                        | false, _ -> m.Value)
                let actualNoDef = ParameterSubstitution.replace dict false text
                Expect.equal actualNoDef expectedNoDef $"trial {trial} noDef mismatch for [%s{text}]"
        }

        test "[Perf-Eq] CKParser.parseString fast scanner matches FParsec AST and exact ranges" {
            let r = System.Random(0x434B5052)
            let ops = [| "="; "=="; "!="; "<="; ">="; "?="; "? ="; "<"; ">" |]
            let keys = [| "id"; "limit"; "owner"; "rgb_color"; "hsv_flag"; "@var_1"; "event_target:foo"; "\"quoted_key\""; "\" spaced\"" |]
            let eols = [| "\n"; "\r\n"; "\r" |]

            let rec genVal (depth: int) : string =
                let kind = r.Next(if depth >= 3 then 10 else 12)
                match kind with
                | 0 -> "yes"
                | 1 -> "no"
                | 2 -> "yesterday"
                | 3 -> "00042"
                | 4 -> string (r.Next(-99999, 99999))
                | 5 -> $"{r.Next(-50, 50)}.{r.Next(0, 999)}"
                | 6 -> "some_ident_123"
                | 7 -> "\"hello \\\"world\\\" \\\\ path\""
                | 8 -> "@[ 1 + $X$ * 2 ]"
                | 9 ->
                    match r.Next(4) with
                    | 0 -> $"rgb {{ {r.Next(256)} {r.Next(256)} {r.Next(256)} }}"
                    | 1 -> $"RGB {{ 1 2 3 4 }}"
                    | 2 -> "hsv { 0.1 0.5 0.9 }"
                    | _ -> "hsv 360 { 0.2 0.4 0.6 0.8 }"
                | 10 -> "{ " + genStmts (depth + 1) (r.Next(0, 4)) + " }"
                | _ -> "foo/bar,baz"

            and genStmts (depth: int) (count: int) : string =
                let sb = System.Text.StringBuilder()
                for _ in 1 .. count do
                    let eol = eols.[r.Next(eols.Length)]
                    match r.Next(6) with
                    | 0 -> sb.Append("# comment ").Append(r.Next(100)).Append(eol) |> ignore
                    | 1 -> sb.Append(genVal depth).Append(if r.Next(2) = 0 then " " else eol) |> ignore
                    | _ ->
                        let k = keys.[r.Next(keys.Length)]
                        let op = ops.[r.Next(ops.Length)]
                        let v = genVal depth
                        sb.Append(k).Append(" ").Append(op).Append(" ").Append(v).Append(eol) |> ignore
                sb.ToString()

            let rec rangesEq (r1: CWTools.Utilities.Position.range) (r2: CWTools.Utilities.Position.range) =
                r1.FileIndex = r2.FileIndex
                && r1.StartLine = r2.StartLine
                && r1.StartColumn = r2.StartColumn
                && r1.EndLine = r2.EndLine
                && r1.EndColumn = r2.EndColumn

            let rec valEq (v1: Value) (v2: Value) =
                match v1, v2 with
                | Value.String a, Value.String b -> a = b
                | Value.QString a, Value.QString b -> a = b
                | Value.Int a, Value.Int b -> a = b
                | Value.Float a, Value.Float b -> a = b
                | Value.Bool a, Value.Bool b -> a = b
                | Value.Clause a, Value.Clause b -> stmtsEq a b
                | _ -> false

            and stmtEq (s1: Statement) (s2: Statement) =
                match s1, s2 with
                | CommentStatement c1, CommentStatement c2 -> c1.Comment = c2.Comment && rangesEq c1.Position c2.Position
                | Value(r1, v1), Value(r2, v2) -> rangesEq r1 r2 && valEq v1 v2
                | KeyValue(PosKeyValue(r1, KeyValueItem(k1, v1, o1))), KeyValue(PosKeyValue(r2, KeyValueItem(k2, v2, o2))) ->
                    rangesEq r1 r2 && k1 = k2 && o1 = o2 && valEq v1 v2
                | _ -> false

            and stmtsEq (a: Statement list) (b: Statement list) =
                a.Length = b.Length && List.forall2 stmtEq a b

            let edgeCases =
                [ ""
                  "   \r\n\t  "
                  "a < b"
                  "a > b"
                  "a = 1\nb < c"
                  "k = { a < b c > d }"
                  "k = -0\nk2 = -007\nk3 = 007\nk4 = 0"
                  "k = 9223372036854775807\nk2 = -9223372036854775808"
                  "k = 9999999999999999999999999"
                  "k = 1e5\nk2 = 0x10\nk3 = 1.\nk4 = .5"
                  "k = \"multi\nline\"\nk2 = \"multi\r\nline\""
                  "\" leading\" = 1"
                  "@[a = b]"
                  "rgb_bad_val"
                  "unclosed = { a = 1"
                  "bad ! 1"
                  "\uFEFFa = 1" ]

            let mutable fastHits = 0
            let checkDoc label (text: string) =
                let fastRes = CKParser.tryParseStringFast text "pbt.txt"
                if fastRes.IsSome then fastHits <- fastHits + 1
                let actual = CKParser.parseString text "pbt.txt"
                let expected = CKParser.parseStringFParsec text "pbt.txt"
                match actual, expected with
                | FParsec.CharParsers.Success(a, (), ap), FParsec.CharParsers.Success(e, (), ep) ->
                    Expect.isTrue (stmtsEq a e) $"{label}: AST/range mismatch for:\n{text}\nfast={a}\nfparsec={e}"
                    Expect.equal (ap.Line, ap.Column) (ep.Line, ep.Column) $"{label}: endPos mismatch for:\n{text}"
                | FParsec.CharParsers.Failure(am, _, _), FParsec.CharParsers.Failure(em, _, _) ->
                    Expect.equal am em $"{label}: Failure message mismatch"
                | _ ->
                    failtest $"{label}: Success/Failure diverged for:\n{text}\nactual={actual}\nexpected={expected}"

            for idx, ec in List.indexed edgeCases do
                checkDoc $"edge-{idx}" ec

            for trial in 1 .. 500 do
                let doc = genStmts 0 (r.Next(0, 8))
                checkDoc $"trial-{trial}" doc

            Expect.isGreaterThan fastHits 240 $"FastCKParser should handle mixed edge-case docs directly (got {fastHits})"

            let stdKeys = [| "id"; "limit"; "owner"; "days"; "weight"; "rgb_color"; "@var_1"; "event_target:foo"; "\"quoted_key\"" |]
            let stdOps = [| "="; "=="; "!="; "<="; ">="; "?=" |]
            let mutable stdHits = 0
            for trial in 1 .. 200 do
                let sb = System.Text.StringBuilder()
                for _ in 1 .. r.Next(1, 8) do
                    let k = stdKeys.[r.Next(stdKeys.Length)]
                    let op = stdOps.[r.Next(stdOps.Length)]
                    let v = genVal 1
                    sb.Append(k).Append(" ").Append(op).Append(" ").Append(v).Append("\n") |> ignore
                let doc = sb.ToString()
                if (CKParser.tryParseStringFast doc "std.txt").IsSome then stdHits <- stdHits + 1
                checkDoc $"std-{trial}" doc
            Expect.isGreaterThan stdHits 180 $"FastCKParser should hit >90%% on standard PDX docs (got {stdHits}/200)"
        }

        test "[INV-12b] YAMLLocalisationService.GetDesc matches last-wins ValueMap across duplicate keys" {
            let r = System.Random(0x12B012B0)
            let keyPool = [| "k_alpha"; "k_beta"; "k_gamma"; "k_delta"; "k_eps" |]
            let valAlpha = "abcdefghijklmnopqrstuvwxyz0123456789 _-"
            let randText () =
                let n = r.Next(1, 14)
                String.init n (fun _ -> string valAlpha.[r.Next(valAlpha.Length)])

            for trial in 1 .. 150 do
                let sb = System.Text.StringBuilder("l_english:\n")
                let expected = Dictionary<string, string>(StringComparer.Ordinal)
                let count = r.Next(2, 18)
                for _ in 1 .. count do
                    let k = keyPool.[r.Next(keyPool.Length)]
                    let v = $"\"{randText ()}\""
                    sb.Append(" ").Append(k).Append(":").Append(r.Next(0, 3)).Append(" ").Append(v).Append("\n") |> ignore
                    expected.[k] <- v
                let svc = CWTools.Localisation.STL.STLLocalisationService([ ("test_l_english.yml", sb.ToString()) ])
                let api = (svc :> ILocalisationAPICreator).Api(Lang.STL STLLang.English)
                for kv in expected do
                    let fromDesc = api.GetDesc kv.Key
                    let fromMap = api.ValueMap.TryFind kv.Key |> Option.map (fun e -> e.desc)
                    Expect.equal (Some fromDesc) fromMap $"trial {trial}: GetDesc diverged from ValueMap for {kv.Key}"
                    Expect.equal fromDesc kv.Value $"trial {trial}: GetDesc was not last-wins for {kv.Key}"
        }

        test "[INV-15a] PdxShaderProject.cleanDslText preserves exact length, newlines, and clears nested [[...]] blocks" {
            let r = System.Random(0x15A015A0)
            let tokens = [| "float x = a[0];"; "arr[i + b[1]] = 2;"; "\"str ]] inside\";"; "// ]] comment"; "/* ]] */"; "code_ident" |]
            for trial in 1 .. 150 do
                let bodyCount = r.Next(1, 6)
                let innerLines =
                    [ for _ in 1 .. bodyCount -> tokens.[r.Next(tokens.Length)] ]
                    |> String.concat "\n"
                let src = $"Effect MyFx\n{{\n\tCode\n\t[[\n{innerLines}\n\t]]\n\tAfter = yes\n}}\n"
                let cleaned = PdxShaderProject.cleanDslText src
                Expect.equal cleaned.Length src.Length $"trial {trial}: length must be strictly preserved"
                for i = 0 to src.Length - 1 do
                    if src.[i] = '\n' || src.[i] = '\r' then
                        Expect.equal cleaned.[i] src.[i] $"trial {trial}: newline at offset {i} must stay intact"
                Expect.isTrue (cleaned.Contains("Effect MyFx")) $"trial {trial}: outer prefix kept"
                Expect.isTrue (cleaned.Contains("After = yes")) $"trial {trial}: outer suffix after nested brackets kept"
                Expect.isFalse (cleaned.Contains("code_ident")) $"trial {trial}: inner HLSL body cleared"
        }

        test "[INV-15b] PdxShaderSyntax.lex treats LF and CRLF backslash line continuations equivalently" {
            let r = System.Random(0x15B015B0)
            let parts = [| "ALPHA"; "BETA_1"; "(1 + 2)"; "foo(x)"; "BAR" |]
            for trial in 1 .. 150 do
                let n = r.Next(2, 5)
                let chosen = [ for _ in 1 .. n -> parts.[r.Next(parts.Length)] ]
                let bodyLf = chosen |> String.concat " \\\n    "
                let bodyCrlf = chosen |> String.concat " \\\r\n    "
                let srcLf = $"#define M {bodyLf}\nEffect E {{ Value = 1 }}\n"
                let srcCrlf = $"#define M {bodyCrlf}\r\nEffect E {{ Value = 1 }}\r\n"
                let toksLf, diagLf = PdxShaderSyntax.lex srcLf
                let toksCrlf, diagCrlf = PdxShaderSyntax.lex srcCrlf
                Expect.equal diagCrlf.Length diagLf.Length $"trial {trial}: diagnostic count differs"
                let kindsLf = toksLf |> Array.map (fun t -> t.kind)
                let kindsCrlf = toksCrlf |> Array.map (fun t -> t.kind)
                Expect.equal kindsCrlf kindsLf $"trial {trial}: token kinds diverge between LF and CRLF continuation"
                let normText (s: string) = s.Replace("\r\n", "\n")
                Expect.equal (toksCrlf |> Array.map (fun t -> normText t.text)) (toksLf |> Array.map (fun t -> normText t.text)) $"trial {trial}: normalized token text differs"
        }

        test "[INV-16b] PdxShaderPreprocessor defined(X) == / != integer literals match C/HLSL truth table" {
            let ops = [| "=="; "!=" |]
            let lits = [| 0; 1; 2; 42 |]
            let macroStates : (string option) array = [| None; Some "0"; Some "1"; Some "2" |]
            for op in ops do
                for lit in lits do
                    for swap in [ false; true ] do
                        let expr = if swap then $"{lit} {op} defined(FOO)" else $"defined(FOO) {op} {lit}"
                        let cond = PdxShaderPreprocessor.parseCondition expr
                        for st in macroStates do
                            let env : PdxShaderPreprocessor.MacroEnvironment =
                                match st with
                                | None -> { defined = Set.empty; values = Map.empty }
                                | Some v -> { defined = Set.singleton "FOO"; values = Map.ofList [ "FOO", v ] }
                            let isDef = if st.IsSome then 1 else 0
                            let expected =
                                let b = if op = "==" then isDef = lit else isDef <> lit
                                if b then ConditionTrue else ConditionFalse
                            let actual = PdxShaderPreprocessor.evaluate env cond
                            Expect.equal actual expected $"expr='{expr}', macro={st}, cond={cond}"
            // Negative integer literal degrades conservatively to UnknownCondition (tokenizer only scans unsigned digits)
            let negCond = PdxShaderPreprocessor.parseCondition "defined(FOO) == -1"
            Expect.equal (PdxShaderPreprocessor.evaluate { defined = Set.empty; values = Map.empty } negCond) ConditionUnknown "negative literal stays conservative"
        }

        test "[INV-21b] Length-prefixed canonical parameter encoding is uniquely decodable under delimiter injection" {
            let encode (ps: (string * string) list) =
                let arr = Array.ofList ps
                for i = 1 to arr.Length - 1 do
                    let cur = arr.[i]
                    let mutable j = i - 1
                    while j >= 0 && String.CompareOrdinal(fst arr.[j], fst cur) > 0 do
                        arr.[j + 1] <- arr.[j]
                        j <- j - 1
                    arr.[j + 1] <- cur
                let sb = System.Text.StringBuilder()
                for k, v in arr do
                    sb.Append(k.Length).Append(':').Append(k).Append(v.Length).Append(':').Append(v) |> ignore
                sb.ToString()

            let decode (s: string) =
                let res = ResizeArray<string * string>()
                let mutable i = 0
                let readToken () =
                    let colon = s.IndexOf(':', i)
                    let len = Int32.Parse(s.Substring(i, colon - i), CultureInfo.InvariantCulture)
                    let tok = s.Substring(colon + 1, len)
                    i <- colon + 1 + len
                    tok
                while i < s.Length do
                    let k = readToken ()
                    let v = readToken ()
                    res.Add(k, v)
                List.ofSeq res

            let r = System.Random(0x21B021B0)
            let alpha = "AB01=;:|\\"
            let randS () = String.init (r.Next(0, 10)) (fun _ -> string alpha.[r.Next(alpha.Length)])
            // Direct regression witness from pre-fix INV-21
            Expect.notEqual (encode [ ("A", "1;B=2") ]) (encode [ ("A", "1"); ("B", "2") ]) "delimiter injection must not collide"
            for trial in 1 .. 300 do
                let ps = [ for _ in 1 .. r.Next(0, 7) -> randS (), randS () ]
                let sorted = ps |> List.sortBy fst
                let enc = encode ps
                Expect.equal (decode enc) sorted $"trial {trial}: encode/decode failed round-trip"
        }

        test "[INV-29] ValueClause.FirstKey and SecondKey never throw for 0..6 keys" {
            let r = System.Random(0x00290029)
            for n in 0 .. 6 do
                let raw = [| for i in 1 .. n -> $"k_{i}_{r.Next(100)}" |]
                let vals = raw |> Array.map (fun s -> Value.String(StringResource.stringManager.InternIdentifierToken s))
                let vc = ValueClause(vals, range.Zero)
                Expect.equal vc.Keys.Length n $"Keys.Length mismatch for n={n}"
                Expect.equal vc.FirstKey (if n >= 1 then Some raw.[0] else None) $"FirstKey mismatch for n={n}"
                Expect.equal vc.SecondKey (if n >= 2 then Some raw.[1] else None) $"SecondKey mismatch for n={n}"
        }

        test "[Perf-Eq] FieldValidatorsHelper.CheckPathDir is slash-invariant and case-insensitive" {
            let r = System.Random(0xC4EC4D1B)
            let segs = [| "common"; "events"; "GFX"; "interface"; "Buildings"; "sub_dir"; "test_01" |]
            let exts = [| ".txt"; ".dds"; ".gui"; ".asset" |]
            let flipCase (s: string) =
                String.init s.Length (fun i ->
                    let c = s.[i]
                    string (if r.Next(2) = 0 then Char.ToUpperInvariant c else Char.ToLowerInvariant c))
            for trial in 1 .. 400 do
                let depth = r.Next(1, 5)
                let dirParts = [| for _ in 1 .. depth -> segs.[r.Next(segs.Length)] |]
                let file = segs.[r.Next(segs.Length)] + exts.[r.Next(exts.Length)]
                let posix = (String.concat "/" dirParts) + "/" + file
                let mixed =
                    let sb = System.Text.StringBuilder()
                    for p in dirParts do
                        sb.Append(flipCase p).Append(if r.Next(2) = 0 then '\\' else '/') |> ignore
                    sb.Append(flipCase file).ToString()
                let optCount = r.Next(0, 3)
                let rulePaths =
                    [| for _ in 1 .. optCount ->
                        let d = r.Next(1, depth + 1)
                        "game/" + String.concat "/" (dirParts |> Array.take d) |]
                let opts : Shared.PathOptions =
                    { paths = rulePaths
                      pathStrict = r.Next(2) = 0
                      pathFile = if r.Next(3) = 0 then Some(flipCase file) else None
                      pathExtension = if r.Next(3) = 0 then Some(flipCase exts.[r.Next(exts.Length)]) else None }
                let a = CSharpHelpers.FieldValidatorsHelper.CheckPathDir(opts, posix)
                let b = CSharpHelpers.FieldValidatorsHelper.CheckPathDir(opts, mixed)
                Expect.equal b a $"trial {trial}: slash/case divergence for posix='{posix}' vs mixed='{mixed}'"
        }

        test "[Perf-Eq] ScriptedVariableResolution.isArithmeticExpr matches exact ordinal prefix semantics" {
            let r = System.Random(0xA4174E01)
            let alpha = "@[\\]abc012 _+-*/$"
            Expect.isFalse (ScriptedVariableResolution.isArithmeticExpr "") "empty"
            Expect.isFalse (ScriptedVariableResolution.isArithmeticExpr "@") "single @"
            Expect.isTrue (ScriptedVariableResolution.isArithmeticExpr "@[1+2]") "standard"
            Expect.isTrue (ScriptedVariableResolution.isArithmeticExpr @"@\[1+2]") "escaped"
            for trial in 1 .. 300 do
                let s = String.init (r.Next(0, 16)) (fun _ -> string alpha.[r.Next(alpha.Length)])
                let expected = s.StartsWith("@[", StringComparison.Ordinal) || s.StartsWith(@"@\[", StringComparison.Ordinal)
                Expect.equal (ScriptedVariableResolution.isArithmeticExpr s) expected $"trial {trial}: mismatch for '{s}'"
        }

        test "[Perf-Eq] ValidationCore.nextInvalidId generates unique non-empty ids under parallel contention" {
            let threads = 8
            let perThread = 2000
            let results = Array.init threads (fun _ -> Array.zeroCreate<Guid> perThread)
            System.Threading.Tasks.Parallel.For(0, threads, fun t ->
                let bucket = results.[t]
                for i = 0 to perThread - 1 do
                    bucket.[i] <- ValidationCore.nextInvalidId ()) |> ignore
            let seen = HashSet<Guid>(threads * perThread)
            for bucket in results do
                for id in bucket do
                    Expect.notEqual id Guid.Empty "id must never be Guid.Empty"
                    Expect.isTrue (seen.Add id) $"duplicate id generated: {id}"
            Expect.equal seen.Count (threads * perThread) "all generated ids must be distinct"
        }

        test "[Perf-Eq] LowerStringSparseTrie membership and span lookup match case-insensitive HashSet oracle" {
            let r = System.Random(0x741E5E70)
            let alpha = "abcXYZ012_-"
            let randKey () = String.init (r.Next(1, 12)) (fun _ -> string alpha.[r.Next(alpha.Length)])
            for trial in 1 .. 60 do
                let trie = LowerStringSparseTrie()
                let oracle = HashSet<string>(StringComparer.OrdinalIgnoreCase)
                let inserted = ResizeArray<string>()
                for _ in 1 .. r.Next(1, 25) do
                    let k = randKey ()
                    trie.AddWithIDs k |> ignore
                    oracle.Add k |> ignore
                    inserted.Add k
                Expect.isFalse (trie.Contains "") "empty string excluded"
                Expect.isFalse (trie.Contains(ReadOnlySpan<char>.Empty)) "empty span excluded"
                for k in inserted do
                    let swapped = String.init k.Length (fun i -> string (if i % 2 = 0 then Char.ToUpperInvariant k.[i] else Char.ToLowerInvariant k.[i]))
                    Expect.isTrue (trie.Contains swapped) $"trial {trial}: string Contains missed '{swapped}'"
                    Expect.isTrue (trie.Contains(swapped.AsSpan())) $"trial {trial}: span Contains missed '{swapped}'"
                    let prefix = swapped.AsSpan(0, max 1 (swapped.Length / 2))
                    Expect.isNotNull (trie.FindFirstByPrefix prefix) $"trial {trial}: lazy trie prefix missed '{prefix.ToString()}'"
                for _ in 1 .. 25 do
                    let probe = randKey ()
                    Expect.equal (trie.Contains probe) (oracle.Contains probe) $"trial {trial}: probe '{probe}' mismatch"
                    Expect.equal (trie.Contains(probe.AsSpan())) (oracle.Contains probe) $"trial {trial}: span probe '{probe}' mismatch"
        }

        test "[INV-18] 128-bit range stays 16 bytes, round-trips 31-bit FileIndex & 21-bit columns, and saturates safely" {
            Expect.equal (System.Runtime.CompilerServices.Unsafe.SizeOf<range>()) 16 "range struct must remain exactly 16 bytes (zero padding growth)"
            let boundaryFidx = [| 0; 1; 32767; 32768; 65535; 65536; 1_000_000; Int32.MaxValue |]
            let boundaryLines = [| 0; 1; 2048; 1_048_576; 2_097_152; maxLine |]
            let boundaryCols = [| 0; 1; 2047; 2048; 4096; 500_000; maxColumn |]
            for fi in boundaryFidx do
                for bl in boundaryLines do
                    for bc in boundaryCols do
                        let el = min maxLine (bl + 17)
                        let ec = boundaryCols.[int ((uint64 bc + uint64 fi) % uint64 boundaryCols.Length)]
                        let rg = range (fi, bl, bc, el, ec)
                        Expect.equal rg.FileIndex fi $"FileIndex round-trip failed for {fi}"
                        Expect.equal rg.StartLine bl $"StartLine round-trip failed for {bl}"
                        Expect.equal rg.StartColumn bc $"StartColumn round-trip failed for {bc}"
                        Expect.equal rg.EndLine el $"EndLine round-trip failed for {el}"
                        Expect.equal rg.EndColumn ec $"EndColumn round-trip failed for {ec}"
                        Expect.isFalse rg.IsSynthetic "default range must not be synthetic"
                        let syn = rg.MakeSynthetic()
                        Expect.isTrue syn.IsSynthetic "MakeSynthetic must set flag"
                        Expect.equal (syn.FileIndex, syn.StartLine, syn.StartColumn, syn.EndLine, syn.EndColumn) (fi, bl, bc, el, ec) "MakeSynthetic must not corrupt any field"
                        Expect.equal rg.Start (pos (bl, bc)) "range.Start must match pos"
                        Expect.equal rg.End (pos (el, ec)) "range.End must match pos"

            // Randomized adversarial / negative / reversed / overflow coordinates: strict saturation, zero cross-field leak
            let r = System.Random(0x00180018)
            let clamp v hi = if v <= 0 then 0 elif v >= hi then hi else v
            let extremeInt () =
                match r.Next(8) with
                | 0 -> Int32.MinValue
                | 1 -> -r.Next(1, 100_000)
                | 2 -> r.Next(0, 5000)
                | 3 -> r.Next(32760, 70000)
                | 4 -> maxColumn + r.Next(1, 100_000)
                | 5 -> maxLine + r.Next(1, 100_000)
                | 6 -> Int32.MaxValue
                | _ -> r.Next(0, Int32.MaxValue)
            for trial in 1 .. 1000 do
                let fi, bl, bc, el, ec = extremeInt (), extremeInt (), extremeInt (), extremeInt (), extremeInt ()
                let rg = range (fi, bl, bc, el, ec)
                let expFi = if fi <= 0 then 0 else fi
                let expBl = clamp bl maxLine
                let expBc = clamp bc maxColumn
                let expEl = if el <= expBl then expBl elif el >= maxLine then maxLine else el
                let expEc = clamp ec maxColumn
                Expect.equal rg.FileIndex expFi $"trial {trial}: FileIndex clamp"
                Expect.equal rg.StartLine expBl $"trial {trial}: StartLine clamp"
                Expect.equal rg.StartColumn expBc $"trial {trial}: StartColumn clamp"
                Expect.equal rg.EndLine expEl $"trial {trial}: EndLine clamp (reversed/overflow)"
                Expect.equal rg.EndColumn expEc $"trial {trial}: EndColumn clamp"
                Expect.isFalse rg.IsSynthetic $"trial {trial}: overflow leaked into IsSynthetic"
                let p = pos (bl, bc)
                Expect.equal (p.Line, p.Column) (expBl, expBc) $"trial {trial}: pos saturation"
                Expect.equal (pos.Decode p.Encoding) p $"trial {trial}: pos Encode/Decode round-trip"
        }

        test "[INV-18b] range.Equals and GetHashCode distinguish FileIndex, coords, and IsSynthetic" {
            let r = System.Random(0x0018B18B)
            // Direct regression witness from Stellaris + Kuat Batch 1 (+43 CW999)
            let w1 = range (1, 1, 0, 9, 1)
            let w2 = range (2, 1, 0, 9, 1)
            let w3 = range (65537, 1, 0, 9, 1)
            Expect.notEqual w1 w2 "identical coords in different files must not be equal"
            Expect.notEqual w1 w3 "FileIndex differing by 65536 must not alias"
            Expect.isFalse (w1.Equals w2) "typed Equals must include FileIndex"
            Expect.isFalse ((w1 :> IEquatable<range>).Equals w2) "IEquatable.Equals must include FileIndex"
            let set = HashSet<range>()
            Expect.isTrue (set.Add w1) "add w1"
            Expect.isTrue (set.Add w2) "add w2"
            Expect.isTrue (set.Add w3) "add w3"
            Expect.isTrue (set.Add (w1.MakeSynthetic())) "synthetic flag must be distinct"
            Expect.equal set.Count 4 "all 4 distinct ranges retained"

            for trial in 1 .. 400 do
                let fi = r.Next(0, 1_000_000)
                let bl = r.Next(0, maxLine - 100)
                let bc = r.Next(0, maxColumn - 10)
                let el = bl + r.Next(0, 100)
                let ec = r.Next(0, maxColumn - 10)
                let baseR = range (fi, bl, bc, el, ec)
                let sameR = range (fi, bl, bc, el, ec)
                Expect.equal baseR sameR $"trial {trial}: reflexive/copy equality"
                Expect.equal (baseR.GetHashCode()) (sameR.GetHashCode()) $"trial {trial}: hash consistency"
                let mutants =
                    [ range (fi + 1, bl, bc, el, ec)
                      range (fi, bl + 1, bc, max (bl + 1) el, ec)
                      range (fi, bl, bc + 1, el, ec)
                      range (fi, bl, bc, el + 1, ec)
                      range (fi, bl, bc, el, ec + 1)
                      baseR.MakeSynthetic() ]
                for m in mutants do
                    Expect.isFalse (baseR.Equals m) $"trial {trial}: mutant must differ"
                    Expect.isFalse (m.Equals baseR) $"trial {trial}: symmetry"
        }

        test "[INV-30] source-less zero ranges never belong to file index zero" {
            fileIndexOfFile "events/ensure-file-zero.txt" |> ignore
            let zeroFile = fileOfFileIndex 0
            let files = Set.ofList [ zeroFile ]
            let atZeroFile = mkRange zeroFile (mkPos 1 0) (mkPos 1 1)
            let definitionAt sourceRange =
                { TypeDefInfo.id = "definition"
                  validate = true
                  range = sourceRange
                  explicitLocalisation = []
                  subtypes = [] }

            Expect.isFalse
                (TypeDefinitionSource.isInFiles id files (definitionAt range.Zero))
                "The source-less sentinel must not claim the real file assigned FileIndex 0"
            Expect.isTrue
                (TypeDefinitionSource.isInFiles id files (definitionAt atZeroFile))
                "A real source range in that file must still be indexed"
            Expect.isFalse
                (TypeDefinitionSource.isInFiles id files (definitionAt (mkRange "events/other.txt" (mkPos 1 0) (mkPos 1 1))))
                "Other real files remain excluded"
        }

        test "[INV-18/CWB-v3] Serializer v3 envelope round-trips 128-bit range & StringResourceManager and rejects legacy caches" {
            let fiTable = FileIndexTable()
            let idx0 = fiTable.FileToIndex("events/a.txt")
            let idx1 = fiTable.FileToIndex("events/b.txt")
            Expect.equal (idx0, idx1) (0, 1) "FileIndexTable assigns sequential indices"

            let sm = StringResourceManager()
            let tokA = sm.InternIdentifierToken("alpha_key")
            let tokB = sm.InternIdentifierToken("Mixed_Case_Value")
            let bigRange = range (100_000, 3_000_000, 50_000, 3_000_123, 1_500_000)
            let synRange = bigRange.MakeSynthetic()
            let rootNode = Node("root", bigRange)
            rootNode.AllArray <- [| LeafC(Leaf("child", Value.String tokB, synRange, Operator.Equals)) |]
            let entity : Entity =
                { filepath = "events/a.txt"
                  logicalpath = "events/a.txt"
                  entity = rootNode
                  rawEntity = rootNode
                  validate = true
                  entityType = EntityType.Events
                  overwrite = Overwrite.No }
            let data : CachedResourceData =
                { resources = []
                  files = [ ("events/a.txt", "root = { child = Mixed_Case_Value }") ]
                  fileIndexTable = fiTable
                  stringResourceManager = sm }
            let bytes = CWTools.Serializer.serializeCachedResourceData data
            // Verify 8-byte "CWB\0" + uint32 LE version 3 header
            Expect.equal bytes.[0..3] [| 0x43uy; 0x57uy; 0x42uy; 0x00uy |] "CWB magic header"
            Expect.equal bytes.[4..7] [| byte CWTools.Serializer.currentCacheFormatVersion; 0uy; 0uy; 0uy |] "CWB v3 LE version"
            let restored = CWTools.Serializer.deserializeCachedResourceData "memory.cwb" bytes
            Expect.equal restored.files data.files "files round-trip"
            Expect.equal (restored.fileIndexTable.IndexToFile 1) "events/b.txt" "FileIndexTable round-trip"
            Expect.equal (restored.stringResourceManager.GetStringForID tokA.normal) "alpha_key" "StringResourceManager chunk rebuild"
            // .NET 10 AlternateLookup<ReadOnlySpan<char>> requires StringComparer.Ordinal preserved by pickler
            let spanTok = restored.stringResourceManager.InternIdentifierSpan("alpha_key".AsSpan())
            Expect.equal spanTok tokA "InternIdentifierSpan must reuse interned token after deserialization"
            let freshTok = restored.stringResourceManager.InternIdentifierSpan("post_cwb_v3_token".AsSpan())
            Expect.equal (restored.stringResourceManager.GetStringForID freshTok.normal) "post_cwb_v3_token" "post-deserialization span intern"

            // Also round-trip a full 128-bit range & Entity directly through binarySerializer
            let pickledEntity = CWTools.Serializer.binarySerializer.Pickle entity
            let unpickledEntity = CWTools.Serializer.binarySerializer.UnPickle<Entity> pickledEntity
            Expect.equal unpickledEntity.entity.Position bigRange "128-bit high-fidx/high-col range exact round-trip"
            Expect.equal unpickledEntity.entity.Leaves.[0].Position synRange "synthetic 128-bit range exact round-trip"

            // Legacy untagged FsPickler payload (v1/v2), truncated data, wrong version, and wrong magic must fail cleanly
            let legacyRaw = CWTools.Serializer.binarySerializer.Pickle data
            Expect.throwsT<System.IO.InvalidDataException> (fun () -> CWTools.Serializer.deserializeCachedResourceData "legacy.cwb" legacyRaw |> ignore) "legacy raw payload rejected"
            Expect.throwsT<System.IO.InvalidDataException> (fun () -> CWTools.Serializer.deserializeCachedResourceData "short.cwb" [| 0x43uy; 0x57uy |] |> ignore) "truncated header rejected"
            let wrongVer = Array.copy bytes
            wrongVer.[4] <- 2uy
            Expect.throwsT<System.IO.InvalidDataException> (fun () -> CWTools.Serializer.deserializeCachedResourceData "v2.cwb" wrongVer |> ignore) "v2 version rejected"
            wrongVer.[4] <- 99uy
            Expect.throwsT<System.IO.InvalidDataException> (fun () -> CWTools.Serializer.deserializeCachedResourceData "v99.cwb" wrongVer |> ignore) "future version rejected"
            let wrongMagic = Array.copy bytes
            wrongMagic.[2] <- 0x56uy // "CWV\0" fed to .cwb reader
            Expect.throwsT<System.IO.InvalidDataException> (fun () -> CWTools.Serializer.deserializeCachedResourceData "cwv_as_cwb.cwb" wrongMagic |> ignore) "CWV magic rejected by .cwb reader"
        }

        test "[CACHE-ATOMIC] cache writes replace the whole destination and leave no temporary residue" {
            let directory =
                System.IO.Path.Combine(
                    System.IO.Path.GetTempPath(),
                    "cwtools-cache-atomic-" + Guid.NewGuid().ToString("N")
                )
            System.IO.Directory.CreateDirectory directory |> ignore
            try
                let target = System.IO.Path.Combine(directory, "stl.cwb")
                System.IO.File.WriteAllBytes(target, [| 0x41uy |])
                CWTools.CompressionOptions.writeAllBytesAtomically target [| 0x42uy; 0x43uy |]
                Expect.equal
                    (System.IO.File.ReadAllBytes target)
                    [| 0x42uy; 0x43uy |]
                    "atomic write must publish the complete replacement"
                Expect.equal
                    (System.IO.Directory.GetFiles(directory, "*.tmp").Length)
                    0
                    "atomic write must not leave temporary files behind"
            finally
                for file in System.IO.Directory.GetFiles directory do
                    System.IO.File.Delete file
                System.IO.Directory.Delete directory
        }

        test "[INV-32] indexed parameter leaf lookup equals the full depth-first search" {
            let r, randStr = makeRng 0x32

            let parse text =
                match CKParser.parseString text "index.txt" with
                | Success(statements, _, _) -> STLProcess.simpleProcess.ProcessNode () "root" (mkZeroFile "index.txt") statements
                | Failure(message, _, _) -> failtest message

            let rec randomBlock depth =
                [ for _ = 0 to r.Next(1, 5) do
                      let key = if r.Next 4 = 0 then "PARAMETERS" else randStr lowerAlpha 1 4 |> sprintf "k%s"
                      let separator = if r.Next 3 = 0 then " " else "\n"
                      if depth > 0 && r.Next 2 = 0 then $"{key} = {{{separator}{randomBlock (depth - 1)}{separator}}}"
                      else $"{key} = v{r.Next 9}" ]
                |> String.concat (if r.Next 3 = 0 then " " else "\n")

            // Reference: search every node, its own leaves before its children.
            let rec search path (pos: pos) (node: Node) =
                match node.Leaves |> Array.tryFind (fun leaf -> rangeContainsPos leaf.Position pos) with
                | Some leaf -> Some(List.rev (node :: path), leaf)
                | None -> node.Nodes |> Array.tryPick (search (node :: path) pos)

            let rec hasParameters (node: Node) =
                node.Nodes |> Array.exists (fun n -> n.Key.Equals("parameters", StringComparison.OrdinalIgnoreCase) || hasParameters n)

            let same left right =
                match left, right with
                | None, None -> true
                | Some(leftPath: Node list, leftLeaf: Leaf), Some(rightPath: Node list, rightLeaf: Leaf) ->
                    obj.ReferenceEquals(leftLeaf, rightLeaf)
                    && leftPath.Length = rightPath.Length
                    && List.forall2 (fun (l: Node) (r: Node) -> obj.ReferenceEquals(l, r)) leftPath rightPath
                | _ -> false

            let mutable hits = 0

            for _ = 1 to 150 do
                let root = parse (randomBlock 3)

                // Inlined scripts bring children whose lines have nothing to do with the parent.
                if root.Nodes.Length > 0 && r.Next 2 = 0 then
                    let host = root.Nodes.[r.Next root.Nodes.Length]
                    let inlined = parse (String.replicate (r.Next 12) "\n" + randomBlock 2)
                    host.AllArray <- Array.append host.AllArray inlined.AllArray

                let index = ParameterLeafIndex.For root

                for line = 0 to 24 do
                    for column in [ 0; 3; 9; 20 ] do
                        let pos = mkPos line column
                        let expected = if hasParameters root then search [] pos root else None
                        if expected.IsSome then hits <- hits + 1
                        Expect.isTrue (same (index.TryFind pos) expected) $"line={line} column={column}"

            Expect.isGreaterThan hits 500 "the generated files must exercise real lookups"
        }

        test "[INV-31] scripted-effect reachability equals the de-duplicated enumeration of every call path" {
            let r, _ = makeRng 0x31

            // Reference: walk every path, skipping only nodes already on the current path.
            let enumeratePaths maxDepth (callees: int list array) root =
                let rec walk depth visited node =
                    if depth > maxDepth || Set.contains node visited then []
                    else node :: (callees.[node] |> List.collect (walk (depth + 1) (Set.add node visited)))
                walk 0 Set.empty root |> List.distinct

            for _ = 1 to 400 do
                let count = r.Next(1, 8)
                let maxDepth = r.Next(0, 6)
                let callees =
                    Array.init count (fun _ -> List.init (r.Next(0, 4)) (fun _ -> r.Next count))

                let actual =
                    ScriptedEffectExpansion.collectReachable maxDepth string (fun node -> callees.[node]) 0
                    |> List.ofArray

                Expect.equal actual (enumeratePaths maxDepth callees 0) $"maxDepth={maxDepth} callees=%A{callees}"

            // 40 mutually recursive nodes have more than 10^18 paths of length 12.
            let mutable visits = 0
            let all = [ 0..39 ]
            let reached =
                ScriptedEffectExpansion.collectReachable ScriptedEffectExpansion.MaxDepth string (fun _ -> visits <- visits + 1; all) 0
            Expect.equal reached.Length 40 "every node is reached once"
            Expect.isLessThanOrEqual visits (40 * (ScriptedEffectExpansion.MaxDepth + 1)) "work is bounded by nodes times depth"
        }
    ]
