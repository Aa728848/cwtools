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
    ]
