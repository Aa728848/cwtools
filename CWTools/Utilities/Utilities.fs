namespace CWTools.Utilities

open System
open System.Buffers
open System.Collections.Concurrent
open System.Collections.Frozen
open System.Collections.Generic
open System.Linq
open System.Runtime.CompilerServices
open System.Runtime.Serialization
open System.Threading
open CWTools.Utilities.Position
open System.Globalization
open System.IO
open KTrie

module Utils =


    let inline (==) (x: string) (y: string) =
        x.Equals(y, StringComparison.OrdinalIgnoreCase)

    let isWindows = OperatingSystem.IsWindows()

    /// Normalises file path: converts separators to '/', resolves relative paths safely,
    /// and case-folds to lowercase on Windows.
    let normaliseFilePath (path: string) =
        let p =
            if Path.IsPathRooted(path) then
                path.Replace('\\', '/')
            else
                try
                    FileInfo(path).FullName.Replace('\\', '/')
                with _ ->
                    path.Replace('\\', '/')
        if isWindows then p.ToLowerInvariant() else p

    let parameterName (text: string) =
        let pipeIndex = text.IndexOf('|')
        if pipeIndex >= 0 then text.Substring(0, pipeIndex) else text

    let normalizeParameterKey (key: string) =
        key.Trim().Trim('$') |> parameterName

    let private bracketEndChars = [| ']'; ' '; '\t'; '\r'; '\n' |]

    let bracketParameterName (text: string) =
        let text = text.TrimStart()
        if text.StartsWith("[[", StringComparison.Ordinal) then
            let inner = text.Substring(2).TrimStart()
            let negated = inner.Length > 0 && inner.[0] = '!'
            let inner = if negated then inner.Substring(1).TrimStart() else inner
            let endIndex = inner.IndexOfAny(bracketEndChars)
            let paramName =
                if endIndex >= 0 then inner.Substring(0, endIndex).Trim()
                else inner.Trim()

            if paramName.Length > 0 && (System.Char.IsLetterOrDigit(paramName.[0]) || paramName.[0] = '_') then
                Some(paramName, negated)
            else
                None
        else
            None

    let bracketParameterNameOnly (text: string) =
        bracketParameterName text |> Option.map fst

    type LocKeySet = HashSet<string>

    type LogLevel =
        | Silent
        | Normal
        | Verbose


    /// For the default logger only
    let mutable loglevel = Silent

    let logInner level message =
        match loglevel, level with
        | Silent, _ -> ()
        | Normal, Normal -> Printf.eprintfn "%s: %s" (System.DateTime.Now.ToString("HH:mm:ss")) message
        | Verbose, _ -> Printf.eprintfn "%s: %s" (System.DateTime.Now.ToString("HH:mm:ss")) message
        | _, _ -> ()
    // |Verbose -> logWith logger format

    let private defaultLogVerbose message = logInner Verbose message
    let private defaultLogNormal message = logInner Normal message

    let private defaultLogAll message =
        Printf.eprintfn "%s: %s" (System.DateTime.Now.ToString("HH:mm:ss")) message

    let mutable logDiag = defaultLogVerbose
    let mutable logInfo = defaultLogNormal
    let mutable logWarning = defaultLogNormal
    let mutable logError = defaultLogAll

    let log m = logInfo m

    let duration f s =
        // let timer = new System.Diagnostics.Stopwatch()
        // timer.Start()
        let returnValue = f ()
        //log (sprintf "Elapsed Time: %i %s" timer.ElapsedMilliseconds s)
        returnValue

    let mkZeroFile file =
        mkRange file (mkPos 0 0) (mkPos 10000 0)



    let repeatN f n x =
        let mutable x = x

        for i = 1 to n do
            x <- f x

        x

    let structSnd struct (_, x) = x
    let structFst struct (x, _) = x

    [<Literal>]
    let magicChar = '\u1E00'

    [<Literal>]
    let magicCharString = "\u1E00"

    let quoteChar = '"'

module TryParser =
    // convenient, functional TryParse wrappers returning option<'a>
    let tryParseWith tryParseFunc =
        tryParseFunc
        >> function
            | true, v -> ValueSome v
            | false, _ -> ValueNone

    let parseDate: string -> _ = tryParseWith DateTime.TryParse
    let parseInt: string -> _ = tryParseWith Int32.TryParse
    let parseIntSpan (s: ReadOnlySpan<char>)  =
        match Int32.TryParse(s) with
        | true, v -> ValueSome v
        | false, _ -> ValueNone

    let parseIntWithDecimal: string -> _ =
        tryParseWith (fun s ->
            System.Int32.TryParse(
                s,
                Globalization.NumberStyles.AllowDecimalPoint
                ||| Globalization.NumberStyles.Integer,
                CultureInfo.InvariantCulture
            ))

    let parseInt64: string -> _ =
        tryParseWith (fun s -> Int64.TryParse(s, NumberStyles.Integer, CultureInfo.InvariantCulture))

    let parseInt64Span (s: ReadOnlySpan<char>) =
        match Int64.TryParse(s, NumberStyles.Integer, CultureInfo.InvariantCulture) with
        | true, v -> ValueSome v
        | false, _ -> ValueNone

    let parseInt64WithDecimal: string -> _ =
        tryParseWith (fun s ->
            Int64.TryParse(
                s,
                Globalization.NumberStyles.AllowDecimalPoint ||| Globalization.NumberStyles.Integer,
                CultureInfo.InvariantCulture
            ))

    let parseSingle: string -> _ = tryParseWith System.Single.TryParse

    let parseDouble: string -> _ =
        tryParseWith (fun s ->
            System.Double.TryParse(
                s,
                (Globalization.NumberStyles.Float ||| Globalization.NumberStyles.AllowThousands),
                CultureInfo.InvariantCulture
            ))

    let parseDecimal: string -> _ =
        tryParseWith (fun s ->
            Decimal.TryParse(s, (NumberStyles.Float ||| NumberStyles.AllowThousands), CultureInfo.InvariantCulture))

    let parseDecimalSpan (s: ReadOnlySpan<char>) =
        match
            Decimal.TryParse(s, (NumberStyles.Float ||| NumberStyles.AllowThousands), CultureInfo.InvariantCulture)
        with
        | true, v -> ValueSome v
        | false, _ -> ValueNone


    // etc.

    // active patterns for try-parsing strings
    let (|Date|_|) = parseDate
    let (|Int|_|) = parseInt
    let (|Single|_|) = parseSingle
    let (|Double|_|) = parseDouble


type StringToken = int
type StringLowerToken = int

[<Struct; IsReadOnly>]
type StringTokens =
    val lower: StringLowerToken
    val normal: StringToken
    /// We throw away the quotes when we intern, but we do need to keep that info, but don't want to have multiple tokens with/without quotes
    val quoted: bool

    new(lower, normal, quoted) =
        { lower = lower
          normal = normal
          quoted = quoted }

[<Struct; IsReadOnly>]
type StringMetadata =
    val startsWithAmp: bool
    val containsDoubleDollar: bool
    val containsQuestionMark: bool
    val containsHat: bool
    val startsWithSquareBracket: bool
    val containsPipe: bool

    new(startsWithAmp, containsDoubleDollar, containsQuestionMark, containsHat, startsWithSquareBracket, containsPipe) =
        { startsWithAmp = startsWithAmp
          containsDoubleDollar = containsDoubleDollar
          containsQuestionMark = containsQuestionMark
          containsHat = containsHat
          startsWithSquareBracket = startsWithSquareBracket
          containsPipe = containsPipe }

[<Sealed>]
type StringResourceManager() =
    static let chunkSize = 4096
    static let chunkShift = 12
    static let chunkMask = 4095
    static let maxChunks = 1024

    static let isAlreadyLowerUnquoted (s: string) =
        let mutable ok = true
        let mutable k = 0
        while ok && k < s.Length do
            let c = s.[k]
            if c = '"' || (c >= 'A' && c <= 'Z') || c >= '\u0080' then
                ok <- false
            k <- k + 1
        ok

    let initConcurrency = max 256 (Environment.ProcessorCount * 16)
    let strings = new ConcurrentDictionary<string, StringTokens>(initConcurrency, 131072, StringComparer.Ordinal)
    let ints = new ConcurrentDictionary<StringToken, string>(initConcurrency, 131072)
    let metadata = new ConcurrentDictionary<StringToken, StringMetadata>(initConcurrency, 131072)
    [<NonSerialized>]
    let mutable internLocks = Array.init 1024 (fun _ -> obj ())
    [<NonSerialized>]
    let mutable chunkAllocLock = obj ()
    [<NonSerialized>]
    let mutable intChunks = Array.zeroCreate<string array> maxChunks
    [<NonSerialized>]
    let mutable metaChunks = Array.zeroCreate<StringMetadata array> maxChunks
    [<NonSerialized>]
    let mutable hasYesToken = false
    [<NonSerialized>]
    let mutable yesToken = Unchecked.defaultof<StringTokens>
    [<NonSerialized>]
    let mutable hasNoToken = false
    [<NonSerialized>]
    let mutable noToken = Unchecked.defaultof<StringTokens>

    let mutable i = 0

    let setSlot (id: int) (str: string) (meta: StringMetadata) =
        let ci = id >>> chunkShift
        if uint32 ci < uint32 maxChunks then
            let mutable sc = Volatile.Read(&intChunks.[ci])
            if isNull sc then
                lock chunkAllocLock (fun () ->
                    sc <- intChunks.[ci]
                    if isNull sc then
                        let newSc = Array.zeroCreate<string> chunkSize
                        let newMc = Array.zeroCreate<StringMetadata> chunkSize
                        Volatile.Write(&metaChunks.[ci], newMc)
                        Volatile.Write(&intChunks.[ci], newSc)
                        sc <- newSc)
            let mc = Volatile.Read(&metaChunks.[ci])
            mc.[id &&& chunkMask] <- meta
            Volatile.Write(&sc.[id &&& chunkMask], str)

    let computeMetadata (ls: string) =
        if ls.Length > 0 then
            let startsWithAmp = ls[0] = '@'
            let startsWithSquareBracket = ls[0] = '[' || ls[0] = ']'
            let mutable containsQuestionMark = false
            let mutable containsHat = false
            let mutable containsPipe = false
            let mutable dollarCount = 0
            for k = 0 to ls.Length - 1 do
                match ls.[k] with
                | '?' -> containsQuestionMark <- true
                | '^' -> containsHat <- true
                | '|' -> containsPipe <- true
                | '$' -> dollarCount <- dollarCount + 1
                | _ -> ()

            StringMetadata(
                startsWithAmp,
                dollarCount >= 2,
                containsQuestionMark,
                containsHat,
                startsWithSquareBracket,
                containsPipe
            )
        else
            StringMetadata(false, false, false, false, false, false)

    let addData (key: string) (ls: string) =
        let quoted = key.Length >= 1 && key.[0] = '"' && key.[key.Length - 1] = '"'

        match strings.TryGetValue(ls) with
        | true, existingLower ->
            let stringID = Interlocked.Increment(&i) - 1
            let newToken = StringTokens(existingLower.lower, stringID, quoted)
            let meta =
                let ci = existingLower.lower >>> chunkShift
                if uint32 ci < uint32 maxChunks then
                    let sc = Volatile.Read(&intChunks.[ci])
                    if not (isNull sc) && not (isNull (Volatile.Read(&sc.[existingLower.lower &&& chunkMask]))) then
                        Volatile.Read(&metaChunks.[ci]).[existingLower.lower &&& chunkMask]
                    else
                        metadata[existingLower.lower]
                else
                    metadata[existingLower.lower]
            ints[stringID] <- key
            metadata[stringID] <- meta
            setSlot stringID key meta
            newToken
        | false, _ ->
            let tokenMetadata = computeMetadata ls

            if obj.ReferenceEquals(key, ls) then
                let id = Interlocked.Increment(&i) - 1
                let lowerToken = StringTokens(id, id, false)
                ints[id] <- ls
                metadata[id] <- tokenMetadata
                setSlot id ls tokenMetadata
                lowerToken
            else
                let stringID = Interlocked.Add(&i, 2) - 2
                let lowID = stringID + 1
                let normalToken = StringTokens(lowID, stringID, quoted)
                let lowerToken = StringTokens(lowID, lowID, false)

                ints[lowID] <- ls
                ints[stringID] <- key
                metadata[lowID] <- tokenMetadata
                metadata[stringID] <- tokenMetadata
                setSlot lowID ls tokenMetadata
                setSlot stringID key tokenMetadata

                strings.TryAdd(ls, lowerToken) |> ignore

                normalToken

    [<OnDeserialized>]
    member _.OnDeserialized(_context: StreamingContext) =
        internLocks <- Array.init 1024 (fun _ -> obj ())
        chunkAllocLock <- obj ()
        intChunks <- Array.zeroCreate<string array> maxChunks
        metaChunks <- Array.zeroCreate<StringMetadata array> maxChunks
        hasYesToken <- false
        hasNoToken <- false
        for kv in ints do
            match metadata.TryGetValue(kv.Key) with
            | true, meta -> setSlot kv.Key kv.Value meta
            | false, _ -> ()

    member this.GetBoolToken(value: bool) : StringTokens =
        if value then
            if Volatile.Read(&hasYesToken) then
                yesToken
            else
                let t = this.InternIdentifierToken("yes")
                yesToken <- t
                Volatile.Write(&hasYesToken, true)
                t
        else if Volatile.Read(&hasNoToken) then
            noToken
        else
            let t = this.InternIdentifierToken("no")
            noToken <- t
            Volatile.Write(&hasNoToken, true)
            t

    member _.InternIdentifierToken(s: string) : StringTokens =
        match strings.TryGetValue(s) with
        | true, token -> token
        | false, _ ->
            let lower = if isAlreadyLowerUnquoted s then s else s.ToLower().Trim('"')
            let hash = StringComparer.Ordinal.GetHashCode(lower) &&& Int32.MaxValue

            lock internLocks[hash &&& 1023] (fun () ->
                match strings.TryGetValue(s) with
                | true, token -> token
                | false, _ ->
                    let candidate = addData s lower

                    if strings.TryAdd(s, candidate) then
                        candidate
                    else
                        strings[s])

    member this.InternIdentifierSpan(span: ReadOnlySpan<char>) : StringTokens =
        let lookup = strings.GetAlternateLookup<ReadOnlySpan<char>>()
        let mutable token = Unchecked.defaultof<StringTokens>
        if lookup.TryGetValue(span, &token) then
            token
        else
            this.InternIdentifierToken(span.ToString())

    member this.InternAndGetString(span: ReadOnlySpan<char>) : string =
        let lookup = strings.GetAlternateLookup<ReadOnlySpan<char>>()
        let mutable token = Unchecked.defaultof<StringTokens>
        if lookup.TryGetValue(span, &token) then
            this.ReadString(token.normal)
        else
            let s = span.ToString()
            let t = this.InternIdentifierToken(s)
            this.ReadString(t.normal)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member private _.ReadString(id: int) =
        let ci = id >>> chunkShift
        if uint32 ci < uint32 maxChunks then
            let sc = intChunks.[ci]
            if not (isNull sc) then
                let s = sc.[id &&& chunkMask]
                if not (isNull s) then s else ints[id]
            else
                ints[id]
        else
            ints[id]

    member x.GetStringForIDs(id: StringTokens) = x.ReadString(id.normal)
    member x.GetLowerStringForIDs(id: StringTokens) = x.ReadString(id.lower)
    member x.GetStringForID(id: StringToken) = x.ReadString(id)

    member _.GetMetadataForID(id: StringToken) =
        let ci = id >>> chunkShift
        if uint32 ci < uint32 maxChunks then
            let sc = intChunks.[ci]
            if not (isNull sc) && not (isNull sc.[id &&& chunkMask]) then
                metaChunks.[ci].[id &&& chunkMask]
            else
                metadata[id]
        else
            metadata[id]

    /// Diagnostic: number of unique interned string forms (case-sensitive keys in `strings` dict)
    member _.StringCount = strings.Count
    /// Diagnostic: total int→string mappings (normal + lower IDs)
    member _.IntCount = ints.Count
    /// Diagnostic: current monotonic token ID counter
    member _.TokenIdCounter = i

module StringResource =
    let mutable stringManager = StringResourceManager()

type StringTokens with

    member this.GetString() =
        StringResource.stringManager.GetStringForIDs this

    member this.GetMetadata() =
        StringResource.stringManager.GetMetadataForID this.normal

module Utils2 =

    [<Sealed>]
    type private CharacterComparer() =
        static member Default = CharacterComparer()

        interface IEqualityComparer<char> with
            member _.Equals(x, y) =
                Char.ToLowerInvariant x = Char.ToLowerInvariant y

            member _.GetHashCode(c) =
                (Char.ToLowerInvariant c).GetHashCode()

    [<Sealed>]
    type private InvariantLowerStringComparer() =
        static let toLowerChar (c: char) =
            if c >= 'A' && c <= 'Z' then char (int c + 32)
            elif c < '\u0080' then c
            else Char.ToLowerInvariant c

        static let equalsSpan (x: ReadOnlySpan<char>) (y: ReadOnlySpan<char>) =
            if x.Length <> y.Length then
                false
            else
                let mutable eq = true
                let mutable k = 0
                while eq && k < x.Length do
                    let cx = x.[k]
                    let cy = y.[k]
                    if cx <> cy && toLowerChar cx <> toLowerChar cy then
                        eq <- false
                    k <- k + 1
                eq

        static let hashSpan (s: ReadOnlySpan<char>) =
            let mutable h = 2166136261u
            for k = 0 to s.Length - 1 do
                h <- (h ^^^ uint32 (toLowerChar s.[k])) * 16777619u
            int h

        static member Default = InvariantLowerStringComparer()

        interface IEqualityComparer<string> with
            member _.Equals(x, y) =
                if obj.ReferenceEquals(x, y) then true
                elif isNull x || isNull y then false
                else equalsSpan (x.AsSpan()) (y.AsSpan())

            member _.GetHashCode(s) =
                if isNull s then 0 else hashSpan (s.AsSpan())

        interface IAlternateEqualityComparer<ReadOnlySpan<char>, string> with
            member _.Equals(alternate, other) =
                if isNull other then false else equalsSpan alternate (other.AsSpan())

            member _.GetHashCode(alternate) = hashSpan alternate
            member _.Create(alternate) = alternate.ToString()

    [<Sealed>]
    type LowerStringSparseTrie() =
        let set = HashSet<string>(InvariantLowerStringComparer.Default)
        let mutable trie: Trie | null = null
        let trieGate = obj ()

        let idValueList = ResizeArray<StringTokens>()
        let macroTemplates = ResizeArray<string>()
        let mutable macroTemplateSet: HashSet<string> | null = null

        let ensureTrie () =
            let existing = Volatile.Read(&trie)
            if not (isNull existing) then
                existing
            else
                lock trieGate (fun () ->
                    if not (isNull trie) then
                        trie
                    else
                        let built = Trie(CharacterComparer.Default)
                        for item in set do
                            built.Add(item) |> ignore
                        Volatile.Write(&trie, built)
                        built)

        member this.Contains(key: string) =
            if key <> "" then set.Contains key else false

        member this.Contains(key: ReadOnlySpan<char>) =
            if not key.IsEmpty then
                let lookup = set.GetAlternateLookup<ReadOnlySpan<char>>()
                lookup.Contains key
            else
                false

        member this.LongestPrefixMatch(input: ReadOnlySpan<char>) : string | null =
            if not input.IsEmpty then
                (ensureTrie ()).LongestPrefixMatch input
            else
                null

        member this.FindFirstByPrefix(input: ReadOnlySpan<char>) : string | null =
            if not input.IsEmpty then
                ((ensureTrie ()).EnumerateByPrefix input).FirstOrDefault()
            else
                null

        member this.AddWithIDs(value: string) =
            if value <> "" then
                if set.Add(value) && not (isNull (Volatile.Read(&trie))) then
                    Volatile.Write(&trie, null)
                idValueList.Add(StringResource.stringManager.InternIdentifierToken value)

                if value.IndexOf('$') >= 0 then
                    if isNull macroTemplateSet then
                        macroTemplateSet <- HashSet<string>(StringComparer.OrdinalIgnoreCase)

                    if macroTemplateSet.Add(value) then
                        macroTemplates.Add(value)

        member this.Add(value: string) =
            if value <> "" then
                if set.Add(value) && not (isNull (Volatile.Read(&trie))) then
                    Volatile.Write(&trie, null)

        member this.Count = set.Count
        member _.IdValues = idValueList

        member _.StringValues =
            idValueList |> Seq.map (fun i -> StringResource.stringManager.GetStringForIDs i)

        member _.IdCount = idValueList.Count
        member _.MacroTemplates = macroTemplates

    type PrefixOptimisedStringSet = LowerStringSparseTrie

    [<Sealed>]
    type IgnoreCaseStringSet(strings: string seq) =
        let mutable set = null

        do set <- strings.ToFrozenSet(StringComparer.OrdinalIgnoreCase)

        new() = IgnoreCaseStringSet(Seq.empty)

        member this.Contains(x: string) = set.Contains(x)

    let createStringSet (items: string seq) =
        let newSet = PrefixOptimisedStringSet()

        match items with
        | :? (string array) as array -> array |> Array.iter newSet.AddWithIDs
        | _ -> items |> Seq.iter newSet.AddWithIDs

        newSet

/// Zero-regex linear scanner equivalent to:
/// - allowDefault = true : \$([^$|]+)(?:\|([^$]*))?\$
/// - allowDefault = false: \$([^$|]+)\$
module internal ParameterSubstitution =
    let replace (values: Dictionary<string, string>) (allowDefault: bool) (text: string) : string =
        if String.IsNullOrEmpty text then
            text
        else
            let firstDollar = text.IndexOf('$')
            if firstDollar < 0 then
                text
            else
                let len = text.Length
                let mutable sb: System.Text.StringBuilder | null = null
                let mutable copiedUntil = 0
                let mutable i = firstDollar
                let lookup = values.GetAlternateLookup<ReadOnlySpan<char>>()

                while i < len do
                    if text.[i] = '$' then
                        let nameStart = i + 1
                        let mutable j = nameStart
                        while j < len && text.[j] <> '$' && text.[j] <> '|' do
                            j <- j + 1

                        if j > nameStart && j < len then
                            if text.[j] = '$' then
                                let nameSpan = text.AsSpan(nameStart, j - nameStart)
                                let mutable replacement = Unchecked.defaultof<string>
                                if lookup.TryGetValue(nameSpan, &replacement) then
                                    if isNull sb then
                                        sb <- System.Text.StringBuilder(len)
                                    if i > copiedUntil then
                                        sb.Append(text, copiedUntil, i - copiedUntil) |> ignore
                                    sb.Append(replacement) |> ignore
                                    copiedUntil <- j + 1
                                i <- j + 1
                            elif allowDefault then
                                // text.[j] = '|'
                                let defStart = j + 1
                                let mutable k = defStart
                                while k < len && text.[k] <> '$' do
                                    k <- k + 1
                                if k < len then
                                    let nameSpan = text.AsSpan(nameStart, j - nameStart)
                                    let mutable replacement = Unchecked.defaultof<string>
                                    let found = lookup.TryGetValue(nameSpan, &replacement)
                                    if isNull sb then
                                        sb <- System.Text.StringBuilder(len)
                                    if i > copiedUntil then
                                        sb.Append(text, copiedUntil, i - copiedUntil) |> ignore
                                    if found then
                                        sb.Append(replacement) |> ignore
                                    else
                                        sb.Append(text, defStart, k - defStart) |> ignore
                                    copiedUntil <- k + 1
                                    i <- k + 1
                                else
                                    i <- len
                            else
                                // allowDefault = false and hit '|': advance past '|' to next '$'
                                let nextDollar = text.IndexOf('$', j + 1)
                                i <- if nextDollar < 0 then len else nextDollar
                        elif j = nameStart && j < len && text.[j] = '$' then
                            // "$$..." -> keep first '$', retry starting at second '$'
                            i <- j
                        elif j < len then
                            // "$|..." -> advance to next '$'
                            let nextDollar = text.IndexOf('$', j + 1)
                            i <- if nextDollar < 0 then len else nextDollar
                        else
                            i <- len
                    else
                        let nextDollar = text.IndexOf('$', i)
                        i <- if nextDollar < 0 then len else nextDollar

                if isNull sb then
                    text
                else
                    if copiedUntil < len then
                        sb.Append(text, copiedUntil, len - copiedUntil) |> ignore
                    sb.ToString()

/// Bounded nearest-name lookup used to append "did you mean X?" suggestions to
/// validation error messages. Kept deliberately cheap: it only runs on error
/// paths, scans a capped number of candidates, and abandons distance
/// computations as soon as they exceed the current best.
module NameSuggestion =

    /// Upper bound on candidates scanned per suggestion, so huge sets
    /// (e.g. all localisation keys) cannot make error reporting slow.
    [<Literal>]
    let private MaxCandidates = 20000

    let private maxDistanceFor (length: int) =
        if length <= 6 then 1
        elif length <= 12 then 2
        else 3

    let inline private fastLower (c: char) =
        if c >= 'A' && c <= 'Z' then char (int c + 32)
        elif c < '\u0080' then c
        else Char.ToLowerInvariant c

    let private levenshteinWithinBuffers
        (maxDist: int)
        (a: string)
        (b: string)
        (prev: int array)
        (curr: int array)
        =
        if maxDist < 0 || abs (a.Length - b.Length) > maxDist then
            ValueNone
        else
            let la, lb = a.Length, b.Length
            let inf = maxDist + 1
            let initEnd = min lb maxDist
            for j in 0..initEnd do
                prev.[j] <- j
            if initEnd < lb then
                prev.[initEnd + 1] <- inf

            let mutable prev = prev
            let mutable curr = curr
            let mutable exceeded = false
            let mutable i = 1

            while not exceeded && i <= la do
                let jStart = max 1 (i - maxDist)
                let jEnd = min lb (i + maxDist)
                let mutable rowMin = inf
                if jStart = 1 then
                    curr.[0] <- i
                    rowMin <- i
                else
                    curr.[jStart - 1] <- inf
                if jEnd < lb then
                    curr.[jEnd + 1] <- inf
                let ca = fastLower a.[i - 1]

                for j in jStart..jEnd do
                    let cost = if ca = fastLower b.[j - 1] then 0 else 1
                    let fromUp = if j <= i - 1 + maxDist then prev.[j] + 1 else inf
                    let fromLeft = curr.[j - 1] + 1
                    let fromDiag = prev.[j - 1] + cost
                    let v = min (min fromLeft fromUp) fromDiag
                    curr.[j] <- v
                    if v < rowMin then rowMin <- v

                if rowMin > maxDist then exceeded <- true
                let tmp = prev
                prev <- curr
                curr <- tmp
                i <- i + 1

            if exceeded then ValueNone
            else if prev.[lb] <= maxDist then ValueSome prev.[lb]
            else ValueNone

    /// Case-insensitive Levenshtein distance with a cutoff: ValueNone if the
    /// distance exceeds maxDist (computation stops early when it must).
    let levenshteinWithin (maxDist: int) (a: string) (b: string) =
        if maxDist < 0 || abs (a.Length - b.Length) > maxDist then
            ValueNone
        else
            let rowLength = b.Length + 1
            let prev = ArrayPool<int>.Shared.Rent rowLength
            let curr = ArrayPool<int>.Shared.Rent rowLength

            try
                levenshteinWithinBuffers maxDist a b prev curr
            finally
                ArrayPool<int>.Shared.Return prev
                ArrayPool<int>.Shared.Return curr

    /// The closest candidate within an edit-distance budget scaled by the
    /// value's length, or None. Values shorter than 4 chars are skipped (too noisy).
    let suggestClosest (value: string) (candidates: string seq) : string option =
        if isNull value || value.Length < 4 then
            None
        else
            let maxDist = maxDistanceFor value.Length
            let mutable best: string option = None
            let mutable bestDist = maxDist + 1
            let mutable scanned = 0
            let maxRowLength = value.Length + maxDist + 1
            let prev = ArrayPool<int>.Shared.Rent maxRowLength
            let curr = ArrayPool<int>.Shared.Rent maxRowLength

            try
                use e = candidates.GetEnumerator()

                while bestDist > 1 && scanned < MaxCandidates && e.MoveNext() do
                    let candidate = e.Current
                    scanned <- scanned + 1

                    if not (isNull candidate) && candidate.Length > 0 then
                        match levenshteinWithinBuffers (bestDist - 1) value candidate prev curr with
                        | ValueSome d when d >= 1 ->
                            bestDist <- d
                            best <- Some candidate
                        | _ -> ()

                best
            finally
                ArrayPool<int>.Shared.Return prev
                ArrayPool<int>.Shared.Return curr

    [<Literal>]
    let private MaxCachedSuggestionsPerOwner = 32768

    type private OwnerSuggestionCache() =
        member val Snapshot: string array | null = null with get, set
        member val Results = ConcurrentDictionary<string, string>(StringComparer.Ordinal)

    let private suggestionCaches = ConditionalWeakTable<obj, OwnerSuggestionCache>()

    let private suggestClosestArray (value: string) (candidates: string array) : string option =
        if isNull value || value.Length < 4 || candidates.Length = 0 then
            None
        else
            let maxDist = maxDistanceFor value.Length
            let targetLen = value.Length
            let mutable best: string option = None
            let mutable bestDist = maxDist + 1
            let maxRowLength = targetLen + maxDist + 1
            let prev = ArrayPool<int>.Shared.Rent maxRowLength
            let curr = ArrayPool<int>.Shared.Rent maxRowLength

            try
                let limit = min candidates.Length MaxCandidates
                let mutable idx = 0
                while bestDist > 1 && idx < limit do
                    let candidate = candidates.[idx]
                    idx <- idx + 1
                    if not (isNull candidate) && candidate.Length > 0 then
                        let budget = bestDist - 1
                        if abs (candidate.Length - targetLen) <= budget then
                            match levenshteinWithinBuffers budget value candidate prev curr with
                            | ValueSome d when d >= 1 ->
                                bestDist <- d
                                best <- Some candidate
                            | _ -> ()
                best
            finally
                ArrayPool<int>.Shared.Return prev
                ArrayPool<int>.Shared.Return curr

    /// Formats " (did you mean 'x'?)" for appending to an error message, or "".
    let didYouMean (value: string) (candidates: string seq) =
        match suggestClosest value candidates with
        | Some s -> $" (did you mean '%s{s}'?)"
        | None -> ""

    /// Bounded per-candidate-set memoized variant of didYouMean; snapshots the
    /// capped candidate list into a flat array once per `owner` to avoid repeated
    /// trie traversals, and automatically reclaims with `owner` via ConditionalWeakTable.
    let didYouMeanCached (owner: obj) (value: string) (candidates: string seq) =
        if isNull value || value.Length < 4 then
            ""
        else
            let state = suggestionCaches.GetOrCreateValue(owner)
            match state.Results.TryGetValue(value) with
            | true, cached -> cached
            | false, _ ->
                let snap =
                    let existing = state.Snapshot
                    if not (isNull existing) then
                        existing
                    else
                        let arr = candidates |> Seq.truncate MaxCandidates |> Seq.toArray
                        state.Snapshot <- arr
                        arr
                let formatted =
                    match suggestClosestArray value snap with
                    | Some s -> $" (did you mean '%s{s}'?)"
                    | None -> ""
                if state.Results.Count < MaxCachedSuggestionsPerOwner then
                    state.Results.TryAdd(value, formatted) |> ignore
                formatted

/// Stellaris 4.6 `CReader::ParseAdvancedStatementWithVariables` + `NMathParser` 对齐的内联算术求值器。
module InlineArithmetic =
    open System.Text
    open System.Text.RegularExpressions

    let expressionPattern =
        Regex(@"@\[\s*([^\]]*?)\s*\]", RegexOptions.Compiled ||| RegexOptions.Singleline)

    let private strictNumberStyles =
        NumberStyles.AllowLeadingSign ||| NumberStyles.AllowDecimalPoint

    let private isAsciiLetter (c: char) =
        (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')

    let private isAsciiDigit (c: char) = c >= '0' && c <= '9'

    let private isValidMathChar (c: char) =
        isAsciiDigit c
        || match c with
           | '%'
           | '('
           | ')'
           | '*'
           | '+'
           | '-'
           | '.'
           | '/'
           | '|' -> true
           | _ -> false

    let private tryParseStrictDecimal (text: string) =
        if String.IsNullOrEmpty text then
            None
        else
            let startIdx = if text.[0] = '-' then 1 else 0
            if startIdx >= text.Length then
                None
            else
                let mutable dotCount = 0
                let mutable digitCount = 0
                let mutable ok = true
                for i = startIdx to text.Length - 1 do
                    let c = text.[i]
                    if isAsciiDigit c then
                        digitCount <- digitCount + 1
                    elif c = '.' then
                        dotCount <- dotCount + 1
                        if dotCount > 1 then ok <- false
                    else
                        ok <- false
                if not ok || digitCount = 0 then
                    None
                else
                    match Decimal.TryParse(text, strictNumberStyles, CultureInfo.InvariantCulture) with
                    | true, value -> Some value
                    | _ -> None

    [<Struct>]
    type private MathToken =
        | Number of value: decimal
        | Add
        | Sub
        | Mul
        | Div
        | Mod
        | ParenOpen
        | ParenClose
        | AbsOpen
        | AbsClose

    let private tokenCode =
        function
        | Number _ -> 0
        | Add -> 1
        | Sub -> 2
        | Mul -> 3
        | Div -> 4
        | Mod -> 5
        | ParenOpen -> 6
        | ParenClose -> 7
        | AbsOpen -> 8
        | AbsClose -> 9

    let private opPrecedence =
        function
        | Add
        | Sub -> 1
        | Mul
        | Div
        | Mod -> 2
        | _ -> 0

    let private isBinaryOp =
        function
        | Add
        | Sub
        | Mul
        | Div
        | Mod -> true
        | _ -> false

    /// 对应 4.6 `CReader::ParseAdvancedStatementWithVariables`：先做变量替换并校验字符集。
    let private substituteVariables (variableValues: Map<string, string>) (expression: string) =
        let sb = StringBuilder(expression.Length)
        let mutable i = 0
        let mutable ok = true

        while ok && i < expression.Length do
            let c = expression.[i]
            if isAsciiLetter c then
                let start = i
                i <- i + 1
                while i < expression.Length && (isAsciiLetter expression.[i] || isAsciiDigit expression.[i] || expression.[i] = '_') do
                    i <- i + 1
                let name = "@" + expression.Substring(start, i - start)
                match variableValues |> Map.tryFind name with
                | Some raw ->
                    let trimmed = raw.Trim().Trim('"')
                    match tryParseStrictDecimal trimmed with
                    | Some _ -> sb.Append(trimmed) |> ignore
                    | None -> ok <- false
                | None -> ok <- false
            elif isValidMathChar c then
                sb.Append(c) |> ignore
                i <- i + 1
            elif Char.IsWhiteSpace c then
                i <- i + 1
            else
                ok <- false

        if ok && sb.Length > 0 then Some(sb.ToString()) else None

    /// 对应 4.6 `NMathParser::SolveExpression<CFixedPoint>(CString const&, ...)` 词法分析阶段。
    let private tokenize (mathText: string) =
        let tokens = ResizeArray<MathToken>()
        let absDepthStack = Stack<int>()
        let mutable parenDepth = 0
        let mutable i = 0
        let mutable ok = true

        let prevTokenCode () =
            if tokens.Count = 0 then -1 else tokenCode tokens.[tokens.Count - 1]

        let readNumber (leadingMinus: bool) =
            let start = i
            if leadingMinus then i <- i + 1
            let digitStart = i
            while i < mathText.Length && (isAsciiDigit mathText.[i] || mathText.[i] = '.') do
                i <- i + 1
            if i = digitStart then
                false
            else
                match tryParseStrictDecimal (mathText.Substring(start, i - start)) with
                | Some value ->
                    tokens.Add(Number value)
                    true
                | None -> false

        while ok && i < mathText.Length do
            match mathText.[i] with
            | '%' ->
                tokens.Add Mod
                i <- i + 1
            | '+' ->
                tokens.Add Add
                i <- i + 1
            | '*' ->
                tokens.Add Mul
                i <- i + 1
            | '/' ->
                tokens.Add Div
                i <- i + 1
            | '(' ->
                tokens.Add ParenOpen
                parenDepth <- parenDepth + 1
                i <- i + 1
            | ')' ->
                if parenDepth = 0 then
                    ok <- false
                else
                    tokens.Add ParenClose
                    parenDepth <- parenDepth - 1
                    i <- i + 1
            | '-' ->
                // 仅前一个 token 为 Number(0)、')'(7) 或右 '|'(9) 时为二元减号（掩码 0x281）。
                let prev = prevTokenCode ()
                if prev = 0 || prev = 7 || prev = 9 then
                    tokens.Add Sub
                    i <- i + 1
                else
                    ok <- readNumber true
            | '|' ->
                // 同圆括号层级内第二个 '|' 总是作为右 '|' 闭合；嵌套绝对值须加括号如 |(|a| - b)|。
                if absDepthStack.Count = 0 || absDepthStack.Peek() < parenDepth then
                    tokens.Add AbsOpen
                    absDepthStack.Push parenDepth
                    i <- i + 1
                elif absDepthStack.Peek() = parenDepth then
                    tokens.Add AbsClose
                    absDepthStack.Pop() |> ignore
                    i <- i + 1
                else
                    ok <- false
            | c when isAsciiDigit c || c = '.' ->
                ok <- readNumber false
            | _ ->
                ok <- false

        if ok && parenDepth = 0 && absDepthStack.Count = 0 && tokens.Count > 0 then
            Some tokens
        else
            None

    /// 对应 4.6 `NMathParser::SolveExpression<CFixedPoint>(CPdxArray const&, ...)` 调度场与 RPN 求值。
    let private solveTokens (tokens: ResizeArray<MathToken>) =
        let output = ResizeArray<MathToken>(tokens.Count)
        let opStack = Stack<MathToken>()
        let mutable ok = true

        for token in tokens do
            if ok then
                match token with
                | Number _ -> output.Add token
                | (Add | Sub | Mul | Div | Mod) as op ->
                    while opStack.Count > 0 && isBinaryOp (opStack.Peek()) && opPrecedence (opStack.Peek()) >= opPrecedence op do
                        output.Add(opStack.Pop())
                    opStack.Push op
                | ParenOpen
                | AbsOpen -> opStack.Push token
                | ParenClose ->
                    let mutable found = false
                    while opStack.Count > 0 && not found do
                        let top = opStack.Pop()
                        if top = ParenOpen then found <- true else output.Add top
                    if not found then ok <- false
                | AbsClose ->
                    let mutable found = false
                    while opStack.Count > 0 && not found do
                        let top = opStack.Pop()
                        if top = AbsOpen then
                            found <- true
                            output.Add AbsOpen
                        else
                            output.Add top
                    if not found then ok <- false

        while ok && opStack.Count > 0 do
            let top = opStack.Pop()
            if top = ParenOpen || top = AbsOpen then ok <- false else output.Add top

        if not ok then
            None
        else
            try
                let values = Stack<decimal>()
                for token in output do
                    if ok then
                        match token with
                        | Number v -> values.Push v
                        | AbsOpen ->
                            if values.Count < 1 then ok <- false
                            else values.Push(abs (values.Pop()))
                        | op when isBinaryOp op ->
                            if values.Count < 2 then
                                ok <- false
                            else
                                let r = values.Pop()
                                let l = values.Pop()
                                match op with
                                | Add -> values.Push(l + r)
                                | Sub -> values.Push(l - r)
                                | Mul -> values.Push(l * r)
                                | Div -> if r = 0M then ok <- false else values.Push(l / r)
                                | Mod -> if r = 0M then ok <- false else values.Push(l % r)
                                | _ -> ok <- false
                        | _ -> ok <- false
                if ok && values.Count = 1 then Some(values.Pop()) else None
            with
            | :? OverflowException
            | :? DivideByZeroException -> None

    /// 对 `@[ ... ]` 的内部表达式文本执行严格求值（含变量替换、+ - * / %、括号、|...| 绝对值）。
    let tryEvaluate (variableValues: Map<string, string>) (expression: string) : decimal option =
        if isNull expression then
            None
        else
            let trimmed = expression.Trim()
            if trimmed.Length = 0 then
                None
            else
                substituteVariables variableValues trimmed
                |> Option.bind tokenize
                |> Option.bind solveTokens

    /// 替换文本中全部可静态求值的 `@[ ... ]` 表达式，无法求值时保留原文本。
    let evaluateExpressions (variableValues: Map<string, string>) (text: string) =
        if String.IsNullOrEmpty text || text.IndexOf("@[", StringComparison.Ordinal) < 0 then
            text
        else
            expressionPattern.Replace(
                text,
                MatchEvaluator(fun m ->
                    match tryEvaluate variableValues m.Groups.[1].Value with
                    | Some value -> value.ToString("G29", CultureInfo.InvariantCulture)
                    | None -> m.Value)
            )
