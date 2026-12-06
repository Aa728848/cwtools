// Copyright (c) Microsoft Corporation.  All Rights Reserved.  See License.txt in the project root for license information.


/// Anything to do with special names of identifiers and other lexical rules
module CWTools.Utilities.Position

open System
open System.IO
open System.Collections.Generic
open System.Runtime.CompilerServices
open System.Runtime.InteropServices
open System.Runtime.Serialization
open System.Threading
open Microsoft.FSharp.Core.Printf

let rec pown32 n =
    if n = 0 then 0 else (pown32 (n - 1) ||| (1 <<< (n - 1)))

let rec pown64 n =
    if n = 0 then 0L else (pown64 (n - 1) ||| (1L <<< (n - 1)))

let mask32 m n = (pown32 n) <<< m
let mask64 m n = (pown64 n) <<< m

type FileIndex = int32

[<Literal>]
let columnBitCount = 21

[<Literal>]
let lineBitCount = 22

let maxColumn = (1 <<< columnBitCount) - 1 // 2,097,151

let maxLine = (1 <<< lineBitCount) - 1 // 4,194,303

[<Literal>]
let private columnMaskU = 0x1F_FFFFUL

[<Literal>]
let private lineMaskU = 0x3F_FFFFUL

let inline private clampField (v: int) (hi: int) =
    if v <= 0 then 0
    elif v >= hi then hi
    else v

let posBitCount = lineBitCount + columnBitCount
let _ = assert (posBitCount <= 63)

[<Struct; CustomEquality; NoComparison; IsReadOnly>]
[<System.Diagnostics.DebuggerDisplay("{Line},{Column}")>]
type pos(code: int64) =
    new(l, c) =
        let l' = clampField l maxLine
        let c' = clampField c maxColumn
        let p = int64 ((uint64 c') ||| (uint64 l' <<< columnBitCount))
        pos p

    member p.Line = int32 ((uint64 code >>> columnBitCount) &&& lineMaskU)
    member p.Column = int32 (uint64 code &&& columnMaskU)

    member r.Encoding = code
    static member EncodingSize = posBitCount
    static member Decode(code: int64) : pos = pos code

    member p.Equals(other: pos) = code = other.Encoding

    override p.Equals(obj) =
        match obj with
        | :? pos as p2 -> code = p2.Encoding
        | _ -> false

    override p.GetHashCode() = code.GetHashCode()
    override p.ToString() = sprintf "(%d,%d)" p.Line p.Column

    interface IEquatable<pos> with
        member _.Equals(other) = code = other.Encoding

[<Literal>]
let fileIndexBitCount = 31

[<Literal>]
let startLineBitCount = lineBitCount

[<Literal>]
let startColumnBitCount = columnBitCount

[<Literal>]
let heightBitCount = lineBitCount

[<Literal>]
let endColumnBitCount = columnBitCount

[<Literal>]
let isSyntheticBitCount = 1

// 128-bit (exact 16-byte) symmetric zero-cross-word layout:
//   codeLo: startLine (22) @ 0 | startColumn (21) @ 22 | endColumn (21) @ 43   = 64 bits
//   codeHi: fileIndex (31) @ 0 | height      (22) @ 31 | reserved  (10) @ 53 | isSynthetic (1) @ 63 = 64 bits
[<Literal>]
let startLineShift = 0

[<Literal>]
let startColumnShift = 22

[<Literal>]
let endColumnShift = 43

[<Literal>]
let fileIndexShift = 0

[<Literal>]
let heightShift = 31

[<Literal>]
let isSyntheticShift = 63

[<Literal>]
let private fileIndexMaskU = 0x7FFF_FFFFUL

[<Literal>]
let private heightMaskU = 0x3F_FFFFUL

[<Literal>]
let private isSyntheticMask = System.Int64.MinValue // 1L <<< 63

#if DEBUG
let _ =
    assert (startLineBitCount + startColumnBitCount + endColumnBitCount = 64)
    assert (fileIndexBitCount + heightBitCount + isSyntheticBitCount <= 64)
    assert (startColumnShift = startLineShift + startLineBitCount)
    assert (endColumnShift = startColumnShift + startColumnBitCount)
    assert (heightShift = fileIndexShift + fileIndexBitCount)
    assert (heightShift + heightBitCount <= isSyntheticShift)
    assert (lineMaskU = uint64 (mask64 0 startLineBitCount))
    assert (columnMaskU = uint64 (mask64 0 startColumnBitCount))
    assert (heightMaskU = uint64 (mask64 0 heightBitCount))
    assert (fileIndexMaskU = uint64 (mask64 0 fileIndexBitCount))
#endif

[<AbstractClass; Sealed>]
type private FileIndexThreadCache() =
    [<ThreadStatic; DefaultValue>]
    static val mutable private lastTable: obj
    [<ThreadStatic; DefaultValue>]
    static val mutable private lastFile: string
    [<ThreadStatic; DefaultValue>]
    static val mutable private lastIndex: int

    static member TryGet(table: obj, file: string, idx: byref<int>) =
        if obj.ReferenceEquals(FileIndexThreadCache.lastTable, table)
           && (obj.ReferenceEquals(FileIndexThreadCache.lastFile, file)
               || String.Equals(FileIndexThreadCache.lastFile, file, StringComparison.Ordinal)) then
            idx <- FileIndexThreadCache.lastIndex
            true
        else
            false

    static member Set(table: obj, file: string, idx: int) =
        FileIndexThreadCache.lastTable <- table
        FileIndexThreadCache.lastFile <- file
        FileIndexThreadCache.lastIndex <- idx

// This is just a standard unique-index table
type FileIndexTable() =
    // Reads used to race with Dictionary/ResizeArray growth while the write path
    // parsed files outside the game-state write lock (e.g. PrepareUpdateFileInteractive).
    // A ReaderWriterLockSlim keeps reads concurrent and synchronized with writes, and
    // stays serializable by FsPickler (unlike ConcurrentDictionary, which has no
    // built-in pickler). The lock is recreated after deserialization.
    let indexToFileTable = new ResizeArray<_>(11)
    let fileToIndexTable = new Dictionary<string, int>(11)

    [<NonSerialized>]
    let mutable rwLock = new System.Threading.ReaderWriterLockSlim()

    [<OnDeserialized>]
    member _.OnDeserialized(_context: StreamingContext) =
        rwLock <- new System.Threading.ReaderWriterLockSlim()

    member t.FileToIndex f =
        let mutable cachedIdx = 0
        if FileIndexThreadCache.TryGet(t, f, &cachedIdx) then
            cachedIdx
        else
            rwLock.EnterReadLock()

            let mutable found = false
            let mutable res = 0

            try
                found <- fileToIndexTable.TryGetValue(f, &res)
            finally
                rwLock.ExitReadLock()

            let idx =
                if found then
                    res
                else
                    rwLock.EnterWriteLock()

                    try
                        let mutable res = 0 in
                        let ok = fileToIndexTable.TryGetValue(f, &res) in

                        if ok then
                            res
                        else
                            let n = indexToFileTable.Count in
                            if n = Int32.MaxValue then
                                invalidOp "FileIndexTable exceeded maximum capacity (2,147,483,647 unique files)."
                            indexToFileTable.Add(f)
                            fileToIndexTable.[f] <- n
                            n
                    finally
                        rwLock.ExitWriteLock()

            FileIndexThreadCache.Set(t, f, idx)
            idx

    member t.IndexToFile n =
        rwLock.EnterReadLock()

        try
            (if n < 0 then
                 failwithf "fileOfFileIndex: negative argument: n = %d\n" n)

            (if n >= indexToFileTable.Count then
                 failwithf "fileOfFileIndex: invalid argument: n = %d\n" n)

            indexToFileTable.[n]
        finally
            rwLock.ExitReadLock()
let maxFileIndex = System.Int32.MaxValue // 2,147,483,647 (31-bit non-negative FileIndex)

// ++GLOBAL MUTABLE STATE
// WARNING: Global Mutable State, holding a mapping between integers and filenames
let mutable fileIndexTable = new FileIndexTable()

let fileIndexOfFile f = fileIndexTable.FileToIndex(f)

let fileOfFileIndex n = fileIndexTable.IndexToFile(n)

let mkPos l c = pos (l, c)

/// Exact 16-byte (128-bit) read-only source span struct:
///   codeLo: startLine (22) | startColumn (21) | endColumn (21)
///   codeHi: fileIndex (31) | height (22) | reserved (10) | isSynthetic (1)
/// All fields saturate on out-of-range inputs so adjacent bitfields can never be corrupted (INV-18).
/// Equality and hashing include all 128 bits including FileIndex and IsSynthetic (INV-18b).
[<Struct; CustomEquality; NoComparison; IsReadOnly; StructLayout(LayoutKind.Sequential)>]
#if DEBUG
[<System.Diagnostics.DebuggerDisplay("({StartLine},{StartColumn}-{EndLine},{EndColumn}) {FileName} IsSynthetic={IsSynthetic} -> {DebugCode}")>]
#else
[<System.Diagnostics.DebuggerDisplay("({StartLine},{StartColumn}-{EndLine},{EndColumn}) {FileName} IsSynthetic={IsSynthetic}")>]
#endif
type range(codeLo: int64, codeHi: int64) =
    static member Zero = range (0L, 0L)

    new(fidx, bl, bc, el, ec) =
        let fi' = if fidx <= 0 then 0 else fidx
        let bl' = clampField bl maxLine
        let bc' = clampField bc maxColumn
        let el' = if el <= bl' then bl' elif el >= maxLine then maxLine else el
        let ec' = clampField ec maxColumn
        let height' = el' - bl'
        let lo =
            int64 (
                uint64 bl'
                ||| (uint64 bc' <<< startColumnShift)
                ||| (uint64 ec' <<< endColumnShift)
            )
        let hi =
            int64 (
                uint64 fi'
                ||| (uint64 height' <<< heightShift)
            )
        range (lo, hi)

    new(fidx, b: pos, e: pos) = range (fidx, b.Line, b.Column, e.Line, e.Column)

    member _.StartLine = int32 (uint64 codeLo &&& lineMaskU)
    member _.StartColumn = int32 ((uint64 codeLo >>> startColumnShift) &&& columnMaskU)
    member r.EndLine = int32 ((uint64 codeHi >>> heightShift) &&& heightMaskU) + r.StartLine
    member _.EndColumn = int32 (uint64 codeLo >>> endColumnShift)
    member _.IsSynthetic = codeHi < 0L
    member r.Start = pos (r.StartLine, r.StartColumn)
    member r.End = pos (r.EndLine, r.EndColumn)
    member _.FileIndex = int32 (uint64 codeHi &&& fileIndexMaskU)
    member m.StartRange = range (m.FileIndex, m.Start, m.Start)
    member m.EndRange = range (m.FileIndex, m.End, m.End)
    member r.FileName = fileOfFileIndex r.FileIndex
#if DEBUG
    member r.DebugCode =
        try
            let endCol = r.EndColumn - 1
            let startCol = r.StartColumn - 1

            File.ReadAllLines(r.FileName)
            |> Seq.skip (r.StartLine - 1)
            |> Seq.take (r.EndLine - r.StartLine + 1)
            |> String.concat "\n"
            |> fun s -> s.Substring(startCol + 1, s.LastIndexOf("\n", StringComparison.Ordinal) + 1 - startCol + endCol)
        with e ->
            e.ToString()
#endif
    member _.MakeSynthetic() = range (codeLo, codeHi ||| isSyntheticMask)

    override r.ToString() =
        sprintf
            "%s (%d,%d--%d,%d) IsSynthetic=%b"
            r.FileName
            r.StartLine
            r.StartColumn
            r.EndLine
            r.EndColumn
            r.IsSynthetic

    member r.ToShortString() =
        sprintf "(%d,%d--%d,%d)" r.StartLine r.StartColumn r.EndLine r.EndColumn

    member _.CodeLo = codeLo
    member _.CodeHi = codeHi

    override r.Equals(obj) =
        match obj with
        | :? range as r2 -> r.Equals(r2)
        | _ -> false

    override _.GetHashCode() = HashCode.Combine(codeLo, codeHi)
    member _.Equals(other: range) = other.CodeLo = codeLo && other.CodeHi = codeHi

    interface IEquatable<range> with
        member _.Equals(other) = other.CodeLo = codeLo && other.CodeHi = codeHi

let memoize (keyFunction: 'a -> 'b) (memFunction: 'a -> 'c) =
    let dict = new System.Collections.Concurrent.ConcurrentDictionary<'b, 'c>()

    fun n ->
        match dict.TryGetValue(keyFunction (n)) with
        | true, v -> v
        | _ ->
            let temp = memFunction (n)
            dict.TryAdd(keyFunction (n), temp) |> ignore
            temp


let safeGetFullPath (f: string) =
    if String.IsNullOrEmpty f then
        f
    else
        try
            Path.GetFullPath f
        with _ ->
            f

let mkRangePath (f: string) =
    if Path.IsPathRooted f then
        safeGetFullPath f
    else
        f

let mkRangePathMem = memoize id mkRangePath

let mkRange (f: string) b e =
    // remove relative parts from full path
    // let normalizedFilePath = if System.IO.Path.IsPathRooted f then try Path.GetFullPath f with _ -> f else f
    let normalizedFilePath = mkRangePathMem f
    range (fileIndexOfFile normalizedFilePath, b, e)

let mkFileIndexRange fi b e = range (fi, b, e)

(* end representation, start derived ops *)
let orderOn p (pxOrder: IComparer<'U>) =
    { new IComparer<'T> with
        member _.Compare(x, xx) = pxOrder.Compare(p x, p xx) }

let porder (compare1: IComparer<'T1>, compare2: IComparer<'T2>) =
    { new IComparer<'T1 * 'T2> with
        member _.Compare((a1, a2), (aa1, aa2)) =
            let res1 = compare1.Compare(a1, aa1)
            if res1 <> 0 then res1 else compare2.Compare(a2, aa2) }

module Int32 =
    let order = LanguagePrimitives.FastGenericComparer<int>

let posGt (p1: pos) (p2: pos) =
    (p1.Line > p2.Line || (p1.Line = p2.Line && p1.Column > p2.Column))

let posEq (p1: pos) (p2: pos) =
    (p1.Line = p2.Line && p1.Column = p2.Column)

let posGeq p1 p2 = posEq p1 p2 || posGt p1 p2
let posLt p1 p2 = posGt p2 p1

let rangeContainsRange (m1: range) (m2: range) =
    m1.FileIndex = m2.FileIndex && posGeq m2.Start m1.Start && posGeq m1.End m2.End

let rangeContainsPos (m1: range) p = posGeq p m1.Start && posGeq m1.End p

let rangeN filename line =
    mkRange filename (mkPos line 0) (mkPos line 0)

let pos0 = mkPos 1 0

#if CHECK_LINE0_TYPES // turn on to check that we correctly transform zero-based line counts to one-based line counts
// Visual Studio uses line counts starting at 0, F# uses them starting at 1
[<Measure>]
type ZeroBasedLineAnnotation

type Line0 = int<ZeroBasedLineAnnotation>
#else
type Line0 = int
#endif