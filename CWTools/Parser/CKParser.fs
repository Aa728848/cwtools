namespace CWTools.Parser

open System
open System.Globalization
open System.Text
open FParsec
open CWTools.Utilities
open CWTools.Utilities.Position
open CWTools.Utilities.Utils
open Types


module CKParser =

    let private encoding1252 =
        Encoding.RegisterProvider(CodePagesEncodingProvider.Instance)
        Encoding.GetEncoding(1252)

    let private strictUtf8 = UTF8Encoding(false, true)

    /// 优先按严格 UTF-8 读取（同时兼容带/不带 BOM），遇到非法 UTF-8 字节再回退 Windows-1252。
    let private readScriptText (filepath: string) =
        try
            System.IO.File.ReadAllText(filepath, strictUtf8)
        with :? DecoderFallbackException ->
            System.IO.File.ReadAllText(filepath, encoding1252)

    let private idAsciiTable =
        let t = Array.zeroCreate<bool> 128
        for c = int 'a' to int 'z' do t.[c] <- true
        for c = int 'A' to int 'Z' do t.[c] <- true
        for c = int '0' to int '9' do t.[c] <- true
        for c in SharedParsers.idCharArray do
            if int c < 128 then t.[int c] <- true
        t.[0x11] <- true
        t.[0x13] <- true
        t

    let private valueAsciiTable =
        let t = Array.zeroCreate<bool> 128
        for c = int 'a' to int 'z' do t.[c] <- true
        for c = int 'A' to int 'Z' do t.[c] <- true
        for c = int '0' to int '9' do t.[c] <- true
        for c in SharedParsers.valueCharArray do
            if int c < 128 then t.[int c] <- true
        t.[0x11] <- true
        t.[0x13] <- true
        t

    let inline private isIdCharFast (c: char) =
        let code = int c
        if code < 128 then idAsciiTable.[code]
        else not (Char.IsWhiteSpace c) && c <> '\uFEFF'

    let inline private isValueCharFast (c: char) =
        let code = int c
        if code < 128 then valueAsciiTable.[code]
        else not (Char.IsWhiteSpace c) && c <> '\uFEFF'

    let inline private isAsciiDigit (c: char) = c >= '0' && c <= '9'

    [<Literal>]
    let private MaxFastDepth = 128

    /// Zero-backtracking recursive-descent scanner equivalent to SharedParsers.all.
    /// Returns ValueNone on uncommon edge syntax or any malformed input so the caller
    /// transparently falls back to FParsec with byte-identical Failure diagnostics.
    let internal tryParseStringFast (text: string) (filename: string) : struct (Statement list * FParsec.Position) voption =
        if isNull text then
            ValueNone
        else
            let len = text.Length
            let fileIdx = fileIndexOfFile filename
            let sm = StringResource.stringManager
            let mutable i = 0
            let mutable line = 1
            let mutable col = 0
            let mutable failed = false

            let inline mkR sLine sCol eLine eCol =
                mkFileIndexRange fileIdx (mkPos sLine sCol) (mkPos eLine eCol)

            let skipSpaces () =
                let mutable cont = true
                while cont && i < len do
                    let c = text.[i]
                    if c = ' ' || c = '\t' then
                        i <- i + 1
                        col <- col + 1
                    elif c = '\n' then
                        i <- i + 1
                        line <- line + 1
                        col <- 0
                    elif c = '\r' then
                        i <- i + (if i + 1 < len && text.[i + 1] = '\n' then 2 else 1)
                        line <- line + 1
                        col <- 0
                    elif c = '\uFEFF' || c = '\u000b' || c = '\u000c' || (c > '\u007f' && Char.IsWhiteSpace c) then
                        failed <- true
                        cont <- false
                    else
                        cont <- false

            let inline isSimpleWs (c: char) = c = ' ' || c = '\t' || c = '\r' || c = '\n'

            let isOperatorLookaheadAt (pos: int) =
                if pos >= len then
                    false
                else
                    match text.[pos] with
                    | '='
                    | '>'
                    | '<'
                    | '!' -> true
                    | '?' ->
                        let mutable p = pos + 1
                        if p < len && text.[p] = '=' then
                            true
                        else
                            let wsStart = p
                            while p < len && isSimpleWs text.[p] do
                                p <- p + 1
                            p > wsStart && p < len && text.[p] = '='
                    | _ -> false

            let tryReadOperator (topLevel: bool) : Operator voption =
                if i >= len then
                    ValueNone
                else
                    let c = text.[i]
                    let c2 = if i + 1 < len then text.[i + 1] else '\000'
                    match c with
                    | '=' ->
                        if c2 = '=' then
                            i <- i + 2
                            col <- col + 2
                            skipSpaces ()
                            ValueSome Operator.EqualEqual
                        else
                            i <- i + 1
                            col <- col + 1
                            skipSpaces ()
                            ValueSome Operator.Equals
                    | '<' ->
                        if c2 = '=' then
                            i <- i + 2
                            col <- col + 2
                            skipSpaces ()
                            ValueSome Operator.LessThanOrEqual
                        elif topLevel then
                            // Top-level bare '<' can be consumed as a value token by SharedParsers.valueList.
                            failed <- true
                            ValueNone
                        else
                            i <- i + 1
                            col <- col + 1
                            skipSpaces ()
                            ValueSome Operator.LessThan
                    | '>' ->
                        if c2 = '=' then
                            i <- i + 2
                            col <- col + 2
                            skipSpaces ()
                            ValueSome Operator.GreaterThanOrEqual
                        elif topLevel then
                            failed <- true
                            ValueNone
                        else
                            i <- i + 1
                            col <- col + 1
                            skipSpaces ()
                            ValueSome Operator.GreaterThan
                    | '!' ->
                        if c2 = '=' then
                            i <- i + 2
                            col <- col + 2
                            skipSpaces ()
                            ValueSome Operator.NotEqual
                        else
                            failed <- true
                            ValueNone
                    | '?' ->
                        if c2 = '=' then
                            i <- i + 2
                            col <- col + 2
                            skipSpaces ()
                            ValueSome Operator.QuestionEqual
                        else
                            let savedI, savedL, savedC = i, line, col
                            i <- i + 1
                            col <- col + 1
                            let wsStart = i
                            skipSpaces ()
                            if not failed && i > wsStart && i < len && text.[i] = '=' then
                                i <- i + 1
                                col <- col + 1
                                skipSpaces ()
                                ValueSome Operator.QuestionSpaceEqual
                            else
                                i <- savedI
                                line <- savedL
                                col <- savedC
                                ValueNone
                    | _ -> ValueNone

            let readQuotedToken () : StringTokens =
                // Assumes text.[i] = '"'
                i <- i + 1
                col <- col + 1
                let contentStart = i
                let mutable sb: StringBuilder | null = null
                let mutable closed = false

                while i < len && not closed do
                    let c = text.[i]
                    if c = '"' then
                        closed <- true
                        if not (isNull sb) then
                            ()
                        i <- i + 1
                        col <- col + 1
                    elif c = '\\' then
                        if isNull sb then
                            sb <- StringBuilder(32)
                            if i > contentStart then
                                sb.Append(text, contentStart, i - contentStart) |> ignore
                        if i + 1 < len && text.[i + 1] = '"' then
                            sb.Append('"') |> ignore
                            i <- i + 2
                            col <- col + 2
                        else
                            sb.Append('\\') |> ignore
                            i <- i + 1
                            col <- col + 1
                    elif c = '\n' then
                        if not (isNull sb) then sb.Append('\n') |> ignore
                        i <- i + 1
                        line <- line + 1
                        col <- 0
                    elif c = '\r' then
                        // FParsec CharStream normalizes newlines inside strings; fall back for exact parity.
                        failed <- true
                        closed <- true
                    else
                        if not (isNull sb) then sb.Append(c) |> ignore
                        i <- i + 1
                        col <- col + 1

                if failed || not closed then
                    failed <- true
                    Unchecked.defaultof<StringTokens>
                elif isNull sb then
                    // i already moved past closing '"'
                    sm.InternIdentifierSpan(text.AsSpan(contentStart, i - 1 - contentStart))
                else
                    sm.InternIdentifierToken(sb.ToString())

            let parseNumericOrStringSpan (startIdx: int) (endIdx: int) : Value =
                let span = text.AsSpan(startIdx, endIdx - startIdx)
                let slen = span.Length
                let first = span.[0]
                if first = '0' && slen >= 2 && isAsciiDigit span.[1] then
                    // Preserve leading zeros as Value.String (matches SharedParsers.valueCustom).
                    Value.String(sm.InternIdentifierSpan span)
                else
                    let mutable dotCount = 0
                    let mutable allIntChars = true
                    let mutable hasSuspicious = false
                    let numStart = if first = '-' then 1 else 0
                    if numStart >= slen then
                        allIntChars <- false
                    for k = numStart to slen - 1 do
                        let ch = span.[k]
                        if isAsciiDigit ch then
                            ()
                        elif ch = '.' then
                            allIntChars <- false
                            dotCount <- dotCount + 1
                        else
                            allIntChars <- false
                            if ch = 'e' || ch = 'E' || ch = 'x' || ch = 'X' || ch = 'o' || ch = 'O' || ch = 'b' || ch = 'B' || ch = 'i' || ch = 'I' || ch = 'n' || ch = 'N' then
                                hasSuspicious <- true

                    if allIntChars then
                        let mutable iv = 0L
                        if Int64.TryParse(span, NumberStyles.Integer, CultureInfo.InvariantCulture, &iv) then
                            Value.Int iv
                        else
                            failed <- true
                            Value.Bool false
                    elif dotCount = 1 && not hasSuspicious && slen > numStart + 1 then
                        // Check all remaining non-dot chars are digits and dot is flanked by digits (avoid -1. / .5 edge diffs).
                        let dotIdx = span.IndexOf('.')
                        let mutable digitsOnly = dotIdx > numStart && dotIdx < slen - 1
                        let mutable k = numStart
                        while digitsOnly && k < slen do
                            if k <> dotIdx && not (isAsciiDigit span.[k]) then
                                digitsOnly <- false
                            k <- k + 1
                        if digitsOnly then
                            let mutable dv = 0.0
                            if Double.TryParse(span, NumberStyles.AllowLeadingSign ||| NumberStyles.AllowDecimalPoint, CultureInfo.InvariantCulture, &dv)
                               && Double.IsFinite dv then
                                try
                                    Value.Float(decimal dv)
                                with _ ->
                                    failed <- true
                                    Value.Bool false
                            else
                                failed <- true
                                Value.Bool false
                        else
                            Value.String(sm.InternIdentifierSpan span)
                    elif hasSuspicious || dotCount = 1 then
                        // Possible scientific notation, hex/oct/bin, inf/nan, or trailing dot -> fall back to FParsec.
                        failed <- true
                        Value.Bool false
                    else
                        Value.String(sm.InternIdentifierSpan span)

            let parseSimpleWordSpan (startIdx: int) (endIdx: int) : Value =
                let span = text.AsSpan(startIdx, endIdx - startIdx)
                let slen = span.Length
                let c0 = span.[0]
                if isAsciiDigit c0 || c0 = '-' then
                    parseNumericOrStringSpan startIdx endIdx
                elif slen = 3 && c0 = 'y' && span.[1] = 'e' && span.[2] = 's' then
                    Value.Bool true
                elif slen = 2 && c0 = 'n' && span.[1] = 'o' then
                    Value.Bool false
                else
                    Value.String(sm.InternIdentifierSpan span)

            let readColorFloat () : (range * Value) =
                let sL, sC = line, col
                let vStart = i
                while i < len && isValueCharFast text.[i] do
                    i <- i + 1
                    col <- col + 1
                if i = vStart then
                    failed <- true
                    Unchecked.defaultof<_>
                else
                    let span = text.AsSpan(vStart, i - vStart)
                    let mutable dv = 0.0
                    let mutable hasExp = false
                    for k = 0 to span.Length - 1 do
                        let ch = span.[k]
                        if not (isAsciiDigit ch || ch = '-' || ch = '.') then hasExp <- true
                    if not hasExp
                       && Double.TryParse(span, NumberStyles.AllowLeadingSign ||| NumberStyles.AllowDecimalPoint, CultureInfo.InvariantCulture, &dv)
                       && Double.IsFinite dv then
                        let r = mkR sL sC line col
                        skipSpaces ()
                        try
                            r, Value.Float(decimal dv)
                        with _ ->
                            failed <- true
                            Unchecked.defaultof<_>
                    else
                        failed <- true
                        Unchecked.defaultof<_>

            let readColorInt () : (range * Value) =
                let sL, sC = line, col
                let vStart = i
                while i < len && isValueCharFast text.[i] do
                    i <- i + 1
                    col <- col + 1
                if i = vStart then
                    failed <- true
                    Unchecked.defaultof<_>
                else
                    let span = text.AsSpan(vStart, i - vStart)
                    let mutable iv = 0L
                    if Int64.TryParse(span, NumberStyles.Integer, CultureInfo.InvariantCulture, &iv) then
                        let r = mkR sL sC line col
                        skipSpaces ()
                        r, Value.Int iv
                    else
                        failed <- true
                        Unchecked.defaultof<_>

            let readColorClause (isFloat: bool) : Value =
                if i >= len || text.[i] <> '{' then
                    failed <- true
                    Value.Bool false
                else
                    i <- i + 1
                    col <- col + 1
                    skipSpaces ()
                    let readElem () = if isFloat then readColorFloat () else readColorInt ()
                    let a = readElem ()
                    let b = if not failed then readElem () else Unchecked.defaultof<_>
                    let c = if not failed then readElem () else Unchecked.defaultof<_>
                    if failed || i >= len then
                        failed <- true
                        Value.Bool false
                    elif text.[i] = '}' then
                        i <- i + 1
                        col <- col + 1
                        // SharedParsers.rgb / hsv end with `.>> ws`!
                        skipSpaces ()
                        Value.Clause [ Statement.Value a; Statement.Value b; Statement.Value c ]
                    else
                        let d = readElem ()
                        if failed || i >= len || text.[i] <> '}' then
                            failed <- true
                            Value.Bool false
                        else
                            i <- i + 1
                            col <- col + 1
                            skipSpaces ()
                            Value.Clause [ Statement.Value a; Statement.Value b; Statement.Value c; Statement.Value d ]

            let inline isSpecialPrefixAt (pos: int) =
                let rem = len - pos
                let c0 = text.[pos]
                if c0 = '@' then
                    rem >= 2 && (text.[pos + 1] = '[' || (rem >= 3 && text.[pos + 1] = '\\' && text.[pos + 2] = '['))
                elif rem >= 3 then
                    let c1 = text.[pos + 1]
                    let c2 = text.[pos + 2]
                    (c0 = 'r' && c1 = 'g' && c2 = 'b')
                    || (c0 = 'R' && c1 = 'G' && c2 = 'B')
                    || (c0 = 'h' && c1 = 's' && c2 = 'v')
                    || (c0 = 'H' && c1 = 'S' && c2 = 'V')
                else
                    false

            let rec parseValue (depth: int) : Value =
                if i >= len then
                    failed <- true
                    Value.Bool false
                else
                    let c = text.[i]
                    if c = '{' then
                        if depth >= MaxFastDepth then
                            failed <- true
                            Value.Bool false
                        else
                            i <- i + 1
                            col <- col + 1
                            skipSpaces ()
                            let stmts = parseStatements true (depth + 1)
                            if not failed && i < len && text.[i] = '}' then
                                i <- i + 1
                                col <- col + 1
                                Value.Clause stmts
                            else
                                failed <- true
                                Value.Bool false
                    elif c = '"' then
                        let tok = readQuotedToken ()
                        if failed then Value.Bool false else Value.QString tok
                    elif c = '@' && i + 1 < len && text.[i + 1] = '[' then
                        let startIdx = i
                        i <- i + 2
                        col <- col + 2
                        while i < len && text.[i] <> ']' do
                            let ch = text.[i]
                            if ch = '\n' then
                                i <- i + 1
                                line <- line + 1
                                col <- 0
                            elif ch = '\r' then
                                failed <- true
                                i <- len
                            else
                                i <- i + 1
                                col <- col + 1
                        if not failed && i < len && text.[i] = ']' then
                            i <- i + 1
                            col <- col + 1
                            Value.String(sm.InternIdentifierSpan(text.AsSpan(startIdx, i - startIdx)))
                        else
                            failed <- true
                            Value.Bool false
                    elif c = '@' && i + 2 < len && text.[i + 1] = '\\' && text.[i + 2] = '[' then
                        failed <- true
                        Value.Bool false
                    elif i + 2 < len
                         && ((c = 'r' && text.[i + 1] = 'g' && text.[i + 2] = 'b')
                             || (c = 'R' && text.[i + 1] = 'G' && text.[i + 2] = 'B')) then
                        i <- i + 3
                        col <- col + 3
                        skipSpaces ()
                        readColorClause false
                    elif i + 2 < len && c = 'h' && text.[i + 1] = 's' && text.[i + 2] = 'v' then
                        i <- i + 3
                        col <- col + 3
                        skipSpaces ()
                        if i + 2 < len && text.[i] = '3' && text.[i + 1] = '6' && text.[i + 2] = '0' then
                            i <- i + 3
                            col <- col + 3
                            skipSpaces ()
                        readColorClause true
                    elif i + 2 < len && c = 'H' && text.[i + 1] = 'S' && text.[i + 2] = 'V' then
                        i <- i + 3
                        col <- col + 3
                        skipSpaces ()
                        readColorClause true
                    elif isValueCharFast c then
                        let startIdx = i
                        i <- i + 1
                        col <- col + 1
                        while i < len && isValueCharFast text.[i] do
                            i <- i + 1
                            col <- col + 1
                        parseSimpleWordSpan startIdx i
                    else
                        failed <- true
                        Value.Bool false

            and parseStatements (stopAtBrace: bool) (depth: int) : Statement list =
                let buf = ResizeArray<Statement>(8)
                let topLevel = not stopAtBrace

                while i < len && not failed && not (stopAtBrace && text.[i] = '}') do
                    let c = text.[i]
                    let sL, sC = line, col

                    if c = '#' then
                        i <- i + 1
                        col <- col + 1
                        let cStart = i
                        while i < len && text.[i] <> '\n' && text.[i] <> '\r' do
                            i <- i + 1
                            col <- col + 1
                        let cEnd = i
                        let commentText =
                            if cEnd = cStart then "" else text.Substring(cStart, cEnd - cStart)
                        if i < len then
                            if text.[i] = '\r' && i + 1 < len && text.[i + 1] = '\n' then
                                i <- i + 2
                            else
                                i <- i + 1
                            line <- line + 1
                            col <- 0
                        skipSpaces ()
                        if not failed then
                            buf.Add(CommentStatement { Position = mkR sL sC line col; Comment = commentText })
                    elif c = '{' then
                        let v = parseValue depth
                        skipSpaces ()
                        if not failed then
                            if isOperatorLookaheadAt i then
                                failed <- true
                            else
                                buf.Add(Statement.Value(mkR sL sC line col, v))
                    elif c = '"' then
                        let hasLeadingWsInside = i + 1 < len && isSimpleWs text.[i + 1]
                        let tok = readQuotedToken ()
                        if not failed then
                            skipSpaces ()
                            if not failed then
                                if isOperatorLookaheadAt i then
                                    if hasLeadingWsInside then
                                        // SharedParsers.keyQStr uses `ch '"'` which skips leading whitespace inside quotes.
                                        failed <- true
                                    else
                                        match tryReadOperator topLevel with
                                        | ValueSome op ->
                                            let v = parseValue depth
                                            if not failed then
                                                let eL, eC = line, col
                                                skipSpaces ()
                                                if not failed then
                                                    let keyStr = "\"" + sm.GetStringForIDs tok + "\""
                                                    buf.Add(KeyValue(PosKeyValue(mkR sL sC eL eC, KeyValueItem(keyStr, v, op))))
                                        | ValueNone ->
                                            failed <- true
                                else
                                    buf.Add(Statement.Value(mkR sL sC line col, Value.QString tok))
                    elif c = '@' && i + 1 < len && (text.[i + 1] = '[' || (i + 2 < len && text.[i + 1] = '\\' && text.[i + 2] = '[')) then
                        let v = parseValue depth
                        skipSpaces ()
                        if not failed then
                            if isOperatorLookaheadAt i then
                                failed <- true
                            else
                                buf.Add(Statement.Value(mkR sL sC line col, v))
                    elif isIdCharFast c then
                        let startIdx = i
                        let mutable hasQuote = false
                        while i < len && isIdCharFast text.[i] do
                            if text.[i] = '"' then hasQuote <- true
                            i <- i + 1
                            col <- col + 1
                        let idEnd = i
                        if hasQuote then
                            failed <- true
                        elif i < len && isValueCharFast text.[i] then
                            // Token extends with value-only chars (e.g. '/', ',', ';', '(', ')', '*', '%').
                            i <- startIdx
                            line <- sL
                            col <- sC
                            let v = parseValue depth
                            skipSpaces ()
                            if not failed then
                                if isOperatorLookaheadAt i then
                                    failed <- true
                                else
                                    buf.Add(Statement.Value(mkR sL sC line col, v))
                        else
                            skipSpaces ()
                            if not failed then
                                if isOperatorLookaheadAt i then
                                    match tryReadOperator topLevel with
                                    | ValueSome op ->
                                        let keyStr = sm.InternAndGetString(text.AsSpan(startIdx, idEnd - startIdx))
                                        let v = parseValue depth
                                        if not failed then
                                            let eL, eC = line, col
                                            skipSpaces ()
                                            if not failed then
                                                buf.Add(KeyValue(PosKeyValue(mkR sL sC eL eC, KeyValueItem(keyStr, v, op))))
                                    | ValueNone ->
                                        failed <- true
                                elif isSpecialPrefixAt startIdx then
                                    i <- startIdx
                                    line <- sL
                                    col <- sC
                                    let v = parseValue depth
                                    skipSpaces ()
                                    if not failed then
                                        if isOperatorLookaheadAt i then
                                            failed <- true
                                        else
                                            buf.Add(Statement.Value(mkR sL sC line col, v))
                                else
                                    let v = parseSimpleWordSpan startIdx idEnd
                                    if not failed then
                                        buf.Add(Statement.Value(mkR sL sC line col, v))
                    elif isValueCharFast c then
                        let v = parseValue depth
                        skipSpaces ()
                        if not failed then
                            if isOperatorLookaheadAt i then
                                failed <- true
                            else
                                buf.Add(Statement.Value(mkR sL sC line col, v))
                    else
                        failed <- true

                if failed then
                    []
                else
                    let mutable acc = []
                    for k = buf.Count - 1 downto 0 do
                        acc <- buf.[k] :: acc
                    acc

            skipSpaces ()
            let stmts = if failed then [] else parseStatements false 0
            if failed || i <> len then
                ValueNone
            else
                ValueSome(struct (stmts, FParsec.Position(filename, int64 len, int64 line, int64 (col + 1))))

    let internal parseStringFParsec fileString filename =
        runParserOnString SharedParsers.all () filename fileString

    let parseEventFile filepath =
        let text = readScriptText filepath
        runParserOnString SharedParsers.alle () filepath text

    let private applyParser (parser: Parser<'Result, 'UserState>) (stream: CharStream<'UserState>) =
        let reply = parser stream

        if reply.Status = Ok then
            Success(reply.Result, stream.UserState, stream.Position)
        else
            let error = ParserError(stream.Position, stream.UserState, reply.Error)
            Failure(error.ToString(stream), error, stream.UserState)

    let parseString fileString filename =
        match tryParseStringFast fileString filename with
        | ValueSome(struct (stmts, endPos)) -> Success(stmts, (), endPos)
        | ValueNone -> parseStringFParsec fileString filename

    let parseFile (filepath: string) =
        let text = readScriptText filepath
        match tryParseStringFast text filepath with
        | ValueSome(struct (stmts, endPos)) -> Success(stmts, (), endPos)
        | ValueNone -> parseStringFParsec text filepath

    let getSuccess result =
        match result with
        | Success(s, _, _) -> s
        | _ -> ParsedFile []
