namespace CWTools.Localisation

open System.Linq
open CWTools.Common
open CWTools.Utilities.Position
open System.Collections.Generic
open System.IO
open CWTools.Utilities.Utils

module YAMLLocalisationParser =
    open FParsec

    type LocFile =
        { key: string
          entries: IReadOnlyCollection<Entry> }

    let inline isLocValueChar (c: char) =
        c <> '\r' && c <> '\n'

    let key = many1Satisfy ((=) ':' >> not) .>> skipChar ':' .>> spaces <?> "key"

    let private desc =
        many1Satisfy isLocValueChar .>>. getPosition .>> restOfLine false <?> "desc"

    let value = many1Satisfy isDigit .>> spaces <?> "version"

    let getRange (start: Position) (endp: Position) =
        mkRange start.StreamName (mkPos (int start.Line) (int start.Column)) (mkPos (int endp.Line) (int endp.Column))

    let entry =
        pipe5 getPosition key (opt value) desc (getPosition .>> spaces) (fun s k v (validDesc, endofValid) e ->
            let errorRange =
                if endofValid <> e then
                    Some(getRange endofValid e)
                else
                    None

            { key = k
              value = v
              desc = validDesc
              position = getRange s e
              errorRange = errorRange })
        <?> "entry"

    let comment = skipChar '#' >>. skipRestOfLine true .>> spaces <?> "comment"

    let private manyOption p =
        // FParsec's Inline.Many only works when the compiler inlines the call;
        // in FSI / dynamic contexts it throws "Dynamic invocation of Many is
        // not supported". Use the regular combinator with equivalent semantics.
        many p |>> fun (values: ValueOption<'a> list) ->
            let list = LinkedList<'a>()

            for value in values do
                if value.IsSome then
                    list.AddLast(value.Value) |> ignore

            list

    let private optBom = optional (skipChar '\uFEFF')

    let emptyFile =
        optBom
        >>. spaces
        >>. skipMany (attempt comment)
        >>. eof
        >>% { key = ""; entries = LinkedList<Entry>() }

    let nonEmptyFile =
        optBom
        >>. spaces
        >>. skipMany (attempt comment)
        >>. pipe2 key (manyOption ((attempt comment >>% ValueNone) <|> (entry |>> ValueSome)) .>> eof) (fun k es ->
            { key = k; entries = es })

    let file =
        (attempt emptyFile) <|> nonEmptyFile <?> "file"

    let private parseLocTextFast (text: string) (name: string) : ParserResult<LocFile, unit> =
        let len = text.Length
        let mutable i = 0
        let mutable line = 1L
        let mutable col = 1L

        if len > 0 && text.[0] = '\uFEFF' then
            i <- 1
            col <- 2L

        let skipWs () =
            let mutable cont = true
            while cont && i < len do
                let c = text.[i]
                if c = ' ' || c = '\t' then
                    i <- i + 1
                    col <- col + 1L
                elif c = '\n' then
                    i <- i + 1
                    line <- line + 1L
                    col <- 1L
                elif c = '\r' then
                    i <- i + 1
                    if i < len && text.[i] = '\n' then
                        i <- i + 1
                    line <- line + 1L
                    col <- 1L
                else
                    cont <- false

        let skipComment () =
            i <- i + 1
            col <- col + 1L
            let mutable cont = true
            while cont && i < len do
                let c = text.[i]
                if c = '\n' then
                    i <- i + 1
                    line <- line + 1L
                    col <- 1L
                    cont <- false
                elif c = '\r' then
                    i <- i + 1
                    if i < len && text.[i] = '\n' then
                        i <- i + 1
                    line <- line + 1L
                    col <- 1L
                    cont <- false
                else
                    i <- i + 1
                    col <- col + 1L
            skipWs ()

        let readKey () =
            let start = i
            let mutable cont = true
            while cont && i < len do
                let c = text.[i]
                if c = ':' then
                    cont <- false
                elif c = '\n' then
                    i <- i + 1
                    line <- line + 1L
                    col <- 1L
                elif c = '\r' then
                    // FParsec normalizes CRLF inside multi-line keys; fall back on that rare case.
                    i <- start
                    cont <- false
                else
                    i <- i + 1
                    col <- col + 1L
            if i = start || i >= len || text.[i] <> ':' then
                null
            else
                let k = text.Substring(start, i - start)
                i <- i + 1
                col <- col + 1L
                skipWs ()
                k

        skipWs ()
        while i < len && text.[i] = '#' do
            skipComment ()

        if i >= len then
            Success({ key = ""; entries = ResizeArray<Entry>(0) }, (), Position(name, int64 i, line, col))
        else
            let headerKey = readKey ()
            if isNull headerKey then
                runParserOnString file () name text
            else
                let entries = ResizeArray<Entry>(max 8 (len / 48))
                let mutable failed = false
                let mutable cachedFileIdx = -1

                while not failed && i < len do
                    if text.[i] = '#' then
                        skipComment ()
                    else
                        let sLine = int line
                        let sCol = int col
                        let entryKey = readKey ()
                        if isNull entryKey then
                            failed <- true
                        else
                            let vStart = i
                            while i < len && text.[i] >= '0' && text.[i] <= '9' do
                                i <- i + 1
                                col <- col + 1L
                            let ver =
                                if i > vStart then
                                    let opt =
                                        if i - vStart = 1 then
                                            match text.[vStart] with
                                            | '0' -> Some "0"
                                            | '1' -> Some "1"
                                            | '2' -> Some "2"
                                            | '3' -> Some "3"
                                            | '4' -> Some "4"
                                            | '5' -> Some "5"
                                            | '6' -> Some "6"
                                            | '7' -> Some "7"
                                            | '8' -> Some "8"
                                            | '9' -> Some "9"
                                            | _ -> Some(text.Substring(vStart, 1))
                                        else
                                            Some(text.Substring(vStart, i - vStart))
                                    skipWs ()
                                    opt
                                else
                                    None
                            let dStart = i
                            while i < len && text.[i] <> '\r' && text.[i] <> '\n' do
                                i <- i + 1
                                col <- col + 1L
                            if i = dStart then
                                failed <- true
                            else
                                let validDesc = text.Substring(dStart, i - dStart)
                                let eLine = int line
                                let eCol = int col
                                skipWs ()
                                let pos =
                                    if cachedFileIdx < 0 then
                                        let r = mkRange name (mkPos sLine sCol) (mkPos eLine eCol)
                                        cachedFileIdx <- r.FileIndex
                                        r
                                    else
                                        mkFileIndexRange cachedFileIdx (mkPos sLine sCol) (mkPos eLine eCol)
                                entries.Add(
                                    { key = entryKey
                                      value = ver
                                      desc = validDesc
                                      position = pos
                                      errorRange = None }
                                )

                if failed then
                    runParserOnString file () name text
                else
                    Success({ key = headerKey; entries = entries }, (), Position(name, int64 i, line, col))

    let parseLocFile filepath =
        let text = File.ReadAllText(filepath, System.Text.Encoding.UTF8)
        parseLocTextFast text filepath

    let parseLocText text name = parseLocTextFast text name

    type YAMLLocalisationService<'L>(files: (string * string) list, keyToLanguage, gameLang) =
        let mutable results: Results =
            upcast new Dictionary<string, bool * int * string * Position option>()

        let resizeArray = ResizeArray<struct (Entry * Lang)>(8)

        let addFile (fileName: string) (text: string) : bool * int * string * Position option =
            match parseLocText text fileName with
            | Success({ key = key; entries = entries }, _, _) ->
                match keyToLanguage key with
                | Some l ->
                    resizeArray.EnsureCapacity(resizeArray.Count + entries.Count) |> ignore
                    resizeArray.AddRange(entries.Select(fun e -> struct (e, gameLang l)))
                    (true, entries.Count, "", None)
                | None -> (true, entries.Count, "", None)
            | Failure(msg, p, _) -> (false, 0, msg, Some p.Position)

        let addFiles (x: (string * string) list) =
            List.map (fun (f, t) -> (f, addFile f t)) x

        let getRecordsByLanguage (lang: Lang) =
            resizeArray
            |> Seq.choose (function
                | struct (r, l) when l = lang -> Some r
                | _ -> None)

        let valueMap lang =
            getRecordsByLanguage lang |> Seq.map (fun r -> (r.key, r)) |> Map.ofSeq

        let values l =
            getRecordsByLanguage l |> Seq.map (fun r -> (r.key, r.desc)) |> dict

        let getDesc l x =
            // Scan in reverse so duplicate keys follow last-wins, matching `values` and `valueMap`.
            let mutable idx = resizeArray.Count - 1
            let mutable found: string | null = null
            while isNull found && idx >= 0 do
                let struct (r, rl) = resizeArray.[idx]
                if rl = l && r.key = x then
                    found <- r.desc
                idx <- idx - 1
            if isNull found then x else found

        let getEntries lang = getRecordsByLanguage lang

        let getKeys l = getRecordsByLanguage l |> Seq.map _.key

        do results <- addFiles files |> dict

        new(localisationSettings: LocalisationSettings<'L>) =
            log (sprintf "Loading %s localisation in %s" localisationSettings.gameName localisationSettings.folder)

            match Directory.Exists(localisationSettings.folder) with
            | true ->
                // 递归扫描全部子目录并仅读取 `.yml`；常规文件排在 `replace/` 之前，保证 replace 后写覆盖生效
                let actualFiles =
                    Directory.EnumerateFiles(localisationSettings.folder, "*.yml", SearchOption.AllDirectories)
                    |> Seq.sortBy (fun f ->
                        let normalized = f.Replace('\\', '/').ToLowerInvariant()
                        let isReplace = if normalized.Contains("/replace/") then 1 else 0
                        isReplace, normalized)
                    |> Seq.map (fun f -> f, File.ReadAllText(f, System.Text.Encoding.UTF8))
                    |> List.ofSeq

                YAMLLocalisationService(
                    actualFiles,
                    localisationSettings.keyToLanguage,
                    localisationSettings.gameToLang
                )
            | false ->
                log (sprintf "%s not found" localisationSettings.folder)
                YAMLLocalisationService([], localisationSettings.keyToLanguage, localisationSettings.gameToLang)

        member _.Api lang =
            { new ILocalisationAPI with
                member _.Results = results
                member _.Values = values lang
                member _.GetKeys = getKeys lang |> Array.ofSeq
                member _.GetDesc x = getDesc lang x
                member _.GetLang = lang
                member _.ValueMap = valueMap lang
                member _.GetEntries = getEntries lang }

        interface ILocalisationAPICreator with
            member this.Api l = this.Api l


    let createLocalisationService (keyToLanguage: string -> 'Lang option) (gameToLang: 'Lang -> Lang) (files: (string * string) list) =
        YAMLLocalisationService(files, keyToLanguage, gameToLang)

    let createLocalisationServiceFromFolder (gameName: string) (keyToLanguage: string -> 'Lang option) (gameToLang: 'Lang -> Lang) (folder: string) =
        YAMLLocalisationService
            { folder = folder
              gameName = gameName
              keyToLanguage = keyToLanguage
              gameToLang = gameToLang }


module EU4 =
    open YAMLLocalisationParser

    let private keyToLanguage =
        function
        | "l_english" -> Some EU4Lang.English
        | "l_french" -> Some EU4Lang.French
        | "l_spanish" -> Some EU4Lang.Spanish
        | "l_german" -> Some EU4Lang.German
        | _ -> None

    let EU4LocalisationService files = createLocalisationService keyToLanguage EU4 files
    let EU4LocalisationServiceFromFolder folder = createLocalisationServiceFromFolder "Europa Universalis IV" keyToLanguage EU4 folder

module HOI4 =
    open YAMLLocalisationParser

    let private keyToLanguage =
        function
        | "l_english" -> Some HOI4Lang.English
        | "l_french" -> Some HOI4Lang.French
        | "l_spanish" -> Some HOI4Lang.Spanish
        | "l_german" -> Some HOI4Lang.German
        | "l_russian" -> Some HOI4Lang.Russian
        | "l_polish" -> Some HOI4Lang.Polish
        | "l_braz_por" -> Some HOI4Lang.Braz_Por
        | "l_simp_chinese" -> Some HOI4Lang.Chinese
        | "l_japanese" -> Some HOI4Lang.Japanese
        | _ -> None

    let HOI4LocalisationService files = createLocalisationService keyToLanguage HOI4 files
    let HOI4LocalisationServiceFromFolder folder = createLocalisationServiceFromFolder "Hearts of Iron IV" keyToLanguage HOI4 folder

module STL =
    open YAMLLocalisationParser

    let private keyToLanguage =
        function
        | "l_english" -> Some STLLang.English
        | "l_french" -> Some STLLang.French
        | "l_spanish" -> Some STLLang.Spanish
        | "l_german" -> Some STLLang.German
        | "l_russian" -> Some STLLang.Russian
        | "l_polish" -> Some STLLang.Polish
        | "l_braz_por" -> Some STLLang.Braz_Por
        | "l_simp_chinese" -> Some STLLang.Chinese
        | "l_japanese" -> Some STLLang.Japanese
        | "l_korean" -> Some STLLang.Korean
        | _ -> None

    let STLLocalisationService files = createLocalisationService keyToLanguage STL files
    let STLLocalisationServiceFromFolder folder = createLocalisationServiceFromFolder "Stellaris" keyToLanguage STL folder

module IR =
    open YAMLLocalisationParser

    let private keyToLanguage =
        function
        | "l_english" -> Some IRLang.English
        | "l_french" -> Some IRLang.French
        | "l_german" -> Some IRLang.German
        | "l_spanish" -> Some IRLang.Spanish
        | "l_simp_chinese" -> Some IRLang.Chinese
        | "l_russian" -> Some IRLang.Russian
        | _ -> None

    let IRLocalisationService files = createLocalisationService keyToLanguage IR files
    let IRLocalisationServiceFromFolder folder = createLocalisationServiceFromFolder "Imperator" keyToLanguage IR folder

module Custom =
    open YAMLLocalisationParser

    let private keyToLanguage =
        function
        | "l_english" -> Some CustomLang.English
        | "l_french" -> Some CustomLang.French
        | "l_german" -> Some CustomLang.German
        | "l_spanish" -> Some CustomLang.Spanish
        | "l_simp_chinese" -> Some CustomLang.Chinese
        | "l_russian" -> Some CustomLang.Russian
        | "l_polish" -> Some CustomLang.Polish
        | "l_braz_por" -> Some CustomLang.Braz_Por
        | "l_default" -> Some CustomLang.Default
        | _ -> None

    let CustomLocalisationService files = createLocalisationService keyToLanguage Custom files
    let CustomLocalisationServiceFromFolder folder = createLocalisationServiceFromFolder "Custom" keyToLanguage Custom folder

module CK3 =
    open YAMLLocalisationParser

    let private keyToLanguage =
        function
        | "l_english" -> Some CK3Lang.English
        | "l_french" -> Some CK3Lang.French
        | "l_german" -> Some CK3Lang.German
        | "l_spanish" -> Some CK3Lang.Spanish
        | "l_simp_chinese" -> Some CK3Lang.Chinese
        | "l_russian" -> Some CK3Lang.Russian
        | "l_korean" -> Some CK3Lang.Korean
        | _ -> None

    let CK3LocalisationService files = createLocalisationService keyToLanguage CK3 files
    let CK3LocalisationServiceFromFolder folder = createLocalisationServiceFromFolder "CK3" keyToLanguage CK3 folder

module VIC3 =
    open YAMLLocalisationParser

    let private keyToLanguage =
        function
        | "l_english" -> Some VIC3Lang.English
        | "l_french" -> Some VIC3Lang.French
        | "l_german" -> Some VIC3Lang.German
        | "l_spanish" -> Some VIC3Lang.Spanish
        | "l_simp_chinese" -> Some VIC3Lang.Chinese
        | "l_russian" -> Some VIC3Lang.Russian
        | "l_korean" -> Some VIC3Lang.Korean
        | "l_japanese" -> Some VIC3Lang.Japanese
        | "l_braz_por" -> Some VIC3Lang.Braz_Por
        | "l_polish" -> Some VIC3Lang.Polish
        | "l_turkish" -> Some VIC3Lang.Turkish
        | _ -> None

    let VIC3LocalisationService files = createLocalisationService keyToLanguage VIC3 files
    let VIC3LocalisationServiceFromFolder folder = createLocalisationServiceFromFolder "VIC3" keyToLanguage VIC3 folder

module EU5 =
    open YAMLLocalisationParser

    let private keyToLanguage =
        function
        | "l_english" -> Some EU5Lang.English
        | "l_french" -> Some EU5Lang.French
        | "l_german" -> Some EU5Lang.German
        | "l_spanish" -> Some EU5Lang.Spanish
        | "l_simp_chinese" -> Some EU5Lang.Chinese
        | "l_russian" -> Some EU5Lang.Russian
        | "l_korean" -> Some EU5Lang.Korean
        | "l_japanese" -> Some EU5Lang.Japanese
        | "l_braz_por" -> Some EU5Lang.Braz_Por
        | "l_polish" -> Some EU5Lang.Polish
        | "l_turkish" -> Some EU5Lang.Turkish
        | _ -> None

    let EU5LocalisationService files = createLocalisationService keyToLanguage EU5 files
    let EU5LocalisationServiceFromFolder folder = createLocalisationServiceFromFolder "EU5" keyToLanguage EU5 folder
