namespace CWTools.Validation.Stellaris

open CWTools.Validation
open CWTools.Validation.ValidationCore
open CWTools.Common
open System
open System.IO
open CWTools.Utilities.Position

module STLLocalisationString =

    let private tryReadStrictUtf8AfterBom (fs: FileStream) =
        let strictUtf8 = System.Text.UTF8Encoding(false, true)
        try
            use reader = new StreamReader(fs, strictUtf8, detectEncodingFromByteOrderMarks = false, bufferSize = 4096, leaveOpen = true)
            let buffer = Array.zeroCreate<char> 4096
            while reader.Read(buffer, 0, buffer.Length) > 0 do ()
            true
        with :? System.Text.DecoderFallbackException ->
            false

    let checkFileEncoding (file: string) =
        use fs = new FileStream(file, FileMode.Open, FileAccess.Read, FileShare.ReadWrite) in
        let bits = Array.zeroCreate 3
        let read = fs.Read(bits, 0, 3)
        // UTF-8 BOM 为 0xEF,0xBB,0xBF；且正文也必须是合法 UTF-8，否则报编码错误（1 基行号）
        let hasBom = read = 3 && bits.[0] = byte 0xEF && bits.[1] = byte 0xBB && bits.[2] = byte 0xBF
        if hasBom && tryReadStrictUtf8AfterBom fs then
            OK
        else
            let pos = rangeN file 1
            Invalid(Guid.NewGuid(), [ invManual ErrorCodes.WrongEncoding pos "" None ])

    let checkLocFileName (file: string) =
        let filename = Path.GetFileNameWithoutExtension file
        let fullFileName = Path.GetFileName file

        if fullFileName.Equals("languages.yml", StringComparison.OrdinalIgnoreCase) || filename.Equals("languages", StringComparison.OrdinalIgnoreCase) then
            OK
        else
            let nonCommentLines =
                File.ReadLines(file)
                |> Seq.filter (fun l ->
                    let t = l.Trim()
                    t.Length > 0 && not (t.StartsWith("#")))
                |> Seq.toList

            if nonCommentLines.IsEmpty then
                OK
            else
                // 剥离行内注释与冒号，只取语言头键名本身
                let fileHeader =
                    nonCommentLines
                    |> List.tryHead
                    |> Option.map (fun h ->
                        let noComment =
                            let hash = h.IndexOf('#')
                            if hash >= 0 then h.Substring(0, hash) else h
                        let colon = noComment.IndexOf(':')
                        let key = if colon >= 0 then noComment.Substring(0, colon) else noComment
                        key.Trim().TrimStart('\uFEFF'))

                let langSuffixes =
                    [ "l_simp_chinese", STLLang.Chinese
                      "l_braz_por", STLLang.Braz_Por
                      "l_english", STLLang.English
                      "l_french", STLLang.French
                      "l_spanish", STLLang.Spanish
                      "l_german", STLLang.German
                      "l_russian", STLLang.Russian
                      "l_polish", STLLang.Polish
                      "l_japanese", STLLang.Japanese
                      "l_korean", STLLang.Korean
                      "l_default", STLLang.Default ]

                let headerToLanguage (header: string) =
                    langSuffixes
                    |> List.tryPick (fun (tag, lang) ->
                        if header.Equals(tag, StringComparison.OrdinalIgnoreCase) then Some lang else None)

                // 文件名必须按后缀匹配，防止 `my_l_english_patch_l_simp_chinese.yml` 先命中子串误报不匹配
                let fileNameToLanguage (name: string) =
                    langSuffixes
                    |> List.tryPick (fun (tag, lang) ->
                        if name.EndsWith(tag, StringComparison.OrdinalIgnoreCase) then Some lang else None)

                match fileNameToLanguage filename, Option.bind headerToLanguage fileHeader with
                | _, Some STLLang.Default -> OK
                | _, None ->
                    Invalid(Guid.NewGuid(), [ invManual ErrorCodes.MissingLocFileLangHeader (rangeN file 1) "" None ])
                | None, _ -> Invalid(Guid.NewGuid(), [ invManual ErrorCodes.MissingLocFileLang (rangeN file 1) "" None ])
                | Some l1, Some l2 when l1 = l2 -> OK
                | Some l1, Some l2 ->
                    Invalid(Guid.NewGuid(), [ invManual (ErrorCodes.LocFileLangMismatch l1 l2) (rangeN file 1) "" None ])



    let validateLocalisationFiles (locFiles: string list) =
        locFiles <&!&> (checkLocFileName <&> checkFileEncoding)
