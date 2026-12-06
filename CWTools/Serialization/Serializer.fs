module CWTools.Serializer

open System.Collections.Concurrent
open System.Collections.Generic
open System.Text
open CWTools.Common
open System.IO
open System.Reflection
open CWTools.Games.Files
open CWTools.Games
open CWTools.Games.VIC3
open CWTools.Games.EU5
open MBrace.FsPickler
open CWTools.Process
open CWTools.Utilities.Position
open CWTools.Utilities
open CWTools.Games.EU4
open CWTools.Rules
open CWTools.Games.Compute
open System
open CWTools.Games.HOI4
open CWTools.Games.Stellaris
open CWTools.Games.CK2
open CWTools.Games.CK3
open CWTools.Games.VIC2
open CWTools.Games.Custom
open CWTools.Games.IR
open System.IO.Compression
open CWTools.CompressionOptions

let mkPickler (resolver: IPicklerResolver) =
    let arrayPickler = resolver.Resolve<Leaf array>()

    let writer (w: WriteState) (ns: Lazy<Leaf array>) =
        arrayPickler.Write w "value" (ns.Force())

    let reader (r: ReadState) =
        let v = arrayPickler.Read r "value" in Lazy<Leaf array>.CreateFromValue v

    Pickler.FromPrimitives(reader, writer)

let private mkConcurrentDictionaryPicklerWith<'a, 'b> (comparer: IEqualityComparer<'a> option) (resolver: IPicklerResolver) =
    let dictionaryPickler = resolver.Resolve<KeyValuePair<'a, 'b>[]>()

    let writer (w: WriteState) (dict: ConcurrentDictionary<'a, 'b>) =
        dictionaryPickler.Write w "value" (dict.ToArray())

    let reader (r: ReadState) =
        let v = dictionaryPickler.Read r "value"
        let concurrency = max 256 (Environment.ProcessorCount * 16)
        match comparer with
        | Some cmp -> new ConcurrentDictionary<'a, 'b>(concurrency, v, cmp)
        | None -> new ConcurrentDictionary<'a, 'b>(concurrency, v, EqualityComparer<'a>.Default)

    Pickler.FromPrimitives(reader, writer)

let mkConcurrentDictionaryPickler<'a, 'b> (resolver: IPicklerResolver) =
    mkConcurrentDictionaryPicklerWith<'a, 'b> None resolver

let registry = new CustomPicklerRegistry()
do registry.RegisterFactory mkPickler
do registry.RegisterFactory mkConcurrentDictionaryPickler<int, string>
do registry.RegisterFactory mkConcurrentDictionaryPickler<int, StringMetadata>
// Explicit StringComparer.Ordinal is required on .NET 10 so StringResourceManager
// can call GetAlternateLookup<ReadOnlySpan<char>>() after .cwb deserialization.
do registry.RegisterFactory (mkConcurrentDictionaryPicklerWith<string, StringTokens> (Some StringComparer.Ordinal))
registry.DeclareSerializable<FParsec.Position>()
#nowarn "8989"
let picklerCache = PicklerCache.FromCustomPicklerRegistry registry

let binarySerializer =
    FsPickler.CreateBinarySerializer(picklerResolver = picklerCache)

/// Binary schema version for `.cwb` (resource cache) and `.cwv` (metadata cache).
/// v3 introduces an 8-byte header (`CWB\0` / `CWV\0` + uint32 LE version) and upgrades
/// `Position.range` to a 128-bit (16-byte) struct with 31-bit FileIndex, 22-bit lines,
/// 21-bit columns, saturating clamp, and FileIndex-aware equality (INV-18 / INV-18b).
[<Literal>]
let currentCacheFormatVersion = 3

let private cwbMagic = [| 0x43uy; 0x57uy; 0x42uy; 0x00uy |] // ASCII "CWB\0"
let private cwvMagic = [| 0x43uy; 0x57uy; 0x56uy; 0x00uy |] // ASCII "CWV\0"

[<Literal>]
let private cacheHeaderLength = 8

let private wrapVersionedPayload (magic: byte array) (version: int) (payload: byte array) : byte array =
    let output = Array.zeroCreate<byte> (cacheHeaderLength + payload.Length)
    Buffer.BlockCopy(magic, 0, output, 0, 4)
    let v = uint32 version
    output.[4] <- byte (v &&& 0xFFu)
    output.[5] <- byte ((v >>> 8) &&& 0xFFu)
    output.[6] <- byte ((v >>> 16) &&& 0xFFu)
    output.[7] <- byte ((v >>> 24) &&& 0xFFu)
    Buffer.BlockCopy(payload, 0, output, cacheHeaderLength, payload.Length)
    output

let private validateVersionedHeader (magic: byte array) (expectedVersion: int) (kindLabel: string) (sourceName: string) (bytes: byte array) =
    let hasMagic =
        bytes.Length >= cacheHeaderLength
        && bytes.[0] = magic.[0]
        && bytes.[1] = magic.[1]
        && bytes.[2] = magic.[2]
        && bytes.[3] = magic.[3]

    if not hasMagic then
        raise (
            InvalidDataException(
                sprintf
                    "Incompatible legacy %s cache '%s': missing v%d binary header (upgraded 128-bit range with 31-bit FileIndex). Please rebuild the vanilla cache."
                    kindLabel
                    sourceName
                    expectedVersion
            )
        )

    let foundVersion =
        uint32 bytes.[4]
        ||| (uint32 bytes.[5] <<< 8)
        ||| (uint32 bytes.[6] <<< 16)
        ||| (uint32 bytes.[7] <<< 24)

    if foundVersion <> uint32 expectedVersion then
        raise (
            InvalidDataException(
                sprintf
                    "Incompatible %s cache '%s': found format v%u, expected v%d. Please rebuild the vanilla cache."
                    kindLabel
                    sourceName
                    foundVersion
                    expectedVersion
            )
        )

let internal serializeCachedResourceData (data: CachedResourceData) : byte array =
    binarySerializer.Pickle data
    |> wrapVersionedPayload cwbMagic currentCacheFormatVersion

let internal deserializeCachedResourceData (sourceName: string) (bytes: byte array) : CachedResourceData =
    validateVersionedHeader cwbMagic currentCacheFormatVersion ".cwb" sourceName bytes
    use ms = new MemoryStream(bytes, cacheHeaderLength, bytes.Length - cacheHeaderLength, false)
    binarySerializer.Deserialize<CachedResourceData>(ms)

let internal serializeCachedMetadata (data: CachedRuleMetadata) : byte array =
    binarySerializer.Pickle data
    |> wrapVersionedPayload cwvMagic currentCacheFormatVersion

let internal deserializeCachedMetadata (sourceName: string) (bytes: byte array) : CachedRuleMetadata =
    validateVersionedHeader cwvMagic currentCacheFormatVersion ".cwv" sourceName bytes
    use ms = new MemoryStream(bytes, cacheHeaderLength, bytes.Length - cacheHeaderLength, false)
    binarySerializer.Deserialize<CachedRuleMetadata>(ms)

let assemblyLocation = Path.GetDirectoryName(Assembly.GetEntryAssembly().Location)

let private cwdfMagic = [| 0x43uy; 0x57uy; 0x44uy; 0x46uy |] // ASCII "CWDF"

let compressAndWrite (input: byte array) (file: string) =
    use fileStream = File.Create(file)
    fileStream.Write(cwdfMagic, 0, cwdfMagic.Length)
    use deflateStream = new DeflateStream(fileStream, CompressionLevel.Fastest)
    deflateStream.Write(input, 0, input.Length)

let decompress (path: string) =
    let bytes = File.ReadAllBytes(path)
    if bytes.Length >= 4 && bytes.[0] = cwdfMagic.[0] && bytes.[1] = cwdfMagic.[1] && bytes.[2] = cwdfMagic.[2] && bytes.[3] = cwdfMagic.[3] then
        use inStream = new MemoryStream(bytes, 4, bytes.Length - 4)
        use deflateStream = new DeflateStream(inStream, CompressionMode.Decompress)
        use outStream = new MemoryStream()
        deflateStream.CopyTo(outStream)
        outStream.ToArray()
    elif bytes.Length >= 2 && bytes.[0] = 0x1fuy && bytes.[1] = 0x8buy then
        use inStream = new MemoryStream(bytes)
        use gzipStream = new GZipStream(inStream, CompressionMode.Decompress)
        use outStream = new MemoryStream()
        gzipStream.CopyTo(outStream)
        outStream.ToArray()
    elif bytes.Length >= 2 && bytes.[0] = 0x42uy && bytes.[1] = 0x5auy then // "BZ"
        use inStream = new MemoryStream(bytes)
        use outStream = new MemoryStream()
        ICSharpCode.SharpZipLib.BZip2.BZip2.Decompress(inStream, outStream, false)
        outStream.ToArray()
    else
        // Fallback to BZip2 for older untagged streams
        use inStream = new MemoryStream(bytes)
        use outStream = new MemoryStream()
        ICSharpCode.SharpZipLib.BZip2.BZip2.Decompress(inStream, outStream, false)
        outStream.ToArray()

let addDLCs dlcDir (workspaceDirectory: WorkspaceDirectory) =
    let dir = workspaceDirectory.path

    if Directory.Exists(dir) && Directory.Exists(Path.Combine(dir, dlcDir)) then
        let dlcs = Directory.EnumerateDirectories(Path.Combine(dir, dlcDir))

        let createZippedDirectory (dlcDir: string) =
            match
                Directory.EnumerateFiles dlcDir
                |> Seq.tryFind (fun f ->
                    Path.GetExtension(f.AsSpan()).Equals(".zip", StringComparison.OrdinalIgnoreCase))
            with
            | Some zip ->
                use file = File.OpenRead(zip)

                try
                    use zipFile = new ZipArchive(file, ZipArchiveMode.Read)

                    let files =
                        zipFile.Entries
                        |> Seq.map (fun e ->
                            struct (Path.Combine("uri:", zip, e.FullName.Replace('\\', '/')),
                                    let sr = new StreamReader(e.Open()) in sr.ReadToEnd()))
                        |> Array.ofSeq

                    Some(
                        ZD
                            { ZippedDirectory.name = Path.GetFileName zip
                              path = zip.Replace('\\', '/')
                              files = files }
                    )
                with _ ->
                    None
            | None ->
                Some(
                    WD
                        { WorkspaceDirectory.name = (Path.GetDirectoryName dlcDir)
                          path = dlcDir }
                )

        dlcs |> Seq.choose createZippedDirectory |> Array.ofSeq
    else
        [||]

type GameSerializationConfig<'T when 'T :> ComputedData> =
    { scriptFolders: string array
      gameName: string
      defaultFilename: string
      computeData: (unit -> InfoService option) -> FileManager -> ResourceManager<'T>
      supportsDLC: bool
      primaryEncoding: Encoding
      secondaryEncoding: Encoding
      encodingFlag: bool }

let serializeGame<'T when 'T :> ComputedData> (config: GameSerializationConfig<'T>) folder outputFileName compression =
    let folders =
        if config.supportsDLC then
            Array.concat
                [| [| (WD folder) |]
                   (addDLCs "dlc" folder)
                   (addDLCs "integrated_dlc" folder) |]
        else
            [| WD folder |]

    let fileManager =
        FileManager(folders, Some "", config.scriptFolders, config.gameName, config.primaryEncoding, [||], 2)

    let files = fileManager.AllFilesByPath()
    let computefun: unit -> InfoService option = (fun () -> (None))

    let resources = (config.computeData computefun fileManager).Api

    let entities =
        resources.UpdateFiles(files)
        |> List.choose (fun (r, e) ->
            e
            |> function
                | Some e2 -> Some(r, e2)
                | _ -> None)
        |> List.map (fun (r, (struct (e, _))) -> r, e)

    let files =
        resources.GetResources()
        |> List.choose (function
            | FileResource(_, r) -> Some(r.logicalpath, "")
            | FileWithContentResource(_, r) -> Some(r.logicalpath, r.filetext)
            | _ -> None)

    let data =
        { resources = entities
          fileIndexTable = fileIndexTable
          files = files
          stringResourceManager = StringResource.stringManager }

    let pickle = serializeCachedResourceData data
    let baseFilename = outputFileName |> Option.defaultValue config.defaultFilename
    let filename = baseFilename + (getExtension compression)
    compressAndWriteToFile compression pickle filename
    filename

let private mkSerializeGame<'T when 'T :> ComputedData>
    scriptFolders
    gameName
    defaultFilename
    compute
    computeUpdate
    rmPrimaryEncoding
    rmSecondaryEncoding
    supportsDLC
    encodingFlag
    folder
    outputFileName
    compression
    =
    let config =
        { scriptFolders = scriptFolders
          gameName = gameName
          defaultFilename = defaultFilename
          computeData =
            fun computefun _ ->
                ResourceManager<'T>(
                    compute computefun,
                    computeUpdate computefun,
                    rmPrimaryEncoding,
                    rmSecondaryEncoding,
                    encodingFlag
                )
          supportsDLC = supportsDLC
          primaryEncoding = Encoding.UTF8
          secondaryEncoding = Encoding.GetEncoding(1252)
          encodingFlag = encodingFlag }

    serializeGame config folder outputFileName compression

let serializeSTL folder outputFileName compression =
    mkSerializeGame<STLComputedData> STLConstants.scriptFolders "stellaris" "stl.cwb" STL.computeSTLData STL.computeSTLDataUpdate Encoding.UTF8 (Encoding.GetEncoding(1252)) false true folder outputFileName compression

let serializeEU4 folder outputFileName compression =
    mkSerializeGame<EU4ComputedData> EU4Constants.scriptFolders "europa universalis iv" "eu4.cwb" EU4.computeEU4Data EU4.computeEU4DataUpdate (Encoding.GetEncoding(1252)) Encoding.UTF8 true false folder outputFileName compression

let serializeHOI4 folder outputFileName compression =
    mkSerializeGame<HOI4ComputedData> HOI4Constants.scriptFolders "hearts of iron iv" "hoi4.cwb" computeHOI4Data computeHOI4DataUpdate Encoding.UTF8 (Encoding.GetEncoding(1252)) true false folder outputFileName compression

let serializeCK2 folder outputFileName compression =
    mkSerializeGame<CK2ComputedData> CK2Constants.scriptFolders "crusader kings ii" "ck2.cwb" computeCK2Data computeCK2DataUpdate Encoding.UTF8 (Encoding.GetEncoding(1252)) false false folder outputFileName compression

let serializeIR folder outputFileName compression =
    mkSerializeGame<IRComputedData> IRConstants.scriptFolders "imperator" "ir.cwb" Compute.Jomini.computeJominiData Compute.Jomini.computeJominiDataUpdate Encoding.UTF8 (Encoding.GetEncoding(1252)) false false folder outputFileName compression

let serializeCK3 folder outputFileName compression =
    mkSerializeGame<CK3ComputedData> CK3Constants.scriptFolders "crusader kings iii" "ck3.cwb" Compute.Jomini.computeJominiData Compute.Jomini.computeJominiDataUpdate Encoding.UTF8 (Encoding.GetEncoding(1252)) false false folder outputFileName compression

let serializeVIC3 folder outputFileName compression =
    mkSerializeGame<VIC3ComputedData> VIC3Constants.scriptFolders "victoria 3" "vic3.cwb" Compute.Jomini.computeJominiData Compute.Jomini.computeJominiDataUpdate Encoding.UTF8 (Encoding.GetEncoding(1252)) false false folder outputFileName compression

let serializeVIC2 folder outputFileName compression =
    mkSerializeGame<VIC2ComputedData> VIC2Constants.scriptFolders "victoria 2" "vic2.cwb" computeVIC2Data computeVIC2DataUpdate Encoding.UTF8 (Encoding.GetEncoding(1252)) false false folder outputFileName compression

let serializeEU5 folder outputFileName compression =
    mkSerializeGame<EU5ComputedData> EU5Constants.scriptFolders "Europa Universalis V" "eu5.cwb" Compute.Jomini.computeJominiData Compute.Jomini.computeJominiDataUpdate Encoding.UTF8 (Encoding.GetEncoding(1252)) false false folder outputFileName compression

let deserialize path =
    match File.Exists path, Path.GetExtension path with
    | true, ".bz2" ->
        let cacheFile = decompress path
        let cached = deserializeCachedResourceData path cacheFile
        fileIndexTable <- cached.fileIndexTable
        StringResource.stringManager <- cached.stringResourceManager
        cached.resources, cached.files
    | true, _ ->
        let cacheFile = File.ReadAllBytes(path)
        let cached = deserializeCachedResourceData path cacheFile
        fileIndexTable <- cached.fileIndexTable
        StringResource.stringManager <- cached.stringResourceManager
        cached.resources, cached.files
    | false, _ -> failwithf "Cache file %s was specified but does not exist" path

let deserializeMetadata path =
    let metadata =
        match File.Exists path, Path.GetExtension path with
        | true, ".bz2" ->
            let cacheFile = decompress path
            deserializeCachedMetadata path cacheFile
        | true, _ ->
            let cacheFile = File.ReadAllBytes(path)
            deserializeCachedMetadata path cacheFile
        | false, _ -> failwithf "Cache file %s was specified but does not exist" path

    { metadata with
        varDefs =
            metadata.varDefs
            |> Map.map (fun _ v -> v |> Array.map (fun (s, _) -> (s, range.Zero)))
        typeDefs =
            metadata.typeDefs
            |> Map.map (fun _ v ->
                v
                |> Array.map (fun t ->
                    { t with
                        range = range.Zero
                        validate = false })) }

let loadGame<'T when 'T :> ComputedData>
    (dir: string, scope: FilesScope, modFilter: string, config, game: Game, embedded: EmbeddedSetupSettings, langSetting) =
    let langs =
        match langSetting, game with
        | Some ls, _ -> ls
        | _, Game.STL -> LangHelpers.allSTLLangs
        | _, Game.EU4 -> LangHelpers.allEU4Langs
        | _, Game.EU5 -> LangHelpers.allEU5Langs
        | _, Game.HOI4 -> LangHelpers.allHOI4Langs
        | _, Game.IR -> LangHelpers.allIRLangs
        | _, Game.VIC2 -> LangHelpers.allVIC2Langs
        | _, Game.VIC3 -> LangHelpers.allVIC3Langs
        | _, Game.CK2 -> LangHelpers.allCK2Langs
        | _, Game.CK3 -> LangHelpers.allCK3Langs
        | _, Game.Custom -> LangHelpers.allCustomLangs
        | _ -> failwith "No languages specified"

    let folders =
        Array.concat
            [| [| WD { path = dir; name = "game" } |]
               addDLCs "dlc" { path = dir; name = "game" }
               addDLCs "integrated_dlc" { path = dir; name = "game" } |]

    let STLoptions: StellarisSettings =
        { rootDirectories = folders
          modFilter = Some modFilter
          validation =
            { validateVanilla = scope = FilesScope.All || scope = FilesScope.Vanilla
              experimental = true
              langs = langs }
          rules =
            Some
                { ruleFiles = config
                  validateRules = true
                  debugRulesOnly = true
                  debugMode = false }
          embedded = embedded
          scriptFolders = None
          excludeGlobPatterns = None
          maxFileSize = None
          debugSettings = DebugSettings.Default
          vanillaPath = None }

    let HOI4options: HOI4Settings =
        { rootDirectories = folders
          modFilter = Some modFilter
          validation =
            { validateVanilla = scope = FilesScope.All || scope = FilesScope.Vanilla
              experimental = true
              langs = langs }
          rules =
            Some
                { ruleFiles = config
                  validateRules = true
                  debugRulesOnly = true
                  debugMode = false }
          embedded = embedded
          scriptFolders = None
          excludeGlobPatterns = None
          maxFileSize = Some 8
          debugSettings = DebugSettings.Default
          vanillaPath = None }

    let EU4options: EU4Settings =
        { rootDirectories = folders
          modFilter = Some modFilter
          validation =
            { validateVanilla = scope = FilesScope.All || scope = FilesScope.Vanilla
              experimental = true
              langs = langs }
          rules =
            Some
                { ruleFiles = config
                  validateRules = true
                  debugRulesOnly = true
                  debugMode = false }
          embedded = embedded
          scriptFolders = None
          excludeGlobPatterns = None
          maxFileSize = Some 8
          debugSettings = DebugSettings.Default
          vanillaPath = None }

    let CK2options: CK2Settings =
        { rootDirectories = folders
          modFilter = Some modFilter
          validation =
            { validateVanilla = scope = FilesScope.All || scope = FilesScope.Vanilla
              experimental = true
              langs = langs }
          rules =
            Some
                { ruleFiles = config
                  validateRules = true
                  debugRulesOnly = true
                  debugMode = false }
          embedded = embedded
          scriptFolders = None
          excludeGlobPatterns = None
          maxFileSize = Some 8
          debugSettings = DebugSettings.Default
          vanillaPath = None }

    let VIC2options: VIC2Settings =
        { rootDirectories = folders
          modFilter = Some modFilter
          validation =
            { validateVanilla = scope = FilesScope.All || scope = FilesScope.Vanilla
              experimental = true
              langs = langs }
          rules =
            Some
                { ruleFiles = config
                  validateRules = true
                  debugRulesOnly = true
                  debugMode = false }
          embedded = embedded
          scriptFolders = None
          excludeGlobPatterns = None
          maxFileSize = Some 8
          debugSettings = DebugSettings.Default
          vanillaPath = None }

    let Customoptions: CustomSettings =
        { rootDirectories = folders
          modFilter = Some modFilter
          validation =
            { validateVanilla = scope = FilesScope.All || scope = FilesScope.Vanilla
              experimental = true
              langs = langs }
          rules =
            Some
                { ruleFiles = config
                  validateRules = true
                  debugRulesOnly = true
                  debugMode = false }
          embedded = embedded
          scriptFolders = None
          excludeGlobPatterns = None
          maxFileSize = Some 8
          debugSettings = DebugSettings.Default
          vanillaPath = None }

    let IRoptions: IRSettings =
        { rootDirectories = folders
          modFilter = Some modFilter
          validation =
            { validateVanilla = scope = FilesScope.All || scope = FilesScope.Vanilla
              experimental = true
              langs = langs }
          rules =
            Some
                { ruleFiles = config
                  validateRules = true
                  debugRulesOnly = true
                  debugMode = false }
          embedded = embedded
          scriptFolders = None
          excludeGlobPatterns = None
          maxFileSize = Some 8
          debugSettings = DebugSettings.Default
          vanillaPath = None }

    let CK3options: CK3Settings =
        { rootDirectories = folders
          modFilter = Some modFilter
          validation =
            { validateVanilla = scope = FilesScope.All || scope = FilesScope.Vanilla
              experimental = true
              langs = langs }
          rules =
            Some
                { ruleFiles = config
                  validateRules = true
                  debugRulesOnly = true
                  debugMode = false }
          embedded = embedded
          scriptFolders = None
          excludeGlobPatterns = None
          maxFileSize = Some 8
          debugSettings = DebugSettings.Default
          vanillaPath = None }

    let VIC3options: VIC3Settings =
        { rootDirectories = folders
          modFilter = Some modFilter
          validation =
            { validateVanilla = scope = FilesScope.All || scope = FilesScope.Vanilla
              experimental = true
              langs = langs }
          rules =
            Some
                { ruleFiles = config
                  validateRules = true
                  debugRulesOnly = true
                  debugMode = false }
          embedded = embedded
          scriptFolders = None
          excludeGlobPatterns = None
          maxFileSize = Some 8
          debugSettings = DebugSettings.Default
          vanillaPath = None }

    let EU5options: EU5Settings =
        { rootDirectories = folders
          modFilter = Some modFilter
          validation =
            { validateVanilla = scope = FilesScope.All || scope = FilesScope.Vanilla
              experimental = true
              langs = langs }
          rules =
            Some
                { ruleFiles = config
                  validateRules = true
                  debugRulesOnly = true
                  debugMode = false }
          embedded = embedded
          scriptFolders = None
          excludeGlobPatterns = None
          maxFileSize = Some 8
          debugSettings = DebugSettings.Default
          vanillaPath = None }

    let game: IGame =
        match game with
        | Game.HOI4 -> HOI4Game(HOI4options) :> IGame
        | Game.STL -> new STLGame(STLoptions) :> IGame
        | Game.EU4 -> EU4Game(EU4options) :> IGame
        | Game.EU5 -> EU5Game(EU5options) :> IGame
        | Game.CK2 -> CK2Game(CK2options) :> IGame
        | Game.VIC2 -> VIC2Game(VIC2options) :> IGame
        | Game.IR -> IRGame(IRoptions) :> IGame
        | Game.CK3 -> CK3Game(CK3options) :> IGame
        | Game.VIC3 -> VIC3Game(VIC3options) :> IGame
        | Game.Custom -> CustomGame(Customoptions, "") :> IGame
        | _ -> failwith "Unknown game"

    game

let serializeMetadata (dir: string, scope: FilesScope, modFilter: string, config, game: Game, outputFileName) =
    let gameObj =
        loadGame (dir, scope, modFilter, config, game, FromConfig([], []), None)

    let data = gameObj.GetEmbeddedMetadata()

    let fileListFiles =
        match File.Exists(Path.Combine(dir, "cwtools-files.csv")) with
        | true -> File.ReadAllLines(Path.Combine(dir, "cwtools-files.csv")) |> Set.ofArray
        | false -> Set.empty

    let data =
        { data with
            files = Set.union data.files fileListFiles }

    let pickle = serializeCachedMetadata data

    let filename =
        match outputFileName with
        | Some name -> name
        | None ->
            let gameName =
                game
                |> function
                    | Game.CK2 -> "ck2"
                    | Game.HOI4 -> "hoi4"
                    | Game.EU4 -> "eu4"
                    | Game.EU5 -> "eu5"
                    | Game.STL -> "stl"
                    | Game.VIC2 -> "vic2"
                    | Game.IR -> "ir"
                    | Game.CK3 -> "ck3"
                    | Game.Custom -> "custom"
                    | Game.VIC3 -> "vic3"
                    | _ -> failwith "Unknown game"

            sprintf "%s.cwv.bz2" gameName

    compressAndWrite pickle (filename)
    eprintfn "Metadata cache file created at %s, relative to CWD" filename


