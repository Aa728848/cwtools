# Architecture

[English](#english) | [中文](#中文)

<a id="english"></a>
## English

### Repository boundary

`cwtools` is a standalone .NET 10 F# library and command-line tool. It owns Paradox script parsing, processing, CWT rule interpretation, game models, validation, localisation, Shader semantics, serialization, and the `CWToolsCLI` executable. It has no dependency on VS Code, a language server, MCP, or DeepSeek Harness.

Downstream repositories consume it in one direction: `cwtools-vscode` references `CWTools/CWTools.fsproj` from its server project and invokes `CWToolsCLI` from its rules-sync tooling; the extension adds LSP, watchers, Webviews, and editor integration. Stellaris `.cwt` rules are data from the separate `cwtools-stellaris-config` repository and are passed through settings or `--rulespath`, never embedded in the library. `CWToolsTests/testfiles/stellarisconfig` is the frozen offline test baseline; set `CWTEST_STELLARIS_CONFIG` to a rules checkout root (the directory that contains `config/`) to test live rules.

### Projects

| Project | Role |
| --- | --- |
| `CWTools/` | Core library: parser, process, CWT rules, game model, validation, localisation, Shader analysis, serialization. |
| `Shared/` | Small netstandard2.0 DTO layer shared with C# helpers and consumers. |
| `CSharpHelpers/` | C# interoperability helpers used by the parser and file pipeline. |
| `CWToolsCLI/` | Standalone executable and .NET tool (`CWTools.CLI`, command `cwtools`): `validate`, `list`, `parse`, `format`, `shader-abi-inventory`, `serialize`. |
| `CWToolsPerformanceCLI/` | Standalone parsing/validation benchmark harness. |
| `CWToolsDocs/`, `CWToolsScripts/` | Documentation/schema generation and legacy data-extraction utilities. |
| `CWToolsTests/` | Expecto test suite and the frozen offline fixture tree. |
| `CWToolsCSTests/` | NUnit tests for the public C# API surface. |
| `build/` | FAKE build, test, pack, and publish targets; `build.sh`/`build.cmd` are the entry points used by CI. |

### Runtime pipeline

1. **Settings.** A consumer or CLI builds `GameSetupSettings<'L>` (`CWTools/Game/Game.fs`) with workspace roots, script folders, rule files, embedded resources, validation choices, and language settings. `STLGame(settings)` and the other per-game wrappers are thin facades over the shared generic `GameObject<'T,'L>`; `BaseGame.StandardGameInit` wires the common managers.
2. **File discovery.** `FileManager` enumerates vanilla, mod, and zipped directories into logical workspace paths, applies scopes/globs, and feeds file adds, updates, and removals into the model.
3. **Parsing.** `CKParser` is the entry point. Its backtracking-free fast path handles normal script text; malformed or special inputs fall back to the FParsec parser, and both paths must produce the same AST and source ranges. Files are read as strict UTF-8 first, with Windows-1252 fallback.
4. **Processing.** Game-specific processors turn the AST into typed entities and scope-aware nodes (`Process/STLProcess.fs`, `STLConstants.fs`). Localisation and trigger/effect documentation are parsed by their own parsers.
5. **Rules.** `RulesParser` parses `.cwt` text into `RootRule`/`TypeDefinition`/enum data; `RulesLoader` and `RulesManager` assemble and reload rule sets. `RulesMemoize` and `InfoService` run the single-pass fold that derives references, indicators, and validation data; `FieldValidators` and `RuleValidationService` expose rule-level checks.
6. **Game model.** `GameObject` owns the resource manager, game lookup, localisation manager, validation manager, completion/language services, and incremental update APIs. `ResourceManager` caches file resources and lazy computed data with epochs; `Lookup` holds the game-specific indexes; `ValidationManager` combines common and per-game validators. Consumers query these services through the game object rather than through parser internals.
7. **Consumers.** The library exposes file/entity resources, errors, localisation deltas, completion, CWT language services (`CwtLanguageService`, `CwtProjectIndex`, `CwtActivation`), and Shader features (`PdxShaderFeatures`) for downstream adapters. `CWToolsCLI` uses the same pipeline through its own game setup, so CLI behavior and editor behavior share one semantic implementation.

### Shader subsystem

`PdxShaderSyntax` builds a lossless syntax tree for `.shader`/`.fxh`; `PdxShaderPreprocessor` models platform/branch conditions and macros; `PdxShaderHlsl` supplies HLSL lexing/analysis; `PdxShaderSemantics` compiles the declarative `config/shader/state_constraints.cwt` schema; `PdxShaderProject` and `PdxShaderRuntime` build compile units and runtime views. `PdxShaderFeatures` is the language-service facade over one semantic snapshot. Field names, enum members, scalar kinds, and literal patterns stay in CWT data, not F# tables.

### Serialization

`Serializer` uses FsPickler with the cache types `CWB` and `CWV`. `currentCacheFormatVersion` is the single version source; caches carry an explicit magic/version header, and consumers must treat a legacy or mismatched cache as invalid and rebuild it. Compression is a serialization option and does not change the semantic format.

### Standalone operation

Building the solution produces a self-contained CLI that needs only the .NET runtime and the data paths given on the command line:

```bash
dotnet build cwtools.slnx -m:1
dotnet cwtools --game stl parse path/to/file.txt
dotnet cwtools --game stl --directory path/to/mod --rulespath path/to/cwtools-stellaris-config/config validate errors
```

Global arguments (`--game`, `--directory`, `--rulespath`, ...) precede the subcommand. `--game` is required. Parsing needs no rules checkout; validation needs a directory and a rules path. The CLI does not start or require VS Code, the extension server, or DSH.

### Tests and fixtures

`CWToolsTests` is the primary semantic suite; `CWToolsCSTests` guards the public C# API. The offline baseline under `CWToolsTests/testfiles/stellarisconfig` is copied to test output and is the default rules root. `CWTEST_STELLARIS_CONFIG` overrides it with a live checkout root. `ShaderFrontendTests` reads `config/shader/state_constraints.cwt` through this same root, so the shader schema has a frozen copy in the baseline instead of requiring a sibling checkout. `dotnet test` is the supported test entry point; do not run the test executable directly to judge pass/fail.

### Invariants

- `Position.range` stays 16 bytes with the packed field layout described in the parent repository; do not add fields.
- The fast parser and the FParsec fallback must remain AST- and range-equivalent.
- String interning and lookup comparisons are ordinal; the string resource manager must stay safe under incremental and serialized use.
- Incremental rules/file/localisation updates must converge to the same result as a full rebuild; keep the guarded full-refresh fallback.
- Do not duplicate CWT field/enum data in F# or downstream implementations.
- Keep the library free of UI, MCP, and editor-process concerns; game data stays in the rules repository and consumer integration stays in the consumer repository.

See `README.md` for user-facing build and CLI details and `AGENTS.md` for contributor rules.

<a id="中文"></a>
## 中文

### 仓库边界

`cwtools` 是独立的 .NET 10 F# 库与命令行工具，负责 Paradox 脚本解析、处理、CWT 规则解释、游戏模型、校验、本地化、Shader 语义、序列化和 `CWToolsCLI` 可执行文件。它不依赖 VS Code、语言服务器、MCP 或 DeepSeek Harness。

下游仓库只单向消费它：`cwtools-vscode` 在其服务端项目中引用 `CWTools/CWTools.fsproj`，规则同步工具调用 `CWToolsCLI`，并在扩展中追加 LSP、监听、Webview 与编辑器集成。Stellaris `.cwt` 规则来自独立的 `cwtools-stellaris-config` 仓库，通过设置或 `--rulespath` 传入，不嵌入本库。`CWToolsTests/testfiles/stellarisconfig` 是离线冻结测试基线；将 `CWTEST_STELLARIS_CONFIG` 指向规则检出根目录（其中包含 `config/`）即可用活规则测试。

### 工程组成

| 工程 | 职责 |
| --- | --- |
| `CWTools/` | 核心库：解析器、处理、CWT 规则、游戏模型、校验、本地化、Shader 分析、序列化。 |
| `Shared/` | 与 C# 辅助代码及下游共享的小型 netstandard2.0 DTO 层。 |
| `CSharpHelpers/` | 解析与文件管线使用的 C# 互操作辅助代码。 |
| `CWToolsCLI/` | 独立可执行文件与 .NET 工具（`CWTools.CLI`，命令 `cwtools`）：`validate`、`list`、`parse`、`format`、`shader-abi-inventory`、`serialize`。 |
| `CWToolsPerformanceCLI/` | 独立的解析/校验性能基准工具。 |
| `CWToolsDocs/`、`CWToolsScripts/` | 文档/schema 生成与遗留数据提取工具。 |
| `CWToolsTests/` | Expecto 测试套件与离线冻结夹具树。 |
| `CWToolsCSTests/` | 公共 C# API 表面的 NUnit 测试。 |
| `build/` | FAKE 构建、测试、打包与发布目标；CI 通过 `build.sh`/`build.cmd` 调用。 |

### 运行管线

1. **设置**：调用方或 CLI 构造 `GameSetupSettings<'L>`（`CWTools/Game/Game.fs`），包含工作区根、脚本目录、规则文件、嵌入资源、校验选项和语言设置。`STLGame(settings)` 等各游戏包装都是共享泛型 `GameObject<'T,'L>` 的薄门面，`BaseGame.StandardGameInit` 装配公共管理器。
2. **文件发现**：`FileManager` 将原版、Mod 与压缩目录枚举为逻辑工作区路径，应用范围/通配规则，并把文件新增、修改、删除送入模型。
3. **解析**：入口为 `CKParser`。无回溯快路径处理常规脚本文本；畸形或特殊输入回退到 FParsec 解析器，两条路径必须产生相同的 AST 与源码范围。读取先严格按 UTF-8，失败再回退 Windows-1252。
4. **处理**：各游戏处理器把 AST 转成带类型的实体与作用域感知节点（`Process/STLProcess.fs`、`STLConstants.fs`）。本地化和触发器/效果文档由各自的解析器处理。
5. **规则**：`RulesParser` 把 `.cwt` 文本解析为 `RootRule`/`TypeDefinition`/枚举数据；`RulesLoader` 与 `RulesManager` 装配并重载规则集。`RulesMemoize` 与 `InfoService` 执行单趟折叠，推导引用、指标与校验数据；`FieldValidators` 与 `RuleValidationService` 提供规则级检查。
6. **游戏模型**：`GameObject` 持有资源管理器、游戏查找表、本地化管理器、校验管理器、补全/语言服务与增量更新 API。`ResourceManager` 以 epoch 缓存文件资源与惰性计算结果；`Lookup` 保存游戏索引；`ValidationManager` 组合公共与各游戏校验器。调用方通过游戏对象查询，而不是直接依赖解析器内部。
7. **消费方**：库暴露文件/实体资源、错误、本地化增量、补全、CWT 语言服务（`CwtLanguageService`、`CwtProjectIndex`、`CwtActivation`）与 Shader 能力（`PdxShaderFeatures`）。`CWToolsCLI` 通过自己的游戏设置复用同一管线，因此 CLI 与编辑器共享一份语义实现。

### Shader 子系统

`PdxShaderSyntax` 为 `.shader`/`.fxh` 构建无损语法树；`PdxShaderPreprocessor` 建模平台/分支条件与宏；`PdxShaderHlsl` 提供 HLSL 词法与分析；`PdxShaderSemantics` 编译声明式 `config/shader/state_constraints.cwt` schema；`PdxShaderProject` 与 `PdxShaderRuntime` 构建编译单元与运行时视图。`PdxShaderFeatures` 是同一语义快照上的语言服务门面。字段名、枚举成员、标量种类与字面量模式保存在 CWT 数据中，不写入 F# 表。

### 序列化

`Serializer` 使用 FsPickler，缓存类型为 `CWB` 与 `CWV`。`currentCacheFormatVersion` 是唯一版本来源；缓存带显式魔数/版本头，旧版或版本不匹配的缓存必须视为无效并重建。压缩只是序列化选项，不改变语义格式。

### 独立运行

构建解决方案后会得到只依赖 .NET 运行时与命令行数据路径的 CLI：

```bash
dotnet build cwtools.slnx -m:1
dotnet cwtools --game stl parse path/to/file.txt
dotnet cwtools --game stl --directory path/to/mod --rulespath path/to/cwtools-stellaris-config/config validate errors
```

全局参数（`--game`、`--directory`、`--rulespath` 等）必须位于子命令之前，`--game` 必填。解析不需要规则检出；校验需要目录与规则路径。CLI 不启动也不依赖 VS Code、扩展服务端或 DSH。

### 测试与夹具

`CWToolsTests` 是主要语义测试套件，`CWToolsCSTests` 守护公共 C# API。`CWToolsTests/testfiles/stellarisconfig` 下的离线基线会复制到测试输出，作为默认规则根。`CWTEST_STELLARIS_CONFIG` 可用活规则检出根覆盖。`ShaderFrontendTests` 通过同一根读取 `config/shader/state_constraints.cwt`，因此 schema 在基线中有冻结副本，不再要求兄弟检出。`dotnet test` 是受支持的测试入口；不要直接运行测试可执行文件来判断成败。

### 不变量

- `Position.range` 保持 16 字节及父仓库记录的字段布局，不得增加字段。
- 快解析器与 FParsec 回退必须保持 AST 与范围等价。
- 字符串驻留与查表比较使用 ordinal；字符串资源管理器在增量与序列化使用时必须安全。
- 规则/文件/本地化的增量更新必须收敛到与全量重建相同的结果，保留受保护的全量回退。
- 不在 F# 或下游实现中复制 CWT 字段/枚举数据。
- 库不包含 UI、MCP 与编辑器进程关注点；游戏数据留在规则仓库，消费方集成留在消费方仓库。

面向使用者的构建与 CLI 细节见 `README.md`，贡献者规则见 `AGENTS.md`。
