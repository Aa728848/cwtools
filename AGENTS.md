# Agent Guide

## Scope

This repository is the standalone `cwtools` F#/.NET library and CLI. It owns parsing, processing, CWT rules, game models, validation, localisation, Shader semantics, serialization, and `CWToolsCLI`. Do not add VS Code Extension Host, Webview, MCP transport, DSH plugin, or editor-process behavior here. Stellaris `.cwt` data belongs in the sibling `cwtools-stellaris-config` repository; downstream LSP, MCP, and UI integration belongs in its consumer repository.

## Sources of truth

- `ARCHITECTURE.md`: project boundaries, runtime pipeline, Shader and serialization design, standalone operation, and invariants.
- `README.md`: user-facing build, test, CLI, packaging, and integration behavior.
- `CWToolsTests/` and its frozen `testfiles/stellarisconfig` baseline own test expectations; `CWTEST_STELLARIS_CONFIG` points at a live rules checkout root containing `config/`.
- `CWTools/` source owns implementation details; do not mirror them in docs.

## Engineering rules

- Start with `git status --short`; preserve unrelated changes. This submodule has its own history: commit and test here before updating the parent `cwtools-vscode` pointer.
- Keep CWT semantics as data. Field names, enum members, scalar kinds, and literal patterns belong in `.cwt` rules; Shader schema is compiled from `config/shader/state_constraints.cwt`, never from F# or TypeScript tables.
- Preserve the fast-parser/FParsec fallback equivalence, source ranges, string interning, cache format, incremental/full-refresh equivalence, cancellation, and disposal. Treat files, rule text, paths, and process output as untrusted input at the boundaries.
- Do not perform recursive deletes. Delete named artifacts or let the owning tool clean its own trees.
- Add focused regression tests for observable behavior and failure paths. Use `dotnet test CWToolsTests/CWToolsTests.fsproj -c Release -m:1 --nologo` and `dotnet test CWToolsCSTests/CWToolsCSTests.csproj -c Release -m:1 --nologo`; judge success by the summary, not by running the executable directly. Build projects serially (`-m:1`) to avoid shared-output races.
- Tests must run from a clean checkout of this repository alone. Add any new rule fixture under `CWToolsTests/testfiles/stellarisconfig` (it is copied to test output), and honor `CWTEST_STELLARIS_CONFIG` when live rules are requested. Do not make tests depend on a sibling `cwtools-stellaris-config` checkout.
- Keep English and Chinese documentation sections in sync. Put current architecture and invariants in `ARCHITECTURE.md`, not in Agent Notes; this repository keeps no separate notes tree.
