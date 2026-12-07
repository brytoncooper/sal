<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# SAL roadmap

Phase 0 gives you a checked compiler core and ten compilation paths. The next phases add the library, tooling, and platform workflows needed to ship applications.

| Phase | Status | Outcome |
| --- | --- | --- |
| 0 · Foundation and verification | Live | Check, run, build, and emit prototype programs. |
| 1 · Real programs and Stdlib v1 | Planned | Write applications with collections, typed outcomes, and effect-tracked I/O. |
| 2 · Daily-driver tooling and native SACE | Planned | Navigate, build, and test symbol-addressed packages. |
| 3 · Structured concurrency and platform bridges | Planned | Run replayable tasks, connect to platform hosts, and hot-swap compatible symbols. |
| 4 · Optimization and public v0.1 | Planned | Evaluate complete applications with supported, packaged toolchains. |

## Phase 0 Foundation and verification

The Rust compiler implements parsing, formatting, and local checks for types, nominal units, MVS exclusivity, effect budgets, `must` obligations, use after move, covered secret flows, and exhaustive statement `match`. The prototype CLI works with text projections. The `SalAdapter` library supports import and scoped validation over SACE snapshots.

Try the [quick start](../README.md#quick-start), see the [target list](../README.md#how-one-core-reaches-10-targets), and review the [verification evidence](explanation/FORMAL_VERIFICATION.md).

## Phase 1 · Real programs and Stdlib v1

- **Everyday syntax.** Keep purity as the default and public contracts explicit. Add `var` and expression-valued `match` and `if`. Drop standalone `do` in function bodies while keeping `end`-closed blocks. [Syntax sketches](../README.md#phase-1-planned)
- **Generic collections and closures.** Use lowercase opaque type parameters and explicit behavior arguments. Check closure captures against ownership and effects. Specialize for concrete types and cache by symbol, types, and dependency contracts.
- **Typed outcomes and I/O.** Establish `Result` and `Option` with propagation syntax. Provide files, JSON, HTTP, time, crypto, and SQLite with explicit host effects and capabilities. Explore inspectable compiler derivation for equality, JSON, and database rows.

## Phase 2 · Daily-driver tooling and native SACE

- **Integrated CLI and LSP.** Plug `SalAdapter` into the SACE host extension boundary. Support in-memory parsing, `validate_scoped`, and commands to check, run, build, test, and inspect dependencies. Map diagnostics to symbol spans and suggest concrete fixes for common mistakes.
- **Symbol-addressed packages.** Resolve dependencies reproducibly by package identity and public symbol contracts. Support portable snapshots through the same [SalStore v1 contract](reference/SYMBOL_STORE_CONTRACT.md).

## Phase 3 · Structured concurrency and platform bridges

- **Scoped tasks and channels.** Tie task completion and cancellation to parent scopes without function coloring. Use seeded simulation to replay crashes, reordering, clock skew, and other injected faults. Shrink failures to reproducible scenarios.
- **Platform hosts.** Package WASM, WebGPU, and JavaScript for browsers, Swift bindings for iOS, Kotlin bindings for Android, and runtimes and device I/O for embedded systems and PLC scan loops. Keep host effects explicit. Share a pure update/view core across rendering backends. [UI and HMI design](reference/UI_AND_HMI_ARCHITECTURE.md)
- **Development hot-swap.** Integrate epoch-pinned dispatch with SACE. Active calls keep their entered version, and incompatible replacements leave existing dispatch intact.

## Phase 4 · Optimization and public v0.1

Profile lowering, allocation, code size, and incremental edits on application workloads. Build flagship applications that exercise the library, tooling, concurrency, and host integration together. Publish release packages, reproducible examples, and a supported target matrix.

## Longer-term research

- Discharge selected `requires` and `ensures` contracts with SMT and cache evidence by body and callee-contract hashes. Use proved bounds to remove redundant checks where refinement supports it.
- Extract pure SAL symbols mechanically into Lean 4 and attach proof relationships in SACE. Keep executable examples, differential checks, and tests at OS boundaries.
- Bootstrap a SAL compiler stored as symbols. Compare successive compiler stages for a fixed point before retiring the Rust bootstrap compiler. Evaluate optional release backends and bare-metal targets against the same contracts.

[Documentation hub](README.md)
