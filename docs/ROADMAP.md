<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# SAL roadmap

Phase 0 gives you a checked compiler core and ten compilation paths. The next phases add the library, tooling, and platform workflows needed to ship applications.

| Phase | Status | Outcome |
| --- | --- | --- |
| 0 · Foundation and verification | Complete | Check, run, build, and emit prototype programs. |
| 1.0 · Design and formal spec gate | Planned | Specify ownership, suspension, and target contracts before closures and Stdlib v1. |
| 1.1 · Real programs and Stdlib v1 | Planned | Write applications with collections, typed outcomes, and effect-tracked I/O. |
| 2 · Daily-driver tooling and native SACE | Planned | Navigate, build, and test symbol-addressed packages. |
| 3 · Structured concurrency and platform bridges | Planned | Ship the concurrent HTTP and database flagship with replayable tasks. |
| 4 · Optimization and public v0.1 | Planned | Evaluate complete applications with supported, packaged toolchains. |

## Phase 0 Foundation and verification

The Rust compiler implements parsing, formatting, and local checks for types, nominal units, MVS exclusivity, effect budgets, `must` obligations, use after move, covered secret flows, and exhaustive statement `match`. The prototype CLI works with text projections. The `SalAdapter` library supports import and scoped validation over SACE snapshots.

Try the [quick start](../README.md#quick-start), see the [target list](../README.md#how-one-core-reaches-10-targets), and review the [verification evidence](explanation/FORMAL_VERIFICATION.md).

## Phase 1.0 · Design and formal spec gate

Budget about one week for this gate before implementing closures or Stdlib v1.

- **Ownership and suspension.** Model cancellation, linear `must` ownership, and `read` / `edit` / `take` closure captures in Quint and Lean 4. Specify a compiler-derived `may_suspend` flag that propagates through calls. Ordinary call syntax stays uniform and Phase 4+ can lower selected paths to stackless continuations. [Concurrency design](explanation/CONCURRENCY.md)
- **Target compatibility.** Derive a contract per symbol, for example `Native ✓ / WASM ✓ / WGSL ✓ / PLC ✗`. Native, WASM, C11, and Rust are Tier 1 full-language targets. GPU and PLC consume their respective verified zero-heap subsets.
- **Symbol contract schema.** Keep the SACE symbol contract extensible. Reserve optional `resource_facts` and `opt_deps` fields for resource analysis and optimization dependencies. [SalStore v1 contract](reference/SYMBOL_STORE_CONTRACT.md)

## Phase 1.1 · Real programs and Stdlib v1

- **Everyday syntax.** Keep purity as the default and public contracts explicit. Add `var` and expression-valued `match` and `if`. Drop standalone `do` in function bodies while keeping `end`-closed blocks. [Syntax sketches](../README.md#phase-1-planned)
- **Built-in containers and closures.** Use Gleam-style lowercase opaque type parameters and explicit behavior arguments. Check `read`, `edit`, and `take` captures. Specialize for concrete types and cache by symbol, types, and dependency contracts.
- **Direct ownership.** Replace the global mutex-protected handle table with direct ownership and basic uniqueness inference so exclusive owners can reuse storage.
- **Stdlib v1.** Establish `Result` and `Option` with propagation syntax. Provide files, JSON, HTTP, time, crypto, and SQLite with explicit host effects and capabilities. Mark calls into unverified foreign OS, C, and TLS libraries with `effects [ffi]`.

## Phase 2 · Daily-driver tooling and native SACE

- **Integrated CLI and LSP.** Plug `SalAdapter` into the SACE host extension boundary. Support in-memory parsing, `validate_scoped`, and commands to check, run, build, test, and inspect dependencies. Map diagnostics to symbol spans and suggest concrete fixes for common mistakes.
- **Symbol-addressed packages.** Resolve dependencies reproducibly by package identity and public symbol contracts. Support portable snapshots through the same [SalStore v1 contract](reference/SYMBOL_STORE_CONTRACT.md).
- **Flagship application.** Build the HTTP and database service on Stdlib v1 and the integrated tools. Complete its concurrent workload in Phase 3.

## Phase 3 · Structured concurrency and platform bridges

- **Lightweight fibers.** Use Go/Loom-style fibers for calls with `effects [io, net]`. Parent scopes own child tasks, cancellation, and joins. Use deterministic simulation testing (DST) to replay scheduling and injected faults. Exercise the concurrent HTTP and database service as the first flagship workload.
- **Compile-time guarantees.** Enforce decidable `guarantees` contracts such as `alloc = 0`, `rc = 0`, `locks = 0`, `no_recursion`, `static_scratch <= N`, and `deterministic`. Reject builds that can no longer establish a declared guarantee.
- **Platform hosts.** Package WASM, WebGPU, and JavaScript for browsers, Swift bindings for iOS, Kotlin bindings for Android, and runtimes and device I/O for embedded systems and PLC scan loops. Keep host effects explicit. Share a pure update/view core across rendering backends. [UI and HMI design](reference/UI_AND_HMI_ARCHITECTURE.md)
- **Development hot-swap.** Integrate epoch-pinned dispatch with SACE. Active calls keep their entered version, and incompatible replacements leave existing dispatch intact.

## Phase 4+ · Optimization and public v0.1

Profile the flagship workload. Add optimizations selectively where measurements justify them.

- **Storage and pipelines.** Use scratch-arena escape analysis, caller destination-passing, and pure pipeline fusion.
- **Inlining and suspension.** Track inlining dependencies in an `OptDep` graph. Lower hot paths to stackless continuations using `may_suspend`.
- **Verification and release.** Prove selected compiler passes in Lean 4. Publish release packages, reproducible examples, and a supported target matrix.

## Longer-term research

- Discharge selected `requires` and `ensures` contracts with SMT and cache evidence by body and callee-contract hashes. Use proved bounds to remove redundant checks where refinement supports it.
- Extract pure SAL symbols mechanically into Lean 4 and attach proof relationships in SACE. Keep executable examples, differential checks, and tests at OS boundaries.
- Bootstrap a SAL compiler stored as symbols. Compare successive compiler stages for a fixed point before retiring the Rust bootstrap compiler. Evaluate optional release backends and bare-metal targets against the same contracts.

[Documentation hub](README.md)
