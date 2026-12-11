<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# SAL roadmap

Phase 0 gives you a checked compiler core and ten compilation paths. The next phases add the library, dual-tier native speed, tooling, and platform workflows needed to ship applications.

| Phase | Status | Outcome |
| --- | --- | --- |
| 0 · Foundation and verification | Complete | Check, run, build, and emit prototype programs across 10 targets. |
| 1.0 · Formal spec gate, proof bridge & `SalIR` | Planned | Lock ownership/suspension/regions, bridge Lean/Quint to Rust, and land `SalIR` + Cranelift/LLVM dual-tier native backends. |
| 1.1 · Real programs, Stdlib v1 & native PQC | Planned | Write applications with collections, closures, direct ownership, typed outcomes, and effect-tracked I/O + PQ-first crypto/TLS. |
| 2 · Daily-driver tooling and native SACE | Planned | Navigate, build, and test symbol-addressed packages. |
| 3 · Structured concurrency and platform bridges | Planned | Ship the concurrent HTTP and database flagship with replayable tasks and packaged platform hosts. |
| 4 · Optimization and public v0.1 | Planned | Evaluate complete applications with cross-symbol fusion, region planning, and packaged toolchains. |

## Phase 0 Foundation and verification

The Rust compiler implements parsing, formatting, and local checks for types, nominal units, MVS exclusivity, effect budgets, `must` obligations, use after move, covered secret flows, and exhaustive statement `match`. The prototype CLI works with text projections. The `SalAdapter` library supports import and scoped validation over SACE snapshots.

Try the [quick start](../README.md#quick-start), see the [target list](../README.md#how-one-core-reaches-10-targets), and review the [verification evidence](explanation/FORMAL_VERIFICATION.md) and [architecture decisions](explanation/ARCHITECTURE_DECISIONS.md).

## Phase 1.0 · Formal spec gate, proof bridge & `SalIR`

Complete this gate before implementing everyday syntax, generics, closures, or Stdlib v1.

- **Ownership, suspension, effect polymorphism, and symbolic regions.** Model cancellation, linear `must` ownership, `read` / `edit` / `take` closure captures, higher-order effect/`may_suspend` polymorphism, and task-scoped symbolic memory regions in Quint and Lean 4. Specify a compiler-derived `may_suspend` flag that propagates through calls while keeping call syntax uniform. [Concurrency design](explanation/CONCURRENCY.md)
- **Executable proof-to-code conformance bridge.** Extend `sal-batch-oracle` with executable checker/policy queries (`BatchChecker`, `BatchPolicy`) and Quint trace replay checks so Rust checker and runtime drift breaks CI immediately.
- **Target compatibility.** Derive a contract per symbol (`sal check --targets`), for example `Native ✓ / WASM ✓ / WGSL ✓ / PLC ✗`. Native, WASM, C11, and Rust are Tier 1 full-language targets. GPU and PLC consume their respective verified zero-heap subsets.
- **Symbol contract schema.** Keep the SACE symbol contract extensible. Reserve optional `resource_facts` and `opt_deps` fields for resource analysis and optimization dependencies. [SalStore v1 contract](reference/SYMBOL_STORE_CONTRACT.md)
- **Shared `SalIR` and dual-tier native backend.** Introduce a thin backend-agnostic SSA/CFG IR (`SalIR`) lowered once from AST. Cranelift lowers `SalIR` for millisecond dev/JIT/hot-swap builds, while a typed LLVM IR (`.ll`) emitter compiles `sal build --release` via `clang -O3` (with `noalias`, hardware overflow intrinsics, and volatile `Secret<T>` zeroization) with bit-for-bit Cranelift-vs-LLVM differential verification in `sal-burnin`.

## Phase 1.1 · Real programs, Stdlib v1 & native PQC

- **Everyday syntax & first-program polish.** Keep purity as the default and public contracts explicit. Add `var`, expression-valued `match` and `if`, disjoint field-path MVS aliasing (`edit bank.low, edit bank.high`), 32-bit array indices/`arraySet`/literals, and GCC/Clang `__builtin_*_overflow` in `emit/c_runtime.rs`. Drop standalone `do` in function bodies while keeping `end`-closed blocks. [Syntax sketches](../README.md#phase-1-planned)
- **Built-in containers and closures.** Use Gleam-style lowercase opaque type parameters and explicit behavior arguments. Check `read`, `edit`, and `take` captures with effect/`may_suspend` polymorphism. Specialize for concrete types and cache by symbol, types, and dependency contracts.
- **Direct ownership & `Secret<T>` zeroization.** Replace the Phase 0 mutex-protected handle table with direct ownership, uniqueness inference so exclusive owners reuse storage in place, and mandatory volatile zeroization on `Secret<T>` drop.
- **Stdlib v1 & vendor-neutral native PQC.** Establish `Result` and `Option` with propagation syntax. Provide files, deterministic JSON, HTTP/PQ-first TLS (pure-Rust `rustls` prioritizing `X25519MLKEM768`), time, vendor-neutral `stdlib::crypto` (`CryptoProvider` backed by open-source `libcrux` with `CryptoPolicy.PostQuantumStrict`), and SQLite (`must record Transaction`). Mark foreign OS, C, and TLS calls with `effects [ffi]`.

## Phase 2 · Daily-driver tooling and native SACE

- **Integrated CLI and LSP.** Plug `SalAdapter` into the SACE host extension boundary. Support in-memory parsing, `validate_scoped`, comment-preserving `.sal` projection, and commands to check, run, build, test, and inspect dependencies. Map diagnostics to symbol spans and suggest concrete fixes for common mistakes.
- **Symbol-addressed packages.** Resolve dependencies reproducibly by package identity and public symbol contracts. Support portable snapshots through the same [SalStore v1 contract](reference/SYMBOL_STORE_CONTRACT.md).
- **Flagship application.** Build the HTTP and database service (and dogfood SACE Core) on Stdlib v1 and the integrated tools. Complete its concurrent workload in Phase 3.

## Phase 3 · Structured concurrency and platform bridges

- **Lightweight fibers & task-scoped regions.** Use Go/Loom-style fibers for calls with `effects [io, net]`. Parent scopes own child tasks, task-scoped scratch regions, cancellation, and joins. Use deterministic simulation testing (DST) to replay scheduling and injected faults. Exercise the concurrent HTTP and database service as the first flagship workload.
- **Compile-time guarantees.** Enforce decidable `guarantees` contracts such as `alloc = 0`, `rc = 0`, `locks = 0`, `no_recursion`, `static_scratch <= N`, and `deterministic`. Reject builds that can no longer establish a declared guarantee.
- **Platform hosts.** Package WASM, WebGPU, and JavaScript for browsers, Swift bindings for iOS, Kotlin bindings for Android, and embedded C11/RTOS headers + opt-in `SAL_FAULT` hooks and PLC scan loops. Keep host effects explicit. Share a pure update/view core across rendering backends. [UI and HMI design](reference/UI_AND_HMI_ARCHITECTURE.md)
- **Development hot-swap.** Integrate epoch-pinned dispatch with SACE. Active calls keep their entered version, and incompatible replacements leave existing dispatch intact.

## Phase 4+ · Optimization and public v0.1

Profile the flagship workload. Add optimizations selectively where measurements justify them.

- **Storage and pipelines.** Use scratch-arena escape analysis, caller destination-passing, AoS-to-SoA layout specialization, and certified cross-symbol pure pipeline fusion over `SalIR`.
- **Inlining and suspension.** Track inlining and region dependencies in an `OptDep` graph. Lower hot paths to stackless continuations using `may_suspend`.
- **Verification and release.** Prove selected compiler passes in Lean 4. Publish release packages, reproducible examples, and a supported target matrix.

## Longer-term research

- Discharge selected `requires` and `ensures` contracts with SMT and cache evidence by body and callee-contract hashes. Use proved bounds to remove redundant checks where refinement supports it.
- Extract pure SAL symbols mechanically into Lean 4 and attach proof relationships in SACE. Keep executable examples, differential checks, and tests at OS boundaries.
- Bootstrap a SAL compiler stored as symbols. Compare successive compiler stages for a fixed point before retiring the Rust bootstrap compiler.

[Documentation hub](README.md) · [Architecture decisions](explanation/ARCHITECTURE_DECISIONS.md)
