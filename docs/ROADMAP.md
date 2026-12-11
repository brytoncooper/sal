<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# SAL roadmap

Phase 0 gives you a checked compiler core and ten compilation paths. Before adding Phase 1 features, Stage A closes all concrete bugs uncovered by the 15-program multi-hardware stress suite across ESP32-P4 RISC-V, NVIDIA RTX 4060 Ti, Apple Metal, ARM64, JVM, and MatIEC PLC.

| Phase | Status | Outcome |
| --- | --- | --- |
| 0 · Foundation and verification | Complete | Check, run, build, and emit prototype programs across 10 targets. |
| Stage A · Stress-suite bug-fix sweep | In progress | Close all 8 P0 and targeted P1/P2 compiler, GPU, emitter, contract, and runtime OOB bugs and re-verify all 15 stress programs live. |
| 1.0 · Formal spec gate, proof bridge & `SalIR` | Planned | Lock ownership/suspension/regions, bridge Lean/Quint to Rust, and land `SalIR` + Cranelift/LLVM dual-tier native backends. |
| 1.1 · Real programs, Stdlib v1 & native PQC | Planned | Write applications with `Slice<T>`/`StrSlice`, bitwise ops, `Option`/`Result`/`try`, collections, closures, direct ownership, solid FFI/debugging, and PQ-first Stdlib v1. |
| 2 · Daily-driver tooling and native SACE | Planned | Navigate, build, and test symbol-addressed packages with zero-`#ifdef` `target(...)` overrides and dogfood SACE Core in SAL. |
| 3 · Structured concurrency and platform bridges | Planned | Ship fibers/DST, `Atomic<T>`, `Mmio<T>`/`flags`, SIMD, AI low-precision types, WGSL workgroups, and packaged platform hosts. |
| 4 · Optimization and public v0.1 | Planned | Evaluate complete applications with cross-symbol fusion, region planning, hardware matrix overrides, and packaged toolchains. |

## Phase 0 Foundation and verification

The Rust compiler implements parsing, formatting, and local checks for types, nominal units, MVS exclusivity, effect budgets, `must` obligations, use after move, covered secret flows, and exhaustive statement `match`. The prototype CLI works with text projections. The `SalAdapter` library supports import and scoped validation over SACE snapshots.

Try the [quick start](../README.md#quick-start), see the [target list](../README.md#how-one-core-reaches-10-targets), and review the [verification evidence](explanation/FORMAL_VERIFICATION.md) and [architecture decisions](explanation/ARCHITECTURE_DECISIONS.md).

## Stage A · Stress-suite bug-fix sweep

Close every concrete compiler, emitter, GPU, contract, and runtime bug found by the 15-program multi-hardware stress suite before piling on new features:

- **WGSL GPU portability.** Division-free 16-bit split `u32` `sal_mul_i32` (fixing NVIDIA NVVM loop crashes and Apple Metal silent overflow UB), `sal_rem_i32` via `a - (a / b) * b` (fixing NVIDIA negative `%`), `u`-suffixed `UInt32` literals, and fast-math-safe `sal_div_f32`.
- **Emitter hygiene and speed.** Case-insensitive IEC 61131-3 ST keyword/builtin escaping, Kotlin hard-keyword backtick escaping, Clang `-Wparentheses-equality` cleanup, GCC/Clang `__builtin_*_overflow` in `emit/c_runtime.rs`, `must record` support in source emitters, Rust shorthand patterns, and opt-in C11 `--header` / `--fault=flag`.
- **Zero silent failures and core fixes.** Runtime `requires`/`ensures`/`old(...)` contract enforcement across all backends, deterministic OOB/missing-key traps on `[alloc]` builtins (no silent `255`/`0` sentinels), `take` in `must record` constructors, continuation-line binary operators, built-in `Some`/`None`/`Ok`/`Err` constructors, reachable-only JIT lowering, linkable `libsal_rt.a` for AOT, and WASM `Bool` extern ABI alignment.
- **Cross-target verification.** Add a cross-target keyword collision matrix and re-verify all 15 stress programs across every live CPU, VM, PLC, and GPU target.

## Phase 1.0 · Formal spec gate, proof bridge & `SalIR`

Complete this gate before implementing everyday syntax, generics, closures, or Stdlib v1.

- **Ownership, suspension, effect polymorphism, and symbolic regions.** Model cancellation, linear `must` ownership, `read` / `edit` / `take` closure captures, higher-order effect/`may_suspend` polymorphism, and task-scoped symbolic memory regions in Quint and Lean 4. Specify a compiler-derived `may_suspend` flag that propagates through calls while keeping call syntax uniform. [Concurrency design](explanation/CONCURRENCY.md)
- **Executable proof-to-code conformance bridge.** Extend `sal-batch-oracle` with executable checker/policy queries (`BatchChecker`, `BatchPolicy`) and Quint trace replay checks so Rust checker and runtime drift breaks CI immediately.
- **Target capability tiers and reachable-symbol contracts.** Derive a contract per symbol across formal capability profiles (`core-32` MCU/GPU/PLC, `core-64` CPU/WASM/JVM, `alloc` hosted) and support entrypoint reachable-only compilation (`--entry`).
- **Symbol contract schema.** Keep the SACE symbol contract extensible. Reserve optional `resource_facts` and `opt_deps` fields for resource analysis and optimization dependencies. [SalStore v1 contract](reference/SYMBOL_STORE_CONTRACT.md)
- **Shared `SalIR` and dual-tier native backend.** Introduce a thin backend-agnostic SSA/CFG IR (`SalIR`) lowered once from AST (handling checked math, `requires`/`ensures`/`old(...)`, `must` erasure, MVS `noalias` provenance, and drop/zeroize hooks once). Cranelift lowers `SalIR` for millisecond dev/JIT/hot-swap builds, while a typed LLVM IR (`.ll`) emitter compiles `sal build --release` via `clang -O3` + `libsal_rt.a` with bit-for-bit Cranelift-vs-LLVM differential verification in `sal-burnin`. Lock the 15-program canary corpus into real-toolchain CI.

## Phase 1.1 · Real programs, Stdlib v1 & native PQC

- **Everyday syntax, disjoint MVS & bitwise ops.** Keep purity as the default and public contracts explicit. Add `var`, expression-valued `match` and `if` (with internal `Never` diverging type), disjoint field-path MVS aliasing (`edit bank.low, edit bank.high`), bitwise operators (`&`, `|`, `^`, `<<`, `>>`, rotates), and 32-bit array indices/`arraySet`/literals. Drop standalone `do` in function bodies while keeping `end`-closed blocks. [Syntax sketches](../README.md#phase-1-planned)
- **Generics, `Option`/`Result`/`try`, containers & zero-copy slices.** Use Gleam-style lowercase opaque type parameters and explicit behavior arguments. Lower `Option<T>`, `Result<T, E>`, `try`, typed `List`/`Map`/`Set`/`Queue`/`Pool`, and zero-copy borrowed **`Slice<T>`** and **`StrSlice`** before Stdlib v1 so I/O, parsers, and crypto avoid unnecessary copies. Specialize for concrete types and cache by symbol, types, and dependency contracts.
- **Checked closures.** Check `read`, `edit`, and `take` captures with effect/`may_suspend` polymorphism and linear `must` conservation.
- **Direct ownership & `Secret<T>` zeroization.** Replace the Phase 0 mutex-protected handle table with direct ownership, uniqueness inference so exclusive owners reuse storage in place, and mandatory volatile zeroization on `Secret<T>` drop.
- **Solid FFI, clean debugging & Stdlib v1 + native PQC.** Provide typed `extern` C ABI boundaries behind `effects [ffi]`, clear diagnostics with source spans, and clean stack traces / DWARF debug info (`-g`). Ship files, deterministic JSON, monotonic `Time`, HTTP/PQ-first TLS (pure-Rust `rustls` prioritizing `X25519MLKEM768`), vendor-neutral `stdlib::crypto` (`CryptoProvider` backed by open-source `libcrux` with `CryptoPolicy.PostQuantumStrict`), and SQLite (`must record Transaction`).

## Phase 2 · Daily-driver tooling and native SACE

- **Integrated CLI and LSP.** Plug `SalAdapter` into the SACE host extension boundary. Support in-memory parsing, `validate_scoped`, comment-preserving `.sal` projection, and commands to check, run, build, test, and inspect dependencies. Map diagnostics to symbol spans and suggest concrete fixes for common mistakes.
- **Zero-`#ifdef` per-target implementations.** Allow one checked symbol contract to carry a portable `default` body plus optional `target(wgsl)` / `target(c, native, rust, swift)` overrides checked against the exact same contract.
- **Symbol-addressed packages.** Resolve dependencies reproducibly by BLAKE3/SHA3 `ContentKey`s, ML-DSA/SLH-DSA signed certificates, and public symbol contracts through the [SalStore v1 contract](reference/SYMBOL_STORE_CONTRACT.md).
- **Flagship application.** Build the HTTP and database service and dogfood **SACE Core** in SAL on Stdlib v1 and the integrated tools. Complete its concurrent workload in Phase 3.

## Phase 3 · Structured concurrency and platform bridges

- **Lightweight fibers & task-scoped regions.** Use Go/Loom-style fibers for calls with `effects [io, net]`. Parent scopes own child tasks, task-scoped scratch regions, cancellation, and joins. Use deterministic simulation testing (DST) to replay scheduling and injected faults.
- **Hardware & AI/GPU data types.** Add `Atomic<T>`, `Mmio<T>` + typed `flags` bitmasks (`effects [hw]`), SIMD vectors (`Vec2f`..`Vec4i`, `Simd<T, N>`), AI low-precision types (`Float16`, `BFloat16`, `Float8E4M3`/`E5M2`, `BlockMXFP4`/`PackedInt4`), `Int128`/`UInt128`/`Char`, and WGSL workgroup compute primitives (`globalId`, `localId`, shared `workgroup` tiles, `workgroupBarrier`).
- **Compile-time guarantees.** Enforce decidable `guarantees` contracts such as `alloc = 0`, `rc = 0`, `locks = 0`, `no_recursion`, `static_scratch <= N`, and `deterministic`. Reject builds that can no longer establish a declared guarantee.
- **Platform hosts.** Package WASM, WebGPU, and JavaScript for browsers, Swift bindings for iOS, Kotlin bindings for Android, embedded C11/RTOS headers + PLC scan loops, and NDA-friendly static C11/LLVM libs + WGSL shaders for game consoles. [UI and HMI design](reference/UI_AND_HMI_ARCHITECTURE.md)
- **Development hot-swap.** Integrate epoch-pinned dispatch with SACE. Active calls keep their entered version, and incompatible replacements leave existing dispatch intact.

## Phase 4+ · Optimization and public v0.1

Profile the flagship workload. Add optimizations selectively where measurements justify them.

- **Storage and pipelines.** Use scratch-arena escape analysis, caller destination-passing, AoS-to-SoA layout specialization, and certified cross-symbol pure pipeline fusion over `SalIR`.
- **Inlining, suspension & matrix units.** Track inlining and region dependencies in an `OptDep` graph. Lower hot paths to stackless continuations using `may_suspend`, and map matrix contracts to hardware matrix overrides (`cooperative_matrix`, PTX `mma`, Apple `simdgroup_matrix`).
- **Verification and release.** Prove selected compiler passes in Lean 4. Publish release packages, reproducible examples, and a supported target matrix.

## Longer-term research

- Discharge selected `requires` and `ensures` contracts with SMT and cache evidence by body and callee-contract hashes. Use proved bounds to remove redundant checks where refinement supports it.
- Extract pure SAL symbols mechanically into Lean 4 and attach proof relationships in SACE. Keep executable examples, differential checks, and tests at OS boundaries.
- Bootstrap a SAL compiler stored as symbols. Compare successive compiler stages for a fixed point before retiring the Rust bootstrap compiler.

[Documentation hub](README.md) · [Architecture decisions](explanation/ARCHITECTURE_DECISIONS.md)
