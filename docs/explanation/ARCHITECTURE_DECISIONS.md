<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Architecture decisions and explicit non-goals

This page records the architectural decisions locked in at the end of Phase 0 (before Phase 1 begins), together with what SAL deliberately chooses **not** to build and why.

## Decisions adopted for Phase 1

### Shared `SalIR` and dual-tier native backend (Cranelift dev/JIT + LLVM IR release)
Introduce a thin, backend-agnostic SSA/CFG lowered IR (`SalIR`) in Phase 1.0 before adding everyday syntax, generics, closures, and direct ownership:
- **Dev, JIT, and hot-swap (`sal run`, `sal build`):** Cranelift lowers `SalIR` in milliseconds with zero C++ dependencies, preserving fast incremental SACE edits and epoch-pinned hot-swap.
- **Release (`sal build --release`):** Emit typed LLVM IR (`.ll`) text directly from `SalIR` (propagating `noalias` from MVS, `readonly`, `cold` trap blocks, `@llvm.{s,u}{add,sub,mul}.with.overflow.*` hardware overflow intrinsics, and volatile zeroization for `Secret<T>`) and compile via `clang -O3` linked against `libsal_rt.a`.
- **Differential parity:** `sal-burnin` verifies Cranelift JIT against LLVM `-O3` release binaries bit-for-bit from Phase 1.0 onward so aggressive `-O3` passes can never reorder traps or strip secret scrubbing.

### Effect and `may_suspend` polymorphism for higher-order functions
Higher-order functions (`map`, `filter`, `sort`) inherit their callback's `effects` and compiler-derived `may_suspend` bit. This prevents function coloring from re-entering through generic library APIs without duplicating pure, effectful, and suspending variants.

### Task-scoped symbolic memory regions
Model symbolic regions (`scratch: temporary`, `result: caller_owned`, `task_scope: parent_owned`) alongside ownership and cancellation in Phase 1.0, and reserve `resource_facts` and `opt_deps` in `SalStore v1`. Structured concurrency guarantees child tasks cannot outlive their parent scope, enabling O(1) collective arena reclamation in Phase 3 without reworking Phase 1 direct ownership.

### Executable proof-to-code conformance bridge
Keep 100% of Lean 4 proofs (0 `sorry`, 0 custom axioms) and extend `sal-batch-oracle` with executable checker and policy queries (`BatchChecker`, `BatchPolicy`) plus Quint trace replay checks. Rust checker and runtime changes that drift from the formal model fail CI immediately.

### Disjoint field-path MVS and hardware-speed checked arithmetic
- Upgrade MVS alias checks from root-variable granularity to disjoint field-path prefix checks (`edit bank.low, edit bank.high`), adding zero runtime cost while unlocking independent `noalias` / `*restrict` pointers.
- Use GCC/Clang `__builtin_*_overflow` in `emit/c_runtime.rs` (with portable C11 fallback) while keeping cold `abort()` / hardware traps as the zero-overhead default. Any sticky `SAL_FAULT` flag mode for embedded C11 remains strictly opt-in so host hot paths pay zero extra branches.

### Vendor-neutral post-quantum cryptography
Isolate `stdlib::crypto` behind an internal `CryptoProvider` trait backed by open-source, formally verified `libcrux` (ML-KEM, ML-DSA, X25519, SHA-3/SHAKE256, ChaCha20-Poly1305) and pure-Rust `rustls` (prioritizing `X25519MLKEM768`) with fail-closed `CryptoPolicy` (`PostQuantumStrict` vs `HybridPreferred`).

### Mechanical SACE guardrails without prompt bloat
Keep `max_container_lines = 450`, `max_symbol_lines = 120`, and `min_spillover_lines = 70` enforced mechanically in `sace.toml`, rather than raising file caps or adding prose file-splitting instructions to `AGENTS.md`.

## Explicit non-goals and deferred ideas

| Non-goal / deferred choice | Rationale |
| --- | --- |
| **Linking C++ `libLLVM` into `sal`** | Pulls a multi-GB C++ dependency into `sal-codegen`, slows compiler builds, and weakens `unsafe_code = "forbid"`. Emitting typed `.ll` text for `clang -O3` delivers the same LLVM optimizer with a pure-Rust compiler binary. |
| **Rust-style traits and implicit coherence** | Trait solvers and orphan rules add major compiler complexity and compile-time overhead. SAL uses Gleam-style opaque lowercase type parameters, explicit behavior arguments, and SACE-cached specialization. |
| **Manual data stacks in surface syntax** | Exposing Goose-style physical stacks in user syntax hurts ergonomics and forces whole-program compilation. SAL keeps logical value semantics in syntax and resolves symbolic regions in `SalIR` / `SalStore`. |
| **Forcing full heap/async semantics on all 10 targets** | GPU shaders (WGSL) and PLCs (IEC 61131-3 ST) forbid general recursion, heap allocation, and blocking I/O. Tier 1 (`Native`, `WASM`, `C11`, `Rust`) implements the full language; Tier 2 (`WGSL`, `ST`) consumes verified zero-heap subsets reported per symbol via `sal check --targets`. |
| **Proving surface syntax sugar or foreign C/OS libraries in Lean 4** | Surface sugar lowers onto the proven core calculus without duplicating proofs. Unverified OS, C, TLS, and database boundaries are quarantined explicitly behind `effects [ffi]`. |
| **Shipping the fiber runtime in Phase 1** | Formalizing `may_suspend`, cancellation, and task-scoped regions in Phase 1.0 prevents architectural rework while keeping Phase 1.1 focused on real single-node programs and Stdlib v1. Fibers, channels, and DST land in Phase 3. |
| **Claiming general deadlock or livelock freedom** | Undecidable in general. MVS prevents data races, DST replays concurrent interleavings, and Phase 3 `guarantees` checks decidable bounded and lock-free subsets. |
| **Building a whole-program cost/layout solver before Phase 4** | Premature before flagship workloads exist to profile. `SalStore v1` reserves `resource_facts` and `opt_deps` now; fusion, escape-arena planning, and layout solvers land in Phase 4 based on real profiles. |
| **Default sticky fault flags on host C11/native hot paths** | Checking a sticky fault flag after every call penalizes hot loops. Cold hardware traps / `abort()` stay the zero-overhead default; recoverable flag modes are strictly opt-in for embedded/RTOS and PLC targets. |
| **Vendor- or cloud-locked cryptography** | SAL will not tie users to AWS-LC, OpenSSL, or cloud KMS products. `CryptoProvider` keeps crypto open-source, portable, and swappable. |

[Design philosophy](PHILOSOPHY.md) · [Roadmap](../ROADMAP.md) · [Documentation hub](../README.md)
