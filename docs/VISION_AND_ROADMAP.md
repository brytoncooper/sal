<div align="center">
  <a href="../README.md">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="../assets/logo/sal-apollo-dark.svg" />
      <source media="(prefers-color-scheme: light)" srcset="../assets/logo/sal-apollo-light.svg" />
      <img alt="SAL — Symbol-Addressed Language" src="../assets/logo/sal-apollo-dark.svg" height="52" />
    </picture>
  </a>
  <br />
  <br />
  <sub>[Home](../README.md) · [Cheat Sheet](SAL_CHEATSHEET.md) · [Spec](SPEC.md) · [Philosophy](PHILOSOPHY.md) · [Verification](FORMAL_VERIFICATION.md) · [Concurrency](CONCURRENCY.md) · [Roadmap](ROADMAP.md) · [Brand](BRAND.md)</sub>
</div>

---

# SAL Vision, Goals & Roadmap

## 1. Why SAL Exists

Legacy languages (C, C++, Rust, TypeScript, Python, Swift, Kotlin) were designed around **flat text files**, **Git line merges**, and **human muscle memory**. That creates four structural walls for AI-native software engineering:

1. **File-projection & rebuild tax:** Whole-crate recompilation (`rustc`), disk mirrors, header/import walls, and macro expansion cascades slow every agent turn from milliseconds to tens of seconds.
2. **File-level merge friction:** Parallel agents collide on imports, file layout, and hidden global coupling (orphan traits, implicit globals, whole-program inference).
3. **The 3-copy formal verification tax:** Teams maintain separate copies of core logic in Rust (executable), Quint (concurrency model), and Lean 4 (unbounded proofs), constantly fighting drift.
4. **Cross-platform fragmentation:** Shipping one verified core natively to servers (ARM64/x86-64), Apple (SwiftUI), Android (Kotlin/Compose), Browsers (WASM/JS), Microcontrollers (ESP32), and Industrial PLCs (IEC 61131-3 ST) requires painful glue and incompatible runtimes.

**SAL (*Symbol-Addressed Language*)** is designed from Day 1 as the native language of **SACE**:
- **SACE owns the graph, MVCC, incremental cache, search, and Git projection** — keeping SAL's compiler ~100x smaller (~8k–12k LOC) than `rustc`/`swiftc` and sub-millisecond even on 300k-symbol repositories.
- **SAL owns strict locality, zero-GC native execution, explicit effects, and unified formal verification.**

## 2. Non-Negotiable Goals

1. **Sub-millisecond local check & native compile:** Verify and compile 1 edited symbol in <1 ms in memory (Cranelift JIT in dev/tests; LLVM / C11 in release).
2. **Match or beat normal C on execution speed:** Zero GC, contiguous value layout, automatic `noalias`/`restrict` from Mutable Value Semantics (`edit`), compiler-proven purity (`effects none`) for loop hoisting/SIMD, and proof-erased bounds checks.
3. **100% memory-safe & data-race-free without Rust `'a` lifetimes:** Mutable Value Semantics (`read`/`edit`/`take`) + `Pool<T>`/`Id<T>` arenas + linear `must` obligations.
4. **Executable = Provable (Zero 3-Copy Drift):**
   - **Tier 1 (Always-on):** Local types, units, MVS exclusivity, effects, linear `must`, `Secret`/`Pii`/`Tenant` flow, exhaustive `match`, + SMT (Z3) `requires`/`ensures` cached by `(body_hash, callee_contract_hashes)`.
   - **Tier 2 (Concurrency & Crashes):** Built-in native-speed Deterministic Simulation Testing (DST) & Quint-style fault-injected interleaving explorer directly over executable SAL state machines + automatic fuzzing & mutant checking.
   - **Tier 3 (Unbounded Proofs):** Mechanical 1-to-1 extraction of `effects none` SAL symbols into **Lean 4**, linked via `Proves` edges in SACE.
5. **One Native Core, Every Platform:**
   - **Native Machine Code:** ARM64 (Apple Silicon, iOS, Graviton, Android), x86-64 (Linux, Windows, macOS), RISC-V (ESP32-C3/C6/P4), WebAssembly (Browsers), bare-metal OS kernels (`effects [hw]`).
   - **Thin Auto-Generated Host Bindings / Emitters:** C11 (universal FFI + ESP32/STM32), Swift 6 (SwiftUI), Kotlin (Android NDK / JVM FFM / Compose), Browser JS/TS, zero-lifetime Rust, and IEC 61131-3 Structured Text (Rockwell/Siemens/CODESYS PLCs).
   - **UI & GPU/CPU Portability:** SAL UI is pure action-based `update`/`view` emitting flat C-ABI `DrawCmd`/`UiNode` trees so GPU backends (Metal/Vulkan/WebGPU) and non-GPU backends (CPU software rasterizer, DOM, SwiftUI/Compose) share 100% of app code without requiring a GPU.
6. **Human + AI Ergonomics:** Tiny ~18-primitive `end`-closed syntax, zero braces/semicolons/imports, pure-by-default (`effects none`), habit-aware diagnostics that teach SAL in 1 turn, and contract-first code review (humans audit 50 lines of contracts & effects instead of 3,000 lines of loop bodies).

## 3. Honest Guardrails (What We Will NOT Pretend)

- **Don't eliminate testing 100%:** Proofs kill ~80% of tedious unit tests, but concrete product-intent examples, DST fault simulations, and real-OS edge tests (`effects [io, ffi]`) remain essential (proofs check `Code == Spec`, not `Spec == Human Intent`).
- **Don't rebuild Lean 4's proof kernel or LLVM's optimizer:** Stand on Cranelift/LLVM for codegen, Z3 for Tier-1 SMT, and Lean 4 for Tier-3 unbounded proofs.
- **No dynamic-language transpilation trap:** Never attempt brittle 1-to-1 automatic transpilation of arbitrary dynamic Python/JS repos with npm/PyPI deps; use SACE graph slicing + agent-assisted semantic migration + differential fuzzing for pure subgraphs instead.
- **Zero leakage into public SACE:** Keep SAL in its private repository (`sal`) and wire into `sace-server` strictly through SACE's generic `register_extra_builtin` extension API via `sal-sace-server`.

## 4. Roadmap

### Stage 0 — v0.1 (Done)
- [x] Lexer, `end`-closed parser, AST, canonical pretty-printer (`sal-core`)
- [x] Local verifier: types, units, MVS exclusivity, effects, linear `must`, use-after-move, `Secret<T>` flow, exhaustive `match`
- [x] Real native ARM64 / x86-64 JIT execution via Cranelift (~0.12 ms verify, ~0.82 ms ARM64 codegen, ~17 ns/call)
- [x] 6 target emitters: C11, Rust, Swift 6, Kotlin, Browser JS, IEC 61131-3 ST
- [x] Initial `sal-sace` `LanguageAdapter`

### Stage 0 — v0.2 (Next: Built-in SACE + Self-Hosting Foundations)
- [ ] Lock-free in-process `sal=builtin` via `sal-sace-server` + true $O(|to\_check|)$ `validate_scoped` + `parse_in_memory`
- [ ] Pure-by-default (`effects none` optional) + habit-aware diagnostics in `sal-core`
- [ ] `choice` + `match` lowering in Cranelift
- [ ] Core data structures: `Bytes`/`String`, `List<T>`, `Pool<T>`/`Id<T>`, deterministic `Map<K, V>`, `Option`/`Result` + `try`, generics
- [ ] Standalone native AOT executables & `.a` libraries (`cranelift-object`) + `extern` C FFI (SQLite, `libc`, ESP-IDF)

### Stage 0 — v0.3 (Unified Verification & Simulation)
- [ ] Tier-1 Z3 SMT discharge of `requires`/`ensures` cached by `(body_hash, callee_contract_hashes)` + proof-erased bounds checks
- [ ] Tier-2 built-in seeded `scenario` DST runner (fault injection: crash, reorder, clock skew, bit flips + auto-shrinking + mutant planting)
- [ ] Tier-3 `sal emit lean` mechanical extraction of `effects none` symbols into Lean 4 with SACE `Proves` edges
- [ ] `derive Eq, Json, SqlRow` inspectable compiler derivation + verified SQLite/Postgres capability drivers
- [ ] Differential fuzzer comparing Cranelift native output vs. C11 (`clang -O3`) output

### Stage 1 — Self-Hosting
- [ ] Write SAL's own lexer, parser, verifier, and emitters **in SAL** stored natively as SAL symbols inside SACE
- [ ] Compile Stage 1 (`sal_v1`) with Stage 0, verify Stage 2 == Stage 3 fixed point, retire Rust Stage 0
- [ ] Optional LLVM release backend + direct ARM64/x86-64/RISC-V/WASM emission + `effects [hw]` bare-metal/OS kernel layer
