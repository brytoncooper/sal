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

# SAL Formal Verification Plan (Spec-First, 100% Domain-Agnostic Core)

## Core Principles

1. **Ideal Specification First, Compiler Refinement Second:** Specify SAL's ideal mathematical semantics first in **Lean 4** (unbounded universal theorems, zero `sorry`/`admit`/custom axioms) and **Quint** (bounded state-space exploration, concurrency, OOM/fault injection, and nondeterministic planted negative bugs), then refine Stage 0 Rust (and future self-hosted Stage 1 SAL) to match.
2. **Zero Files, 100% Symbol-Addressed (`SalStore` v1):** SAL compiles straight from a frozen, versioned symbol store (`docs/SYMBOL_STORE_CONTRACT.md`) where contracts, types, resolved `SymId` refs, and reverse indices are stored at write time.
3. **100% Domain-Agnostic Core:** Zero domain-specific primitives (no HMI, PLC, web, or framework hacks) in SAL's core language, runtime, or core formal proofs.
4. **Zero C in the Compiler:** `sal` stays 100% pure Rust now -> pure SAL later. Lean 4 compiles to standalone verification oracles (`lake exe sal-oracle`) without linking C or `libgmp` into `sal`.
5. **Prove Both Safety AND Speed:** Prove memory/type/capability/hot-swap safety alongside algorithmic complexity bounds ($O(1)$ body-only recompilation, $O(|\text{expr}|)$ single-pass checking/lowering, and $O(1)$ atomic symbol hot-swapping).

---

## 6-Wave Verification Roadmap

### Wave 1 — Completed & Verified (`2dc961be`, `214b74c0`)
- **`SAL.CoreSoundness`:** Progress & preservation, nominal units, effect budgets, purity determinism, `Secret<Value>` direct sink non-flow, total linear `must` conservation (`linear_must_total_conservation`), and zero-cost compile-time erasure (`erasure_preserves_semantics`).

### Wave 2 — Completed & Verified (`a640bba9`, `aa19173f`, `9fc119ea`)
- **`SAL.MvsMemory`:** Disjointness (`noalias`), CoW == deep-copy value semantics, exact refcounts & deterministic zero-GC scope-exit drops across early returns (`closed_scope_frees_all`), and payload-bearing `must` conservation.
- **`SAL.Check`:** Executable, sound & complete (`check_iff_hasType`, constructive `[propext, Quot.sound]`) certified checker + eraser (`compile_checked_sound`) with 23 kernel-checked `rfl` examples.
- **`models/sal_allocator_budget.qnt`:** Bounded-capacity OOM atomicity, exact refcounts, zero top-level leaks, borrow exclusivity, and a nondeterministic planted missing-drop bug.

### Wave 3 — Completed & Tightened (`6f8d9ddd`, `ae59c351`, `80f7dc69`, `b5223bd4`)
- **`SAL.SaceLocality`:** Incremental soundness, $O(1)$ body-edit work set, $O(|E| + |\text{callers}|)$ contract impact, order independence, content-addressed cache equivalence, and `SalStore` v1 `applyEdit_preserves_indexExact`.
- **`SAL.ChoiceAndArena`:** Exhaustive `choice`/`match` progress and bounded generational `Pool<Node>`/`Id<Node>` ABA immunity + atomic `OutOfMemory`.
- **`models/sal_capability_sandbox.qnt`:** General-purpose untrusted-module capability sandbox + nondeterministic planted linear-token replay bug.

### Wave 4 — Completed & Verified (`557fd51a`, `3f730077`, `50bf8621`, `e36f2d43`)
- **`SAL.CodegenRefinement` (Lean 4):** Forward simulation from ideal erased SAL (`evalErased`) to WASM 1.0 stack-machine semantics (stack-pointer `$sp` conservation, memory & stack preservation, and end-to-end `compileChecked` -> WASM soundness).
- **`SAL.HotSwap` (Lean 4):** Safe & $O(1)$-fast symbol-level hot-swapping over `SalStore` v1 — atomic $O(1)$ dispatch flip on contract-preserving swaps, epoch code retirement (zero code use-after-free), linear `must` conservation across live swaps, and atomic rollback on ABI mismatch.
- **`models/sal_hotswap.qnt` & `models/sal_dst_interleaving.qnt` (Quint + nondeterministic planted bugs):** Concurrent caller/swapper epoch retirement (planted premature code-free bug) and multi-actor seeded DST interleaving (planted duplicate-execution replay bug).

### Wave 5 — Completed & Verified (`8c8627b3`, `ff6ecc46`, `43b595b2`)
- **`SAL.CompilerComplexity` (Lean 4):** Single-pass linear-time bounds (`checkCosted_eq_check`, `check_steps_linear <= expr.size`, `erase_size_linear`, `wasm_code_size_linear`, `wasm_tree_size_linear`, `frame_depth_linear`, `compile_pipeline_linear <= 5 * expr.size`, and `body_edit_single_symbol_linear`).
- **`models/sal_compiler_scheduler.qnt` (Quint + 2 nondeterministic planted bugs):** Multi-worker parallel compiler & content-addressed cache scheduler over `SalStore` v1 — zero stale published artifacts, schedule determinism, zero duplicate work on cache hits, cycle-safe deadlock freedom, and $O(1)$ body-edit invalidation (verified with planted stale-publish & cycle-deadlock bugs).
- **Zero-C Differential Compiler Conformance Suite (`lake exe sal-oracle` + `crates/sal-codegen/tests/differential_conformance.rs`):** 17/17 standalone Lean oracle corpus checks + 120/120 seeded cross-backend programs (`reference == cranelift_jit == wasm_1.0`) + 12/12 negative rejection checks.

### Cross-Feature Unification & Red-Team Hardening — Completed & Verified (`37cec7de`, `a0f630c3`, `2849a1ff`)
- **Full Waves 1–5 Hardening Pass:** Fixed all 9 Red-Team blockers, 16 tightenings, and 3 Stage 0 Rust bugs (linear `must` duplication in `sal-core`, Cranelift JIT short-circuit `and`/`or`, and JIT block-scoped `let` shadowing; expanded `Secret` sinks to `log`/`net`/`io`/`ffi`/`hw` across Lean, Quint, and Rust; removed `WasmState.spills` for real `$sp` caller-frame preservation; wired $O(1)$ `epochPinCount` into `HotSwap.retireCode` with guarded two-phase rollback; hardened all 5 Quint models with 8 nondeterministic planted negative bugs).
- **`SAL.UnifiedSoundness` (Lean 4 — 104 files, 240 jobs, 21/21 `sal-oracle` PASS):** End-to-end cross-feature theorems (`unified_body_edit_hotswap_sound`, `unified_contract_edit_rollback_and_impact`, `unified_execute_and_retire_sound`) with contract-aware `emitCompiled`, exact `codeStore` alignment, active-call artifact immutability, cache-hit zero-work complexity, and concrete non-vacuity witnesses (including pinned-call lifecycle, cache-hit, and rejected-evil-body regression proofs), audited cross-provider by `claude-opus-5-5` (`ultrathink`) and `gpt-6.2-sol` (`ultra`).

### Numeric, Inter-Symbol Calls & Host-Read/Quint Sync — Completed & Verified (`9f703a28`, `efc552b6`, `d772ff2c`)
- **`SAL.Numeric` (Lean 4 — 8 files, 42 theorems):** Exact base-10 `Decimal128` (`decMaxDigits = 34`, `0.1 + 0.2 == 0.3`, exact add/sub/mul/cmp/normalize) + checked fixed-width integers (`Int8..Int64`, `UInt8..UInt64`: sound & complete overflow checking, total lossless widening, checked narrowing).
- **`SAL.InterSymbolCalls` (Lean 4 — 24 files, `LedgerSynced` with `HotSwap.mustStore`):** Live multi-symbol `.callSym` dispatch through `HotSwap.RuntimeState.dispatch` with epoch pinning, linear `must` cross-call transfer, caller-untouched $O(1)$ callee hot-swap, and SACE `Body.refs` / `IndexExact` reverse-dependency impact.
- **Host-Read Purity & Quint Hot-Swap Sync:** `HostEnv.query` + `impure_emit_host_dependent` makes `pure_determinism` value-independence load-bearing on `budget = []`; `models/sal_hotswap_*.qnt` synced to explicit `epochPins` + two-phase `stageSwap`/`rollbackStaged` (+ 9th & 10th planted bugs `sal_hotswap_rollback_bug.qnt` & `sal_hotswap_pin_bug.qnt`).

### Wave 6 — Big-Box Exhaustive Burn-In Sprint (Next)
- Rent a 64–128 core / high-RAM machine for a concentrated verification burn-in:
  - Exhaustive bounded checking (`quint verify` via Apalache SMT / TLC explicit-state) across all 5 Quint models at higher bounds.
  - 50M–100M+ differential fuzz tests comparing Rust `sal-core` / WASM / Cranelift against `sal-oracle` (plus standalone Verus/Kani harnesses kept separate from Stage 1 self-hosting).
