# Safety Drives Speed — Proven Efficiency Ledger

SAL’s core engineering thesis: **making entire bug classes impossible at compile time unlocks optimizations that unsafe or loosely-constrained languages cannot legally perform** — producing binaries that are simultaneously **safer, smaller, and faster** than unchecked code.

> **Maintenance rule (enforced by `AGENTS.md`):** Every time a new optimization is discovered that relies on a SAL safety guarantee, impossibility rule, or formal proof, add a numbered entry here with its **safety guarantee**, **compiler optimization**, **soundness proof / regression test**, and **measured evidence**.

---

## 1. Purity (`effects none`) + Mutable Value Semantics (MVS) → `noalias` / `readonly` & Zero-Alloc Kernels

- **What SAL makes impossible:** Hidden I/O, global mutable state, data races, and pointer aliasing across `read`/`edit`/`take` parameters.
- **Optimization unlocked:** Every aggregate parameter in pure SAL emits LLVM `noalias` + `readonly` (for `read` params) and `dereferenceable(N)`, enabling cross-helper scalar promotion, dead-load elimination, and stack-allocated zero-heap kernels.
- **Proof & verification:** `proofs/SAL/MvsMemory.lean` (0 `sorry`, standard axioms only), `crates/sal-native/tests/mir_llvm_parity.rs`, and `crates/sal-native/tests/llvm_redteam.rs`.
- **Measured evidence:** `worth-signal/src/kernel/` runs with **0 heap allocations** (`alloc = 0`) vs. Rust’s 2 heap `Vec` allocations per `extend_cone` call, and **44% smaller `__TEXT`** (`3,428 B` vs. `6,148 B`).

---

## 2. Checked Arithmetic + Sound Value-Range & Pre-Loop Safe-Bound Versioning

- **What SAL makes impossible:** Silent integer overflow, out-of-range casts, out-of-bounds shifts, and divide-by-zero wraparound — even in `--release` builds (unlike `rustc -O`, which disables overflow checks by default).
- **Optimization unlocked:** Because traps are explicit and semantics are pure, `crates/sal-native/src/llvm/range.rs`, `range_refine.rs`, and `range_loop.rs` prove trap-freedom statically via:
  1. Inter-procedural exact `i128` interval tracking (with escape analysis for `edit` parameters),
  2. Branch-edge condition refinement (`if`/`else`, `while`, short-circuit `and`/`or`, and `TrapIf` fallthrough),
  3. `for i in 0..sliceLength(s)` slice bounds-check elision, and
  4. Pre-loop safe-bound versioning for bounded accumulators (`forfast` trap-free copy + `forchecked` slow-path fallback when runtime bounds exceed `end_max`).
- **Proof & verification:** `crates/sal-native/tests/llvm_range_elision.rs` (positive + negative tests confirming huge bounds `Int::MAX`, unguarded shifts, mutated `edit` locals, and `sliceGet(s, i + 1)` still trap).
- **Measured evidence:** Eliminates 100% of hot-loop overflow and shift checks in `worth-authz` while trapping cleanly on adversarial inputs (`oracleCharge(-1, 0, 0)`, `Int::MAX`).

---

## 3. Pure, Proved Trap-Free Counted `for` Loops → Safe 4× Unrolling at `-O3`

- **What SAL makes impossible:** Hidden side effects, panics, unwinding, or surprise early exits inside a guarded pure `forfast` loop.
- **Optimization unlocked:** Because SAL proves the `forfast` copy is pure and trap-free, `crates/sal-native/src/llvm/control.rs` attaches `!llvm.loop` (`llvm.loop.unroll.count = 4`) at `--release` (`-O3` only, never `--size`). LLVM collapses loop overhead and folds branches across adjacent iterations.
- **Proof & verification:** `crates/sal-native/tests/llvm_range_elision.rs` + 17,757/17,757 exhaustive differential oracle cases + exact 10M checksums (`46874998` / `26875002`) against Worth v2 Rust.
- **Measured evidence (`worth-authz`, 10M checks, median of 5, `sace-dev/sal` `e08c88a`):**
  - **ARM64 Const:** `5.68–7.24 ms` vs. `rustc -O` `11.84–12.20 ms` (**`0.48×–0.59×`, up to 2.1× faster**), `__TEXT` **`1,600 B`** (same as Rust, 160 B smaller total).
  - **ARM64 Dynamic:** `12.94–14.29 ms` vs. `rustc -O` `18.08–18.13 ms` (**`0.72×–0.79×`, 27%–39% faster**).
  - **x86-64 Const:** `6.61 ms` vs. `rustc -O` `15.51 ms` (**`0.43×`, 2.3× faster**), `__TEXT` shrank `3,464 B → 1,676 B`.
  - **x86-64 Dynamic:** `18.84 ms` vs. `rustc -O` `33.27 ms` (**`0.57×`, 77% faster**), `__TEXT` shrank `9,504 B → 8,259 B`.

---

## 4. Exhaustive `choice` & `Bool` Matching → LLVM `switch` + `unreachable` & Affine Arithmetic

- **What SAL makes impossible:** Missing match arms or invalid discriminant values on closed `choice` and `Bool` types.
- **Optimization unlocked:** `crates/sal-native/src/llvm/control.rs` emits dense LLVM `switch` with an `unreachable` default (instead of linear `if`-chains with fake fallthrough) and lowers constant-writing exhaustive enum matches (`c == a * tag + b`) directly to straight-line integer arithmetic (`emit_affine_match`).
- **Proof & verification:** `proofs/SAL/Choice/MatchModel.lean` + `crates/sal-native/tests/llvm_range_elision.rs` (`affine_enum_encodings_lower_to_arithmetic`).
- **Measured evidence:** Cut ARM64 `worth-authz` dynamic ratio from `1.41× → 1.09×` (before 4× unroll) and eliminated jump tables on `encodeView` / `encodeAccess`.

---

## 5. Structural Equality + Compact 1/2/4-Byte Layout + Typed SSA Returns

- **What SAL makes impossible:** Uninitialized-byte UB from raw `memcmp` over struct/choice padding (equality and hashing are strictly structural via generated `__sal_eq_<T>` / `__sal_hash_<T>`), and indirect function-pointer ABI mismatches (closures lower to direct monomorphized calls).
- **Optimization unlocked:**
  1. Natural 1/2/4-byte layout across MIR, LLVM, Cranelift JIT/AOT, and WASM (`Bool`/tags/`Int8`/`UInt8` = 1 B, `Int16`/`UInt16` = 2 B, `Int32`/`UInt32`/`Float32` = 4 B), shrinking `FieldBits` `24 B → 3 B`, `FieldPolicy` `16 B → 8 B`, `PolicyFold` `24 B → 12 B`, and `Array<FieldPolicy, 8>` `128 B → 64 B` (1 L1 cache line).
  2. Internal helpers returning plain `1..=16 B` records/choices emit direct typed LLVM struct returns (`{ i8, i8, i8 }`, `{ i8, i8 }`, `{ i8, i32 }`, `{ i8, i8, i32 }`) in `crates/sal-native/src/llvm/small_ret.rs` with zero `%sret` or staging `memcpy`.
  3. Definite-assignment analysis (`zero_store_is_dead`) skips redundant `$br` `llvm.memset` stores before exhaustive branches.
- **Proof & verification:** `crates/sal-native/tests/compact_layout.rs`, `crates/sal-native/tests/llvm_small_ret.rs`, `crates/sal-native/tests/llvm_range_elision.rs` (full JIT/LLVM/AOT/WASM parity).
- **Measured evidence:** Eliminated ARM64 `#256`/`#65536`/`#257` bitmask packing and removed all stack spills in `_benchAuthzHotLoop`.

---

## 6. Zero Runtime / Zero GC / Zero Unwind Core → Native Cross-Architecture Portability

- **What SAL makes impossible:** Hidden GC pauses, implicit heap allocations, or C++/Rust-style exception unwinding tables in pure kernels.
- **Optimization unlocked:** The exact same unmodified LLVM IR compiles natively to ARM64, x86-64, WASM, and bare-metal 32-bit RISC-V microcontrollers with zero runtime linkage.
- **Proof & verification:** Live hardware verification on Apple Silicon ARM64, Linux x86-64, and ESP32-P4 (rev 1.3, 360 MHz `rv32imafc`), all producing exact 10M checksums `46874998` and `26875002`.
- **Measured evidence (ESP32-P4, 360 MHz single core, `esp-clang 20.1.1 -O3`):** **`1,772 B` `.text`**, `0 B` `.data`/`.bss`, **82.0 ns/check (`12.20M checks/sec` const, `5.07M checks/sec` dyn)** — 29.5 CPU cycles per full Worth authz check.

---

## 7. First-Class `law` + `sal prove` → Kernel-Checked Proofs → Certified Contract Elision

- **What SAL makes impossible:** Spec-to-code drift between formal proofs and compiled code, silent solver axioms (`bv_decide`/`native_decide`), stale proofs silently reused after an edit, and runtime contract overhead once certified.
- **Optimization unlocked:** Pure `effects none` SAL lowers through shared `FIR` (`crates/sal-mir/src/fir/`) to Lean 4.36, where Lean’s kernel proves trap-freedom, `ensures`, and `law` theorems directly (verified by `lake exe sal-axiom-audit` allowing only `{propext, Classical.choice, Quot.sound}`). `sal prove --lean --emit-facts f.facts` (`crates/sal-prove`) records every proved site with the SHA-256 of the function’s canonical `FIR` and all transitive callees (`crates/sal-mir/src/facts.rs`); `sal build --release --proofs f.facts` drops each `ensures` clause whose sites are all certified (Lean kernel / Tier 0), and each `requires` clause of an internal (non-`--entry`) function whose every call site is certified, before `SAL-MIR` lowering (`crates/sal-native/src/llvm/elide.rs`). It fails closed: a recomputed hash that differs (any edit to the function or a callee) elides nothing for that function, exported `requires` are always kept, and two-solver SMT facts elide only with `--elide=smt`.
- **Proof & verification:** `crates/sal-native/tests/llvm_proved_elision.rs` (`TRAP_CONTRACT` branches **2 → 1** with valid facts; stale / forged hashes, exported `requires`, unproved call sites and SMT-only facts keep every check; elided and checked builds agree on the JIT), `crates/sal-cli/tests/prove_cli.rs` (`prove --lean --emit-facts` → `build --release --proofs` end to end; a one-line edit makes the facts stale), `crates/sal-cli/tests/worth_authz_lean_prove.rs` (**36/36 `worth-authz` theorems**, 0 `sorry`, std3 axioms only; `sal prove --lean` maps them onto **39/39 obligations at `kernel` trust in ~4.3 s, re-answered from the authenticated proof cache in ~160 ms**), `lake exe sal-axiom-audit`, `proofs/SAL/Prove/` (Tier 0 interval soundness, SMT `vc_sound` + model replay, `elide_sound` with the negative `requires_elision_needs_internal`, and the proof-cache `lookup_sound` / `calleeBodyFree_sound` with the negative `contractOnlyKey_unsound`; 0 `sorry`, no custom axioms), and `models/sal_proof_cache.qnt` (planted stale-key, omitted-callee, exported-elision, solver-desync and forged-entry bugs all caught).
- **Measured evidence (elision win on `worth-signal`):** Measuring `worth-signal/src/kernel/` with vs. without runtime `requires`/`ensures` shows **~10% speed gain (`387.8 ns → 347.2 ns`)**; certified elision now removes exactly the proved clauses, so that win is available wherever `sal prove --lean` certifies the contracts (the `worth-signal` end-to-end number has not been re-measured through `--proofs` yet). Arithmetic-site (overflow / bounds) elision from facts is a Phase 4 follow-up.
