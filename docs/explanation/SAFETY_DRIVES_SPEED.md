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
- **Proof & verification:** `proofs/SAL/Choice/MatchModel.lean` + `crates/sal-native/tests/llvm_range_elision.rs` (`affine_enum_encodings_lower_to_arithmetic`). The `unreachable` default is sound only while every `Bool` is `0` / `1`. Every native backend canonicalizes foreign words with `!= 0` at the FFI edge: exported parameters, extern results, and `edit Bool` places an extern wrote. The coverage is LLVM in `llvm_redteam.rs` (`p2_3_…`) and Cranelift JIT / AOT in `crates/sal-native/tests/cranelift_bool_ffi.rs`. Before that fix, a C caller passing `2` fell off the exhaustive match.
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

---

## 8. MVS Zero-Copy Parameters + Entry Tree-Shaking → Inlining Without the Multi-Export Cliff, `--size` Below `--release`

- **What SAL makes impossible:** Aliasing between a `read` aggregate and anything the callee writes. Callers hand over their own storage as `ptr noalias readonly nocapture nonnull dereferenceable(N)`, and a callee that mutates copies first. A second guarantee covers helpers outside the `--entry` tree: they are `internal`, so their call sites are all known.
- **Optimization unlocked** (`crates/sal-native/src/llvm/inline.rs`):
  1. **`-O3`:** non-recursive `internal` loop helpers with at most 3 MIR call sites are `alwaysinline`. Before, only single-call-site helpers qualified, so a second export calling the same kernel loop (`benchSignalHotLoop` + `oracleCone` → `extendCone`) kept it out of line.
  2. **`-Oz`:** tiny loop-free helpers (≤ 24 MIR nodes) are `alwaysinline`. `minsize` all but disables LLVM's inliner, so each by-pointer accessor call (`stampAtMost`, `flagAt`, `pagedPlace`) cost a stack temporary, stores, a call and a reload, which is more bytes than the helper's body. Plain `-Os` would also fix the kernel, but it is 11% larger over 120 generated all-exported programs, so `--size` stays `-Oz`.
- **Proof & verification:** `llvm_range_elision.rs` (`few_call_site_loop_helpers_are_always_inlined_at_o3`: one site, two sites, and one site in each of two exports inline; four sites, recursion, entries and `-Oz` loops do not) and `llvm_readonly_params.rs` (no caller-side staging copy, exactly one callee-private copy, writes through a `read` parameter rejected, JIT / LLVM `-O3` / `-Oz` agree).
- **Measured evidence (`worth-signal`, Apple Silicon, 1M iterations, median of 7, local `timer.c`; `rustc -O3 -C panic=abort` measures `306 ns/iter` in the same harness):** The bench beside `oracleCone` went from `515` to `371 ns/iter`, the same as the bench alone. Beside all 12 oracles it went from `447` to `368 ns/iter`. The `--size` bench `__TEXT` went from `4,164 B` to `3,136 B`, below `--release` at `3,428 B`, and its speed from `975` to `767 ns/iter`. The `--size` build of all 13 exports went from `9,092 B` to `8,104 B`; Rust `-Oz` is `13,416 B`.

---

## 9. Closed-World Slice Provenance + Bit-Exact Ranges → Zero-Runtime Slices and Mask-Proved Indices

- **What SAL makes impossible:** Hidden `List` backing behind a `Slice<T>`. A module that never calls `asSlice` on a `List` can only hold array-backed views. Integer operators also have exact, trap-checked semantics: `%` truncates and `>>` is arithmetic on signed and logical on unsigned values.
- **Optimization unlocked:** When no function slices a `List` (`sal_mir::mir::module_slices_lists`), `sliceGet` lowers to a direct element load behind a trap on the `list` word, so `sal_rt_list_get` and `sal_rt_take_arith_error` are never referenced (`llvm/view.rs`). `llvm/range.rs` also bounds `&` / `|` / `^` / `>>` / `%` tightly: `x & 31`, `(x & 15) | 16`, `(x >> 59) + 16` and `(x & 1023) % 32` all fit `0..32`, so `arrayGet` drops its bounds check in the emitted IR.
- **Proof & verification:** `crates/sal-native/tests/llvm_zero_runtime_slices.rs` checks that neither the IR nor `nm -u` mentions `sal_rt_`, that a C harness links without `libsal_rt.a`, and that list-backed views and out-of-range indices still trap; modules that slice a `List` keep the runtime path. `llvm_range_elision.rs` (`masks_shifts_and_remainders_…`) checks that `x % 32` with a negative dividend, `x & 32` and `(x & 31) | 32` on `Array<_, 32>` keep their trap and do trap.
- **Measured evidence:** `sal build --release --entry oracleCone kernel.sal` no longer leaves `_sal_rt_list_get` or `_sal_rt_take_arith_error` undefined. Only `_abort`, `_bzero` and `_memcpy` remain, at an unchanged `6,300 B` `__TEXT`.

---

## 10. Plain-Data Repetition + Copy-Out Sequencing → `[0; N]` Is One `memset`

- **What SAL makes impossible:** Aliasing through a repeated value. `[value; count]` evaluates `value` once and accepts only plain data, so `String`, containers, `Own`, `must` values and closures are rejected.
- **Optimization unlocked:** Any literal whose slots are all the same zero value lowers to one `llvm.memset`. Any other uniform literal lowers to one fill loop (`llvm/array.rs`). Because `arraySet` copies its index and value out before the store, `arraySet(edit s.counts, i, arrayGet(s.counts, i) + 1)` checks without a staging copy.
- **Proof & verification:** `crates/sal-cli/tests/array_repeat_parity.rs` covers `[0; 128]`, `[rec; 8]`, nested `[[x; 3]; 2]` and a once-evaluated `[tick(edit c); 4]` on the JIT, LLVM `-O3` / `-Oz`, AOT, WASM and Lean. `crates/sal-burnin/tests/array_repeat_interp.rs` runs the reference interpreter. Nested `edit`s and handle-holding elements still report aliasing.
- **Measured evidence:** `[0; 128]` emits one `memset` of 1,024 B instead of 128 stores.

---

## 11. Exclusive `edit` Places → Zero-Copy Nested `arrayGet` and In-Place Element Reads

- **What SAL makes impossible:** A write to a local that the compiler cannot see. SAL has no pointers and no interior mutability, and closures are defunctionalized: their `edit` captures become explicit `edit` place arguments. So the only things that can change an array between reading it and indexing it are an `Assign` / `arraySet` of a place rooted at it, or a call that passes such a place. MVS also forbids a `read` argument from aliasing an `edit` argument of the same call.
- **Optimization unlocked:**
  1. **Projected element reads.** Read-only chains of locals, `read` parameters, `.field` and `arrayGet` (`arrayGet(arrayGet(store.tablePages, table), page)`, `arrayGet(recs, i).field`, `arrayGet(dependents.lists, list)` passed to a `read` parameter) resolve to one `getelementptr` chain into the backing storage (`agg_ptr` → `field_addr` / `array_get_addr` in `llvm/expr.rs` and `llvm/array.rs`). There's no stack temporary and no `memcpy`. Each bounds check still runs in source order, before the next index is evaluated, and `range.rs` elision still applies. An element argument travels as the `noalias readonly` pointer described in entry 8.
  2. **No defensive snapshot.** `arrayGet(a, idx)` snapshots its array ahead of an effectful index, because MVS accepts `arrayGet(a, bump(edit a))`. `sal-mir/src/mir/array_get.rs` now skips that copy when `a` is a non-owning plain local path, and neither the lowered index nor its preamble writes `a`'s root (`expr_writes` / `stmts_write`). Reading such a path has no effect and cannot trap, so it observes the same bytes after the index. The snapshot stays in two cases: when the index edits the array (directly, or through a closure's `edit` capture), and for a nested array read ahead of an effectful index. In the second case the inner bounds check must precede the index on every backend, and C leaves operand order unspecified.
- **Proof & verification:** `crates/sal-native/tests/llvm_zerocopy_index.rs` checks zero `llvm.memcpy` for 2-D / 3-D reads, field-of-element, element arguments, records holding 2-D arrays and self-indexing. The only copy left in `sideIdx` / `ordered` is the 256 B row snapshot. The same file checks that, at `-O3` and `-Oz`, out-of-range and negative outer and inner indices trap, and that an out-of-range outer index traps *before* an index that calls into C. `crates/sal-cli/tests/zerocopy_index_parity.rs` runs all of these, plus `edit`-in-index, closure-`edit`-in-index (the value from before the write) and mutation after a read, on the JIT, LLVM `-O3` / `-Oz`, AOT, WASM and Lean.
- **Measured evidence:** Pre-optimization IR, measured with `sal emit llvm`. The self-indexing `arrayGet(a, arrayGet(b, i))` went from a `64 B` copy to none. An index that edits another local (`arrayGet(arrayGet(grid, bump(edit c)), bump(edit c))` over `Array<Array<Int, 32>, 72>`) went from `18,688 B` to `256 B`. `worth-signal`'s `pagedFind` / `pagedEntry` / `pagedLength` had **0** `memcpy` before and after this change (pre-optimization, `-O3` and `-Oz`), because projection (1) already covered them. The kernel's remaining large copies are semantic: `pagedPush` copies a row into a `var`, edits it and writes it back, 6 × 256 B. A follow-up could alias immutable `let row = arrayGet(a, i)` bindings whose root is never written.
