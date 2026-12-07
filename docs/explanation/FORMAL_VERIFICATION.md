<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# How SAL verifies its core

**Phase 0 (live).** SAL checks its core at three levels. Lean 4 proves properties of the formal semantics, Quint and Apalache exercise state machines, and an execution oracle compares real implementations. The [Phase 0 scorecard](../../README.md#verified-by-numbers) summarizes the measured results.

## Lean 4 defines what must hold

Run 4 passed **12/12 proof suites** with **zero `sorry`, `admit`, or custom axioms**. The clean build (`lake clean && lake build`) and **21/21** oracle checks completed in **27 s**. Theorems establish unbounded properties under the formal model's hypotheses. For example, the memory model proves that copy-on-write preserves deep-copy value semantics. The lowering proof relates execution of modeled erased SAL to the modeled WASM stack machine. These properties give implementers an explicit refinement target. [Proof entry point](../../proofs/SAL.lean) · [MVS](../../proofs/SAL/MvsMemory.lean) · [WASM refinement](../../proofs/SAL/CodegenRefinement.lean)

Lean's executable specification also provides a native batch oracle. The compiled batch oracle answered **10,003 queries in 22 ms**. That figure measures batch evaluation separately from proof checking. [Lean verification harness](../../burnin/lean_verify.sh) · [Batch oracle](../../proofs/SAL/BatchOracleMain.lean)

## Quint and Apalache explore failure states

The seven Quint models cover allocator budgets, capability use, hot-swap, message interleaving, compiler scheduling, decimal frame lifetimes, and GPU shaders. Apalache returned **`NoError` for 38/38 named-invariant checks across verified runs** at the configured depths. The harness defaults to depth six, with depth five for the allocator and depth four for the compiler scheduler. [Bounded-check configuration](../../burnin/quint_burnin.sh)

Quint simulation recorded **1.12 million traces** and caught **12/12 planted negative bugs**. The negative cases make the checks demonstrate a real failure. For example, retiring a still-pinned artifact violates code lifetime, and a replay bug violates at-most-once execution. A simulation count describes sampled choices. Apalache's result covers the configured encoding and depth. [Model checks and bug seeds](../../models/check.sh) · [Premature-retirement bug](../../models/sal_hotswap_bug.qnt) · [Replay bug](../../models/sal_dst_interleaving_bug.qnt)

## Four layers compare execution

| Layer | What it checks |
| --- | --- |
| 1 · Checked AST | `sal-interp` evaluates checked programs directly and supplies a reference for compiled execution. [Interpreter](../../crates/sal-burnin/src/sal_interp.rs) |
| 2 · Executable specification | The Lean batch oracle supplies an independent executable reference for supported operations. [Batch evaluator](../../proofs/SAL/BatchOracleMain.lean) |
| 3 · Independent arithmetic and target voting | Python Decimal128 reference arithmetic and parity across the ten target paths check results in their covered subsets. [Python Decimal oracle test](../../crates/sal-burnin/tests/sal_interp_oracle.rs) · [Target parity](../../crates/sal-burnin/tests/cross_target_parity.rs) |
| 4 · Transformations and reproducibility | Metamorphic tests compare related programs. Earlier checks recorded 8/8 emitted artifacts byte-identical under reversed SACE insertion order and 128/128 formatter round trips with execution parity. [Metamorphic checks](../../crates/sal-burnin/src/metamorphic.rs) · [Determinism and round-trip harness](../../crates/sal-burnin/src/quality_suites/roundtrip.rs) |

Agreement gives a way to detect discrepancies between independently executed paths. A disagreement gives a concrete case to reduce. The parity harness exercises overlapping target subsets, since targets differ in the types, ABI shapes, and host facilities they can represent.

## 96-core AWS burn-in

### AWS Run 4

Run 4 tested commit `2c93bfc` on an AWS `c8id.24xlarge` with **96 vCPU and 192 GB RAM**. It ran for **20m 34s** and cost **about $1.82**. It used stable Rust throughout and recorded **`unique_bugs: 0` across all 10 live targets**. [Burn-in driver](../../burnin/run_bigbox.sh)

| Workload | Observed result |
| --- | --- |
| Concurrent runtime | **687,291,018** operations, zero races or leaks. [Harness](../../crates/sal-burnin/src/concurrency.rs) |
| Hostile input | **20,295,547** parser, checker, and IR inputs, zero crashes. [Harness](../../crates/sal-burnin/src/hostile.rs) |
| Decimal128 | **1,629,936** oracle operations, zero bugs. [Decimal workload](../../crates/sal-burnin/src/bigdec.rs) |
| JIT, WASM, and AOT | **142,296** differential JIT programs, **92,386** WASM runs, and **5,049** native AOT binaries, zero bugs. [Execution](../../crates/sal-burnin/src/diff_exec.rs) · [Native AOT parity](../../crates/sal-burnin/src/diff_aot_parity.rs) |
| Host emitters | **4,380 each** for C11, Rust, and Swift 6, **2,192** Kotlin/JVM runs, and **2,019** JS/V8 runs, zero bugs. [Host parity](../../crates/sal-burnin/src/diff_emit_parity.rs) |
| GPU | **12,936/12,936** live WGSL shaders on Mesa LavaPipe Vulkan, with full-`i64` oracle value parity and zero bugs. [GPU workload](../../crates/sal-burnin/src/diff_wgsl.rs) |
| PLC | **842/842** live Structured Text binaries, translated by `iec2c`, compiled by `cc`, and executed with `VAR_IN_OUT` propagation of `SAL_FAULT`. Zero bugs. [PLC parity tests](../../crates/sal-burnin/tests/cross_target_parity.rs) |
| Symbol graph | **34,541** edits on **50k-symbol** SACE graphs, with **35.9 ms p50**, **65.6 ms p99**, and zero bugs. [SACE stress harness](../../crates/sal-burnin/src/sace_stress.rs) |
| Integration | **37/37** stable Phase 0 integration tests passed across all **15/15** active non-nightly toolchains. [Burn-in driver](../../burnin/run_bigbox.sh) |

Under 96-core load, **37/38** Apalache checks finished with `NoError` within Run 4's **360 s** cap. That includes every check for `sal_allocator_budget` at depth 5 and `sal_compiler_scheduler` at depth 4.

The `sal_gpu_shader` check for `InvBoundedFuel` reached the cap under load. A dedicated Apalache run had already returned `NoError` at depth 6 for that invariant. Neither run reported a violation. [Bounded-check harness](../../burnin/quint_burnin.sh) · [GPU model](../../models/sal_gpu_shader.qnt)

## What Runs 1–4 Taught Us

Run 1 logged **43 bug entries**. Wave 5 caught **11** issues through wider oracles and red-team review. Run 4 found **zero** bugs across its executed workloads. Each layer exposed failures the others had missed.

### Exercise the real execution paths

- **Machine scale.** ASLR on a 96-core, 192 GB instance exposed an x86_64 Cranelift panic from a 32-bit relocation overflow. Smaller machines had missed it.
- **Real toolchains.** Running through `naga` and LavaPipe, `matiec` and `iec2c`, `kotlinc`, `swiftc`, and GCC exposed target-specific failures. Examples include Kotlin's `Long.MIN_VALUE` case, PLC `END_STRUCT;` syntax, a `naga` struct-field pointer panic, and GCC's `-Wmaybe-uninitialized` warning.

### Check more than the return value

- **Wider oracles.** Formatter round trips, SACE insertion-order checks, and fault parity found silent failures in seconds after more than 30,000 happy-path programs had missed them. A formatted `(1 + 2) * 3` evaluated to `7`, eight emitted targets drifted with SACE insertion order, and Structured Text silently overflowed. [Round-trip and determinism harness](../../crates/sal-burnin/src/quality_suites/roundtrip.rs) · [Fault workload](../../crates/sal-burnin/src/diff_faults.rs)
- **Blind three-stage red-team review.** Before Run 4, review caught WGSL named-argument reordering around `edit`, wrapper name collisions, checked-cast overflow parity issues, and issues with Quint's 40-step simulation bounds.
- **Fuzzing budget.** In these runs, pure random fuzzing surfaced bugs within **30–120 s**. About **10 minutes on 96 cores** was the practical sweet spot. Widening what the oracle checked yielded more findings than running the same generator for hours.

### Change the model encoding first

Dynamic `.indices()` and maps nested inside map keys drove up solver cost. Rewriting those encodings and running independent invariants in parallel brought checks for `sal_allocator_budget` at depth 5 and `sal_compiler_scheduler` at depth 4 from **over 35-minute timeouts** to **28–76 s**. [Allocator encoding](../../models/bmc/sal_allocator_budget.qnt) · [Scheduler encoding](../../models/bmc/sal_compiler_scheduler.qnt)

### Read each result at its verification boundary

- **Theorems** establish properties under the hypotheses of the Lean model.
- **Bounded checks and simulations** cover configured depths and sampled traces, respectively.
- **Live execution** counts completed workloads and discrepancies the harness could observe.

### Keep zero bugs in scope

Run 4 gives evidence for the tested Phase 0 core and the portions of the 10-target pipeline that actually ran. Untested inputs remain outside that evidence. **Phase 1+ (planned)** features such as closures, cancellation, and I/O will need their own model and execution coverage. [Concurrency](CONCURRENCY.md) · [Roadmap](../ROADMAP.md)
