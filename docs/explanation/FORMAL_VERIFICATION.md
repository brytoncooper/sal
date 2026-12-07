<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# How SAL verifies its core

**Phase 0 (live).** SAL checks its core at three levels. Lean 4 proves properties of the formal semantics, Quint and Apalache exercise state machines, and an execution oracle compares real implementations. The [Phase 0 scorecard](../../README.md#verified-by-numbers) records the run results below.

## Lean 4 defines what must hold

The Phase 0 scorecard counts **12 proof suites** with **zero `sorry`, `admit`, or custom axioms**. Theorems establish unbounded properties under the formal model's hypotheses. For example, the memory model proves that copy-on-write preserves deep-copy value semantics. The lowering proof relates execution of modeled erased SAL to the modeled WASM stack machine. These properties give implementers an explicit refinement target. [Proof entry point](../../proofs/SAL.lean) · [MVS](../../proofs/SAL/MvsMemory.lean) · [WASM refinement](../../proofs/SAL/CodegenRefinement.lean)

Lean's executable specification also provides a native batch oracle. The scorecard records **10,003 queries in 22 ms** for the compiled native oracle in the Phase 0 run. That timing measures the batch evaluation, and proof checking is a separate step. [Lean verification harness](../../burnin/lean_verify.sh) · [Batch oracle](../../proofs/SAL/BatchOracleMain.lean)

## Quint and Apalache explore failure states

The seven Quint models cover allocator budgets, capability use, hot-swap, message interleaving, compiler scheduling, decimal frame lifetimes, and GPU shaders. Apalache returned **`NoError` on 7/7 models and 38/38 named-invariant checks** at the configured depths. The burn-in harness defaults to six steps, with five for the allocator and four for the compiler scheduler using finite encodings at those bounds. [Bounded-check configuration](../../burnin/quint_burnin.sh)

Quint simulation recorded **1.12 million traces** and caught **12/12 planted negative bugs**. The negative cases make the checks demonstrate a real failure. For example, retiring a still-pinned artifact violates code lifetime, and a replay bug violates at-most-once execution. A simulation count describes sampled choices. Apalache's result covers the configured encoding and depth. [Model checks and bug seeds](../../models/check.sh) · [Premature-retirement bug](../../models/sal_hotswap_bug.qnt) · [Replay bug](../../models/sal_dst_interleaving_bug.qnt)

## Four layers compare execution

| Layer | What it checks |
| --- | --- |
| 1 · Checked AST | `sal-interp` evaluates checked programs directly and supplies a reference for compiled execution. [Interpreter](../../crates/sal-burnin/src/sal_interp.rs) |
| 2 · Executable specification | The Lean batch oracle supplies an independent executable reference for supported operations. [Batch evaluator](../../proofs/SAL/BatchOracleMain.lean) |
| 3 · Independent arithmetic and target voting | Python Decimal128 reference arithmetic and parity across the ten target paths check results in their covered subsets. [Python Decimal oracle test](../../crates/sal-burnin/tests/sal_interp_oracle.rs) · [Target parity](../../crates/sal-burnin/tests/cross_target_parity.rs) |
| 4 · Transformations and reproducibility | Metamorphic tests compare related programs. The scorecard records 8/8 emitted artifacts byte-identical under reversed SACE insertion order and 128/128 formatter round trips with execution parity. [Metamorphic checks](../../crates/sal-burnin/src/metamorphic.rs) · [Determinism and round-trip harness](../../crates/sal-burnin/src/quality_suites/roundtrip.rs) |

Agreement gives a way to detect discrepancies between independently executed paths. A disagreement gives a concrete case to reduce. The parity harness exercises overlapping target subsets, since targets differ in the types, ABI shapes, and host facilities they can represent.

## 96-core AWS burn-in

The scorecard records an AWS `c8id.24xlarge` run with 96 cores. Workloads used different oracles and toolchains. [Recorded scorecard](../../README.md#verified-by-numbers) · [Burn-in driver](../../burnin/run_bigbox.sh)

| Workload | Recorded count |
| --- | --- |
| Concurrent runtime stress | 207.9M operations exercising decimal handles, pools, and copy-on-write collections. [Harness](../../crates/sal-burnin/src/concurrency.rs) |
| Hostile input | 5.76M parser, checker, and IR inputs. [Harness](../../crates/sal-burnin/src/hostile.rs) |
| Arithmetic and direct execution | 385,812 Decimal128 operations, 33,682 JIT programs, 21,611 WASM runs. [Execution workload](../../crates/sal-burnin/src/diff_exec.rs) |
| Host compilation and execution | 1,129 each for Native AOT, C11, Rust, and Swift. 544 each for Kotlin and JavaScript. [Host parity workload](../../crates/sal-burnin/src/diff_emit_parity.rs) |
| GPU and PLC | 1,531 live Vulkan WGSL shaders and 226 `iec2c` Structured Text translations. A separate run observed 28/28 expected `iec2c` fault traps. [GPU workload](../../crates/sal-burnin/src/diff_wgsl.rs) · [PLC parity test](../../crates/sal-burnin/tests/cross_target_parity.rs) |

These are observed workload counts. Extending the language or enabling a new target construct calls for evidence at the corresponding model and implementation boundaries. **Phase 3 (planned)** brings application task replay and integrated hot-swap on top of the current models and harnesses. [Concurrency](CONCURRENCY.md) · [Roadmap](../ROADMAP.md)
