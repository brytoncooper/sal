<div align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo/sal-apollo-banner-dark.svg" />
    <img src="assets/logo/sal-apollo-banner-light.svg" alt="SAL — Symbol-Addressed Language" width="720" />
  </picture>
</div>

<div align="center">

**Zero files · Zero GC · Zero `'a` lifetimes · Zero legacy baggage · 10 targets**

[![10 compilation targets](https://img.shields.io/badge/targets-10-D86036?style=flat-square)](#how-one-core-reaches-10-targets)
[![Phase 0 complete](https://img.shields.io/badge/Phase_0-complete-477F91?style=flat-square)](docs/ROADMAP.md#phase-0-foundation-and-verification)
[![Lean 4 and Apalache](https://img.shields.io/badge/verified-Lean_4_%2B_Apalache-C99536?style=flat-square)](#verified-by-numbers)
[![AWS Run 4 burn-in across 10 live targets](https://img.shields.io/badge/AWS_Run_4-0_bugs_%C2%B7_10_live_targets-D86036?style=flat-square)](docs/explanation/FORMAL_VERIFICATION.md#aws-run-4)
[![MIT License](https://img.shields.io/badge/license-MIT-171B20?style=flat-square)](LICENSE)

[Quick start](#quick-start) · [Architecture](#how-one-core-reaches-10-targets) · [Scorecard](#verified-by-numbers) · [Docs](docs/README.md) · [Roadmap](docs/ROADMAP.md)

</div>

## Why SAL

SAL keeps cents and milliseconds distinct, checks secret flow at covered sinks, and limits a contract-preserving body edit to one symbol. The typed symbol graph carries identity and dependencies. A `.sal` text projection is how you read and run examples with today's CLI.

```bash
cargo run -p sal-cli -- run examples/bank.sal transferDemo 1000 250
```

The JIT prints `transferDemo([1000, 250]) = 250`.

> [!NOTE]
> **Phase 0 is complete.** The compiler core, prototype CLI, and 10 compilation targets are available in this repository. Language coverage varies by target. Stdlib v1, integrated editor tooling, and packaged platform bridges are planned. [Roadmap](docs/ROADMAP.md)

### Phase 0 example

This complete projection defines a nominal unit and changes a balance through an exclusive `edit` parameter. Save it as `credit.sal` and run `cargo run -p sal-cli -- check credit.sal`.

```sal
unit Cents: Int

record Account
  balance: Cents
end

function credit(edit account: Account, amount: Cents) returns Cents
  effects none
do
  account.balance = account.balance + amount
  return account.balance
end
```

### Phase 1 (planned)

These sketches show the intended syntax. Functions remain pure by default. A `match` can return a value, and lowercase `item` is an opaque type parameter. The sort closure supplies the ordering. The design caches the compiled specialization in SACE using the concrete types and dependency contracts.

```sal
function first(items: List<item>) returns Option<item>
  return items.first()
end

function transferMessage(outcome: TransferStatus) returns String
  return match outcome
    case Applied
      "applied"
    case InvalidAmount
      "invalid amount"
    case InsufficientFunds
      "insufficient funds"
  end
end

function rankTransfers(big: List<Transfer>) returns List<Transfer>
  let compareByTotal = function(left: Transfer, right: Transfer) returns Bool
    return left.total < right.total
  end
  return sort(big, by: compareByTotal)
end
```

## How one core reaches 10 targets

```mermaid
flowchart LR
    symGraph["Typed symbols · SalStore v1"] --> checkedCore["Checked core · canonical IR"]
    checkedCore --> nativeTargets["Cranelift JIT · Native AOT · WASM 1.0"]
    checkedCore --> hostTargets["C11 · Rust · Swift 6 · Kotlin/JVM · JavaScript"]
    checkedCore --> deviceTargets["WebGPU WGSL · IEC 61131-3 Structured Text"]
    classDef slate fill:#171B20,color:#F4EBD9,stroke:#477F91
    classDef cream fill:#F4EBD9,color:#171B20,stroke:#C99536
    class symGraph,checkedCore slate
    class nativeTargets,hostTargets,deviceTargets cream
```

WGSL covers a compute subset. Managed hosts such as the JVM and JavaScript engines can still run their own garbage collectors.

## SAL vs. Rust, Go, and C/C++

| | SAL | Rust | Go | C / C++ |
| --- | --- | --- | --- | --- |
| Compilation inputs | Typed symbols and stored dependencies | Source modules and crates | Source packages | Translation units |
| Memory | Mutable Value Semantics, copy-on-write, deterministic drops | Ownership, borrows, deterministic drops | Tracing GC | Manual management and C++ RAII |
| Lifetime annotations | None | Elided where possible, explicit where needed | None | No borrow lifetime annotations |
| Decimal values | Built-in `Decimal` (Decimal128) | Library types | Library types | Toolchain or library types |
| Effect boundaries | Checked per-function budget | Library or application policy | Library or application policy | Library or application policy |
| Incremental work | One symbol when its stored contract holds | Incremental compiler queries | Package build cache | Translation units and build cache |

## Verified by numbers

**AWS Run 4** tested commit `2c93bfc` on a `c8id.24xlarge` (96 vCPU, 192 GB RAM). It took **20m 34s**, cost **about $1.82**, and used stable Rust throughout. The harness recorded **`unique_bugs: 0` across all 10 live targets**. [Run details and scope](docs/explanation/FORMAL_VERIFICATION.md#aws-run-4)

| Evidence | Result |
| --- | --- |
| Runtime and hostile inputs | **687,291,018** concurrent ops with zero races or leaks. **20,295,547** parser, checker, and IR inputs with zero crashes. |
| Arithmetic and compiled execution | **1,629,936** Decimal128 oracle ops. **142,296** JIT programs, **92,386** WASM runs, and **5,049** native AOT binaries. |
| Host emitters | **4,380 each** for C11, Rust, and Swift 6. **2,192** Kotlin/JVM and **2,019** JS/V8 runs. |
| GPU and PLC | **12,936/12,936** live WGSL shaders on Mesa LavaPipe Vulkan with full-`i64` oracle value parity. **842/842** live Structured Text binaries with `SAL_FAULT` propagation. |
| Symbol graph | **34,541** edits on 50k-symbol SACE graphs. **35.9 ms p50**, **65.6 ms p99**. |
| Stable integration | **37/37** Phase 0 tests passed across **15/15** active non-nightly toolchains. |
| Lean 4 | **12/12** proof suites and **21/21** oracle checks in 27 s, with zero `sorry`, `admit`, or custom axioms. Compiled batch oracle handled **10,003 queries in 22 ms**. |
| Quint and Apalache | **7/7** models, **1.12M** simulation traces, and **12/12** planted bugs caught. **38/38** bounded checks returned `NoError` across verified runs, including **37/38** within Run 4's cap. |

The execution oracle compares checked AST interpretation, an executable Lean specification, independent Decimal128 arithmetic and target results, and metamorphic checks. [Oracle design](docs/explanation/FORMAL_VERIFICATION.md#four-layers-compare-execution)

## Quick start

From a SAL checkout with Rust 1.96 or later, check the ledger, run an entry point, build a WASM module and its JavaScript loader (`bank.wasm.mjs`), or print Structured Text.

```bash
cargo run -p sal-cli -- check examples/bank.sal
cargo run -p sal-cli -- run examples/bank.sal transferDemo 1000 250
cargo run -p sal-cli -- build --target wasm examples/bank.sal -o bank.wasm
cargo run -p sal-cli -- emit st examples/plc_interlock.sal
```

## Documentation map

| What you need | Start here |
| --- | --- |
| Find a path | [Documentation hub](docs/README.md) |
| Learn by doing | [Run the ledger](docs/tutorials/FIRST_PROGRAM.md) |
| Build for a target | [Multi-target build guide](docs/guides/MULTI_TARGET.md) |
| Understand the design | [Philosophy](docs/explanation/PHILOSOPHY.md) · [Concurrency](docs/explanation/CONCURRENCY.md) · [Formal verification](docs/explanation/FORMAL_VERIFICATION.md) |
| Look up a rule | [Cheat sheet](docs/reference/CHEATSHEET.md) · [Language spec](docs/reference/SPEC.md) · [Symbol-store contract](docs/reference/SYMBOL_STORE_CONTRACT.md) · [UI and HMI architecture](docs/reference/UI_AND_HMI_ARCHITECTURE.md) · [Apollo brand and logo kit](docs/reference/BRAND.md) |
| See what's planned | [Roadmap](docs/ROADMAP.md) |
