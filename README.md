<div align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo/sal-apollo-banner-dark.svg" />
    <img src="assets/logo/sal-apollo-banner-light.svg" alt="SAL — Symbol-Addressed Language" width="720" />
  </picture>
</div>

<div align="center">

**Zero files · Zero GC · Zero `'a` lifetimes · Zero legacy baggage · 10 targets**

[![10 compilation targets](https://img.shields.io/badge/targets-10-D86036?style=flat-square)](#how-one-core-reaches-10-targets)
[![Phase 0 live](https://img.shields.io/badge/Phase_0-live-477F91?style=flat-square)](docs/ROADMAP.md#phase-0-foundation-and-verification)
[![Lean 4 and Apalache](https://img.shields.io/badge/verified-Lean_4_%2B_Apalache-C99536?style=flat-square)](#verified-by-numbers)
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
> **Phase 0 (live).** The compiler core, prototype CLI, and 10 compilation targets are available in this repository. Language coverage varies by target. Stdlib v1, integrated editor tooling, and packaged platform bridges are planned. [Roadmap](docs/ROADMAP.md)

### Phase 0 (live)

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

The Phase 0 scorecard records proof suites, bounded model checks, and observed results. The workload counts include a 96-core AWS `c8id.24xlarge` burn-in. [Verification evidence](docs/explanation/FORMAL_VERIFICATION.md)

| Evidence | Observed result |
| --- | --- |
| Lean 4 | 12 proof suites, zero `sorry`, zero `admit`, zero custom axioms. The native batch oracle answered 10,003 queries in 22 ms. |
| Quint and Apalache | 7/7 models, 38/38 named-invariant checks returned `NoError`. Quint ran 1.12M traces and caught 12/12 planted bugs. |
| Stress and hostile input | 207.9M concurrent operations and 5.76M hostile parser, checker, and IR inputs. |
| Decimal and execution | 385,812 Decimal128 operations, 33,682 JIT programs, 21,611 WASM runs, and 1,531 live Vulkan WGSL shaders. |
| Host emitters and PLC | 1,129 each for AOT, C11, Rust, and Swift. 544 each for Kotlin and JavaScript. 226 `iec2c` Structured Text translations. A separate live fault run observed 28/28 expected `iec2c` traps. [Fault parity test](crates/sal-burnin/tests/cross_target_parity.rs) |
| Reproducibility | 8/8 emitted targets byte-identical under reversed SACE insertion order. 128/128 formatter round trips with parity. |

The four-layer execution oracle compares [checked AST interpretation](crates/sal-burnin/src/sal_interp.rs), the [Lean 4 executable specification](proofs/SAL/BatchOracleMain.lean), independent Python Decimal128 and 10-target parity checks, and [metamorphic checks](crates/sal-burnin/src/metamorphic.rs).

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
