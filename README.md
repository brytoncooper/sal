<div align="center">

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/logo/png/sal-apollo-banner-dark.png" />
  <source media="(prefers-color-scheme: light)" srcset="assets/logo/png/sal-apollo-banner-light.png" />
  <img alt="SAL — Symbol-Addressed Language" src="assets/logo/png/sal-apollo-banner-dark.png" width="100%" />
</picture>

<br />
<br />

![Targets: 10](https://img.shields.io/badge/Targets-10-D86036?style=for-the-badge)
![Lean 4: 12 Suites · 0 sorry](https://img.shields.io/badge/Lean_4-12_Suites_%C2%B7_0_sorry-477F91?style=for-the-badge)
![Apalache: 7/7 · 38/38 NoError](https://img.shields.io/badge/Apalache-7%2F7_%C2%B7_38%2F38_NoError-477F91?style=for-the-badge)
![Burn-In: 207.9M Ops · 0 Invariant Breaks](https://img.shields.io/badge/Burn--In-207.9M_Ops_%C2%B7_0_Invariant_Breaks-C99536?style=for-the-badge)
![License: MIT](https://img.shields.io/badge/License-MIT-171B20?style=for-the-badge)

<br />

**[Why SAL](#why-sal)** · **[Architecture](#how-one-core-runs-everywhere)** · **[Code](#what-sal-looks-like)** · **[Concurrency](#multithreading--deterministic-concurrency)** · **[Scorecard](#verified-by-numbers)** · **[Quick Start](#quick-start)** · **[Docs](#documentation)** · **[Brand](docs/BRAND.md)**

</div>

---

## Why SAL

A ledger should know cents from milliseconds. A secret should fail to type-check at a log sink. A one-function edit should be a one-symbol build.

Rust can make you spell out `'a` lifetimes. Go, Java, and JavaScript bring collectors. C and C++ leave room for undefined behavior. Then you still have to carry the same business rules from a server to a browser, a phone, a GPU, or a controller.

SAL starts with checked values and a symbol graph. It specifies core laws in Lean 4 and models state transitions in Quint and Apalache, then puts its compiler and runtime through 96-core burn-in. A source file is a text projection you can read and exchange. Symbol identity, dependencies, and compilation order come from the graph.

> [!NOTE]
> **Phase 0 is live in this repository.** The compiler core, 10 compilation targets, formal verification foundation, and prototype CLI are available today. Stdlib v1, integrated LSP and CLI tooling, and platform bridges are on the [roadmap](docs/ROADMAP.md).

| Feature | SAL | Rust | Go | C / C++ |
| --- | --- | --- | --- | --- |
| Code storage | Typed symbol graph | Source files | Source files | Source files |
| Memory model | MVS, copy-on-write, generational `Pool` | Ownership and borrows | Tracing GC | Manual management, with RAII in C++ |
| Lifetime annotations | No `'a` syntax | Elided where possible, explicit where needed | No explicit annotations | No borrow lifetime annotations |
| Decimal money | Built-in `Decimal` (Decimal128) | External decimal types | External decimal types | Toolchain or library types |
| Linear obligations | `must` tracks consumption or transfer | Moves and drops | Explicit cleanup or `defer` | Manual cleanup or C++ RAII |
| Secret flow | `Secret<T>` checked at covered sinks | Application or library policy | Application or library policy | Application or library policy |
| Pure by default | Checked `effects` budget | No general purity budget | No general purity budget | No general purity budget |
| Incremental body edit | $O(1)$ symbols when the contract holds | Crate builds with incremental queries | Package build cache | Translation units and build cache |
| Core verification in this repo | Lean 4 proofs and 7/7 Apalache models | — | — | — |

---

## How one core runs everywhere

```mermaid
flowchart LR
    symGraph["Typed Symbol Graph<br/>(SACE / SalStore)"] --> core["Checked Core & Canonical IR"]
    core --> oracle["4-Layer Oracle<br/>sal-interp · Lean 4 · Python / 10-Target Parity · Metamorphic"]
    core -.-> models["Quint / Apalache<br/>Bounded model checking"]
    class models cream
    core --> native["Native & Sandboxed<br/>Cranelift JIT · Native AOT · WASM 1.0"]
    core --> hosts["Host Ecosystems<br/>C11 · Rust · Swift 6 · Kotlin/JVM · JS/V8"]
    core --> compute["GPU & Industrial<br/>WebGPU WGSL · IEC 61131-3 PLC ST"]
    classDef slate fill:#171B20,color:#F4EBD9,stroke:#477F91
    classDef teal fill:#477F91,color:#F8F7F4,stroke:#477F91
    classDef cream fill:#F4EBD9,color:#171B20,stroke:#C99536
    class symGraph,core slate
    class oracle teal
    class native,hosts,compute cream
```

Apalache checks state-machine models alongside the execution oracles detailed in the [scorecard](#verified-by-numbers). Backend support varies by construct. WGSL, for instance, exercises a portable compute subset, and managed hosts can still run their own collectors.

- **Mutable Value Semantics.** `read` is immutable, `edit` grants exclusive access for the call, and `take` moves ownership. Copy-on-write reuses uniquely owned storage, drops are deterministic, and `Pool<Node>` with generational `Id<Node>` handles cycles and rejects stale handles.
- **Obligations and effects are checked.** A `must` value is consumed or transferred exactly once. `Secret<T>` blocks flow to covered `log`, `net`, `io`, `ffi`, and `hw` sinks, and `effects` caps what callees may do.
- **One body edit, one symbol.** SACE stores resolved edges and contracts behind [SalStore v1](docs/SYMBOL_STORE_CONTRACT.md). A contract-preserving body edit has an $O(1)$ symbol work set. The compiler still checks and lowers that body, and contract changes can invalidate callers.
- **A small core with explicit rules.** Checked overflow, nominal units, explicit behavior arguments, and the Phase 1 generics design require no trait solver. See the [design philosophy](docs/PHILOSOPHY.md) and [modeled WASM refinement proof](proofs/SAL/CodegenRefinement.lean).

### How one core reaches 10 targets

| Target tier | Compilation paths |
| --- | --- |
| Native & sandboxed | Cranelift JIT · Native AOT · WASM 1.0 |
| Host ecosystems | C11 · Rust · Swift 6 · Kotlin/JVM · JavaScript/V8 |
| GPU & industrial | WebGPU WGSL · IEC 61131-3 PLC Structured Text |

---

## What SAL looks like

### Phase 0 syntax you can use today

The transfer below comes from [the runnable ledger](examples/bank.sal). Its two `edit` parameters require exclusive access, and `Cents` keeps amounts and balances in the same unit. The receipt extension shows current checker syntax for base-10 decimals, linear transfer, and secret-bearing values.

```lua
unit Cents: Int

record Account
  accountId: Int
  balance: Cents
end

function applyTransfer(edit from: Account, edit to: Account, amount: Cents) returns Int
  effects none
  requires from.accountId != to.accountId
  ensures from.balance + to.balance == old(from.balance) + old(to.balance)
do
  if amount <= 0 Cents
    return -1
  else if from.balance < amount
    return -2
  end

  from.balance = from.balance - amount
  to.balance = to.balance + amount
  return 0
end

-- Checker example: return the receipt to transfer its linear obligation.
must record Receipt
  total: Decimal
  authorization: Secret<Int>
end

function makeReceipt(subtotal: Decimal, fee: Decimal, authorization: Secret<Int>) returns Receipt
do
  let receipt = Receipt(total: subtotal + fee, authorization: authorization)
  return receipt
end
```

### Phase 1 language design

**Target syntax.** Expression-valued `match` and closures are planned. Lowercase `item` is an opaque type parameter inferred from the signature. The compiler plan specializes for concrete types and caches the specialization in SACE. The sort call uses a closure for the ordering and can reuse cached compiled code.

```lua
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

The Phase 1 roadmap specifies the language direction. Collection access, closure spelling, and the sort signature above illustrate the intended ergonomics.

---

## Multithreading & deterministic concurrency

**Independent pure calls are data-race-free by construction under SAL's access rules.** MVS prevents shared mutable aliases, so parallel calls that use `edit` need disjoint writable values. Copy-on-write lets independent values share backing storage until a write.

**Phase 3 adds scoped tasks, channels, and replayable deterministic simulation testing (DST)** with zero function coloring in the design. [`sal_dst_interleaving.qnt`](models/sal_dst_interleaving.qnt) models seeded interleavings and message faults. [`sal_hotswap.qnt`](models/sal_hotswap.qnt) models epoch-pinned calls and safe retirement of replaced code. [Concurrency design](docs/CONCURRENCY.md)

---

## Verified by numbers

Phase 0 results include a **96-core AWS `c8id.24xlarge` burn-in**. Stress counts describe observed runs. Lean proofs and Apalache bounded checks apply to their specified models.

| Evidence | Measured result |
| --- | --- |
| **Lean 4** | **12 proof suites** · **0 `sorry`** · **0 `admit`** · **0 custom axioms** · **10,003 native batch-oracle queries in 22 ms** |
| **Quint & Apalache** | **7/7 models** · **38/38 named-invariant checks returned `NoError`** · `sal_allocator_budget` depth **5** in **206.8 s** · `sal_compiler_scheduler` depth **4** in **72.1 s** |
| **Simulation** | **1.12M traces** · **12/12 planted negative bugs caught** |
| **Concurrent stress** | **207.9M operations** · **0 observed races or leaks** · **0 core invariant breaks in Run 3** |
| **Hostile inputs** | **5.76M parser, checker, and IR inputs** · **0 crashes** |
| **Decimal** | **385,812 `Decimal128` operations** · independent Python IEEE 754-2008 `decimal` cross-check |
| **Native, WASM & GPU** | **33,682 JIT programs** · **21,611 WASM runs** · **1,531 live Vulkan WGSL shaders** (Mesa LavaPipe) |
| **Host & PLC** | **1,129 each** AOT/C11/Rust/Swift · **544 each** Kotlin/JS · **226 `iec2c` PLC ST translations** |
| **SACE graphs** | **8,659 edits** on **50k-symbol** graphs |
| **Reproducibility** | **8/8 emitted targets byte-identical** under reversed SACE insertion order · **128/128 formatter round trips** with parity |

The PLC fault regression checks that a nested failure propagates through [`VAR_IN_OUT` fault parameters](crates/sal-codegen/tests/st_faults.rs).

The **four-layer execution oracle** combines:

1. [`sal-interp`](crates/sal-burnin/src/sal_interp.rs) directly evaluates the checked AST.
2. The [Lean 4 native batch oracle](proofs/SAL/BatchOracleMain.lean) runs the executable specification.
3. Python independently cross-checks `Decimal128`, and 10-target voting compares supported backend cases.
4. The [metamorphic oracle](crates/sal-burnin/src/metamorphic.rs) checks related programs, alongside [order-independence and formatter round-trip probes](crates/sal-burnin/src/quality_suites/roundtrip.rs).

---

## Roadmap

| Phase | Status | Scope |
| --- | --- | --- |
| **0** | Core implemented | Compiler, 10 targets, formal verification and burn-in |
| **1** | Planned | Expression syntax, typed outcomes, collections, Stdlib v1 |
| **2** | Planned | Integrated CLI, LSP, symbol-addressed packages, native SACE workflow |
| **3** | Planned | Scoped concurrency, replay, hot-swap, platform bridges |
| **4** | Planned | Optimization, flagship apps, packaged public v0.1 |

[Full roadmap](docs/ROADMAP.md)

---

## Quick start

From a SAL checkout, use the Rust toolchain specified in [Cargo.toml](Cargo.toml). The prototype CLI accepts `.sal` projections. The [SACE adapter library](crates/sal-sace/src/lib.rs) supports in-memory import and graph-scoped validation.

```bash
cargo run -p sal-cli -- check examples/bank.sal
cargo run -p sal-cli -- run examples/bank.sal transferDemo 1000 250
cargo run -p sal-cli -- build --target wasm examples/bank.sal -o bank.wasm
cargo run -p sal-cli -- emit st examples/plc_interlock.sal
```

The transfer returns `250`. `run` invokes a scalar entry point through the JIT, `build` writes a WASM module and JavaScript loader, and `emit` prints source for the target's toolchain.

---

## Documentation

| Guide | What it covers |
| --- | --- |
| [**Syntax Cheat Sheet**](docs/SAL_CHEATSHEET.md) | Everyday 6 types, `read`/`edit`/`take` modes, `must`, `effects`, `Secret<T>`, and idiomatic examples |
| [**Language Specification**](docs/SPEC.md) | Canonical standard, grammar, semantics, and `SalStore` v1 execution model |
| [**Design Philosophy**](docs/PHILOSOPHY.md) | Why SAL rejects files, lifetimes, hidden allocations, and legacy baggage |
| [**Formal Verification**](docs/FORMAL_VERIFICATION.md) | Lean 4 proofs, Quint/Apalache models, and the four-layer execution oracle |
| [**Concurrency & DST**](docs/CONCURRENCY.md) | Data-race-free MVS parallelism, scoped tasks, hot-swap, and deterministic simulation |
| [**Symbol-Store Contract**](docs/SYMBOL_STORE_CONTRACT.md) | How `SalStore` v1 integrates with SACE for $O(1)$ body compilation |
| [**UI & Industrial HMI**](docs/UI_AND_HMI_ARCHITECTURE.md) | Cross-platform UI, WebGPU rendering, and zero-`eval()` industrial HMI architecture |
| [**Roadmap**](docs/ROADMAP.md) | Phase 0 through v0.1 public release milestones |
| [**Brand & Logo Kit**](docs/BRAND.md) | Canonical Apollo palette, SVGs, retina PNGs, favicons, and usage guidelines |

---

<div align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo/sal-apollo-mark-dark.svg" />
    <source media="(prefers-color-scheme: light)" srcset="assets/logo/sal-apollo-mark-light.svg" />
    <img alt="SAL Symbol Prism" src="assets/logo/sal-apollo-mark-dark.svg" width="38" />
  </picture>
  <br />
  <br />
  <sub><strong>SAL</strong> — Symbol-Addressed Language · MIT Licensed · Part of the <a href="https://github.com/sace-dev/sace">SACE</a> Apollo ecosystem</sub>
</div>
