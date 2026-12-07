# SAL — Symbol-Addressed Language

SAL is a statically checked, zero-GC language built around SACE's symbol graph. Write a checked core once and compile it for servers, browsers, mobile hosts, GPU compute, or industrial controllers.

**Phase 0 is the working compiler and verification foundation.** The checker, command-line prototype, SACE adapter library, and 10 compilation targets are in the repository. The application standard library, integrated developer tools, and production host bridges are on the [roadmap](docs/ROADMAP.md).

## Why SAL exists

SAL starts with value semantics, explicit effects, and symbol-level compilation. Its language rules are independent of legacy C headers, null pointers, signed-overflow behavior, and ABI conventions. Text projections are useful for reading, editing, and exchange. They never determine what a name means or the order in which code must compile.

- **Pure by default.** A function with an empty effect budget cannot perform host I/O. Functions with effects declare them with `effects [...]`, and the checker enforces those budgets across calls.
- **Predictable ownership.** Change values with `edit` and transfer them with `take`. SAL uses deterministic drops and needs neither tracing GC pauses nor `'a` lifetime annotations.
- **Checked arithmetic.** Integers do not silently wrap. `Decimal` uses exact base-10 `Decimal128` for supported operations, so decimal amounts avoid binary floating-point drift. Nominal units distinguish values such as `Cents` and `Millis`.
- **Tracked obligations and secrets.** A linear `must` resource must be consumed or transferred exactly once. The checker blocks `Secret<T>` values from flowing into covered `log`, `net`, `io`, `ffi`, and `hw` sinks.
- **100% symbol-addressed.** A body-only edit that preserves the contract has an $O(1)$ compilation work set on SACE, measured in symbols. The compiler still checks and lowers the edited body. Contract changes also invalidate affected callers.

## How one core reaches 10 targets

Mutable Value Semantics (MVS) gives the checker three ways to reason about access at every call boundary.

| Mode | What the callee can do |
| --- | --- |
| `read` | Inspect the value, with immutable access by default |
| `edit` | Change the caller's value through exclusive access for the call |
| `take` | Move ownership into the callee, including any linear obligation |

Transparent copy-on-write (CoW) preserves independent value semantics. The runtime can reuse storage when it is uniquely owned and copies shared storage before mutation. Scope exit drops owned values deterministically. `Pool<Node>` and generational `Id<Node>` handles represent trees and cyclic graphs without tracing collectors or escaping mutable references. The generation check rejects stale handles when a slot is reused.

Each symbol carries a stable ID, its checked contract, and resolved dependency edges. The versioned [`SalStore` v1 contract](docs/SYMBOL_STORE_CONTRACT.md) defines the boundary with SACE. The compiler can fetch a callee's contract directly and reuse artifacts keyed by the body, contract, and referenced contracts. Canonical ordering keeps emitted output independent of declaration and graph insertion order.

The compiler's backends lower a shared checked AST into each target's representation. The formal pipeline checks and erases expressions into a small IR. Lean proves that lowering this IR to the modeled WASM machine preserves results, effects, and live caller frames. Differential execution checks the implemented backends on the features each supports. [WASM refinement proof](proofs/SAL/CodegenRefinement.lean)

| Compilation target | Where it fits |
| --- | --- |
| Cranelift JIT | In-memory native execution for development and testing |
| Native AOT | Native object code for linking into host programs |
| WASM 1.0 | Sandboxed execution in browsers and other WASM hosts |
| C11 | C toolchains, embedded integration, and host FFI |
| Rust | Integration with Rust host code |
| Swift 6 | Swift hosts and a path to iOS integration |
| Kotlin/JVM | JVM hosts and a path to Android integration |
| JavaScript/V8 | JavaScript hosts, with V8 exercised in burn-in |
| WGSL | WebGPU compute, exercised through Vulkan in burn-in |
| IEC 61131-3 PLC Structured Text (ST) | Industrial control logic and PLC toolchains |

Target support varies by construct. For example, the WGSL determinism probes use portable `Int32` arithmetic. Mobile bindings, browser orchestration, and embedded/PLC runtime packaging are Phase 3 work. Managed hosts can still run their own collectors. SAL's memory model needs no tracing collector of its own.

## What SAL looks like

### Phase 0 syntax you can use today

This pure ledger entry point calls `applyTransfer` with exclusive access to each account for the duration of the call. `Cents` makes the amount and account balances share a checked unit. [Complete ledger example](examples/bank.sal)

```sal
function transferDemo(initialBalance: Int, amount: Int) returns Int
  effects none
do
  let mut checking = Account(accountId: 1, balance: initialBalance Cents)
  let mut savings = Account(accountId: 2, balance: 0 Cents)
  let status = applyTransfer(edit checking, edit savings, amount Cents)
  if status != 0
    return status
  end
  return savings.balance as Int
end
```

Phase 0 also accepts an omitted effect clause for pure functions. It uses `do ... end` function bodies, `let mut` for mutable locals, and statement-form `match`.

### Phase 1 language design

The planned syntax makes the pure default idiomatic, removes the standalone `do`, uses `var` for mutable bindings, and lets `match` and `if` yield values. This sketch shows the intended shape. Run the Phase 0 example above with the current compiler.

```sal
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
```

Phase 1 also adds closures and Gleam-style lowercase opaque type parameters. A signature such as `function singleton(value: item) returns List<item>` can describe a helper that stores its opaque `item` in a list. Closures can supply type-specific behavior explicitly, with captures checked under the same ownership and effect rules. Built-in generic containers and explicit functions cover these use cases with no trait solver. The plan is to specialize by concrete type and cache the result in SACE.

## Threads, tasks, and async

Independent pure calls (`effects none`) are data-race-free under SAL's access rules and deterministic for the same inputs. An exclusive `edit` still requires independent writable values when calls run in parallel. MVS prevents shared mutable aliases across task boundaries while allowing the runtime to share backing storage safely.

Phase 3 brings scoped tasks and channels with a replayable scheduler. The design uses the same function syntax for synchronous computation and work that can suspend. [`sal_dst_interleaving.qnt`](models/sal_dst_interleaving.qnt) models seeded interleavings and message faults. [`sal_hotswap.qnt`](models/sal_hotswap.qnt) models epoch-pinned calls and safe retirement of replaced code. See [Concurrency](docs/CONCURRENCY.md) for the model boundaries and [Roadmap](docs/ROADMAP.md#phase-3--structured-concurrency-and-platform-bridges) for the runtime plan.

## Verified by numbers

The Phase 0 burn-in ran on a **96-core AWS `c8id.24xlarge`**. These are observed results for the tested programs and invariants. The proof suites and bounded checks have their own scopes.

| Evidence | Phase 0 result |
| --- | --- |
| Lean 4 | **12 proof suites**, **0 `sorry`**, **0 `admit`**, **0 custom axioms**. The compiled native spec oracle processed **10,003 queries in 22 ms**. |
| Quint and Apalache | **7/7 state-machine models checked**, **38/38 named-invariant bounded checks returned `NoError`**. `sal_allocator_budget` reached depth **5** in **206.8 s** and `sal_compiler_scheduler` reached depth **4** in **72.1 s**. |
| Simulation and planted faults | **1.12M Quint simulation traces**, **12/12 planted negative bugs caught**. |
| Concurrent stress | **207.9M operations**, with **0 races or leaks observed**. |
| Hostile inputs | **5.76M parser, checker, and IR inputs**, with **0 crashes**. |
| Decimal cross-check | **385,812 `Decimal128` operations** checked against the exact oracle and independently against Python's IEEE 754-2008 `decimal`. |
| Execution and translation | **33,682 JIT programs**, **21,611 WASM runs**, **1,531 live WGSL shaders** on Vulkan (Mesa LavaPipe), **1,129 each** of AOT, C11, Rust, and Swift binaries, **544 each** of Kotlin and JS runs, and **226 `iec2c` PLC ST translations**. |
| SACE graph stress | **8,659 edits** on **50k-symbol** SACE graphs. |
| Run 3 outcome | **0 compiler or runtime bugs observed across the core invariants exercised**. |

### The four-layer oracle

1. The direct [checked-AST interpreter](crates/sal-burnin/src/sal_interp.rs) (`sal-interp`) supplies reference behavior without backend lowering.
2. The [compiled Lean 4 batch oracle](proofs/SAL/BatchOracleMain.lean) evaluates queries against the executable specification.
3. The independent Python `Decimal128` cross-check and 10-target cross-backend voting compare numeric results and backend behavior on supported cases.
4. The [metamorphic suite](crates/sal-burnin/src/metamorphic.rs) checks properties across related programs. The [determinism and round-trip suite](crates/sal-burnin/src/quality_suites/roundtrip.rs) found byte-identical output across all **8 emitted targets** in its SACE insertion-order probes, plus **128/128 formatter round trips** with parity.

## Quick start

Run these from a SAL checkout with the Rust toolchain specified in [`Cargo.toml`](Cargo.toml). The Phase 0 CLI accepts `.sal` text projections as input. The [`sal-sace` adapter library](crates/sal-sace/src/lib.rs) supports in-memory import and graph-scoped validation separately.

```bash
cargo run -p sal-cli -- check examples/bank.sal
cargo run -p sal-cli -- run examples/bank.sal transferDemo 1000 250
cargo run -p sal-cli -- bench examples/bank.sal transferDemo 1000 250

cargo run -p sal-cli -- build --target native examples/bank.sal -o bank.o
cargo run -p sal-cli -- build --target wasm examples/bank.sal -o bank.wasm
cargo run -p sal-cli -- emit c examples/plc_interlock.sal
cargo run -p sal-cli -- emit st examples/plc_interlock.sal
```

`run` and `bench` invoke scalar integer entry points through the native JIT. `build` writes a native object for linking or a WASM module with a JavaScript loader. `emit` writes source to standard output and accepts `c`, `rust`, `swift`, `kotlin`, `js`, `st`, and `wgsl`. Compiling or deploying that source uses the target's own toolchain.

- [Philosophy](docs/PHILOSOPHY.md) and [Roadmap](docs/ROADMAP.md)
- [Language specification](docs/SPEC.md), [Syntax cheat sheet](docs/SAL_CHEATSHEET.md), and [Symbol-store contract](docs/SYMBOL_STORE_CONTRACT.md)
- [Verification development notes](docs/FORMAL_VERIFICATION.md) and [UI and industrial HMI design](docs/UI_AND_HMI_ARCHITECTURE.md)
