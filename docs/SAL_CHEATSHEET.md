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

# SAL Cheat Sheet (Canonical Reference)

**100% symbol-addressed · zero files · zero GC · zero braces · zero underscores**

## 1. Rules of the Road
- **No files or imports:** Every top-level `unit`, `record`, `choice`, and `function` is an independent symbol stored with its contract and relationships in `SalStore` v1 (SACE primary, `.salstore` snapshot escape hatch). Order does not matter (`ordering_sensitive = false`).
- **Complete words, zero underscores:**
  - `PascalCase` for Types, Units, and `choice` Variants (`Account`, `Cents`, `TransferOutcome`, `Applied`).
  - `camelCase` for Functions, Variables, Parameters, and Fields (`transfer`, `accountId`, `apiKey`, `printText`).
  - Acronyms follow normal capitalization (`userId`, `apiKey`, `httpUrl`, `HttpClient`).
- **One clean syntax:** Keep `(...)` for params/calls/grouping; **zero `{}`, `;`, `->`, `===`/`!==`, `&&`/`||`/`!`**.
- **Blocks & comments:** `do ... end` (`record`, `choice`, `function`, `if`, `while`, `match` all close with `end`). Comments use `--`.

## 2. Types

### The Everyday 6 (95% of SAL Code)
| Type | Meaning |
|---|---|
| `Int` | Fixed signed 64-bit integer everywhere (checked overflow) |
| `Decimal` | Exact base-10 (`Decimal128`, 16 stack bytes, zero GC, `0.1 + 0.2 == 0.3`) |
| `Bool` | `true` / `false` (strictly required by `if`/`while`) |
| `String` | Valid UTF-8 (static literals in ROM/flash, dynamic Copy-on-Write) |
| `List<Item>` | Ordered sequence (Copy-on-Write, scope-dropped) |
| `Map<Key, Value>` | Deterministic key-value map (`BTree`-backed, Copy-on-Write) |

### Hardware, Graphs & Safety Types (When Needed)
| Type | When to use |
|---|---|
| `Int8..Int64`, `UInt8..UInt64` | ESP32 registers, SRAM buffers, binary protocols (`0xFF`, `0b1010`) |
| `Float32`, `Float64` (`Float`) | Fast hardware FPU math (ESP32, GPU, physics, audio, ML) |
| `Bytes` | Raw binary frames (never confused with UTF-8 `String`) |
| `Array<Item, size>` | Fixed stack/static buffer — zero heap / zero `alloc` |
| `Set<Item>`, `Queue<Item>` | Deterministic value collections |
| `Pool<Node>` + `Id<Node>` | Graphs, trees, cyclic links (zero GC, generational ABA-safe) |
| `Option<Value>` | `Some(value)` / `None` (replaces `null` / `undefined`) |
| `Result<Value, Error>` | `Ok(value)` / `Err(error)` + `try` (replaces hidden exceptions) |
| `Unit` | Empty return value |
| `unit Name: NumericType` | Zero-cost nominal wrapper (`unit Cents: Int`, `unit Millivolts: UInt16`) |
| `Secret<Value>` | Zero-byte taint wrapper — blocked from `log`/`net`/`io`/`ffi`/`hw` sinks |
| `must record` | Linear resource — proved consumed or returned **exactly once** |

*(Types are required on symbol contracts; `let` locals inside functions are inferred automatically.)*

## 3. Parameter Modes, Effects & Control Flow
- **Modes (zero GC, zero lifetimes):** default `read` (immutable), `edit` (exclusive mutable — `noalias`), `take` (move / consume `must`). CoW mutates in place at `rc == 1`, clones at `rc > 1`, and drops deterministically on scope exit.
- **Effects & contracts:** Pure by default (`effects none`); side effects declare `effects [alloc, io, log, net, hw, ffi]`. Inline contracts use `requires` and `ensures`.
- **Operators & flow:** `=` assign, `==`/`!=`/`<`/`<=`/`>`/`>=` compare, `and`/`or`/`not` logic, `if`/`else if`/`else`/`end`, `while`/`end`, exhaustive `match`/`case`/`else`/`end` (zero `switch`/`break` fallthrough).

## 4. Complete Mini Example
```sal
unit Cents: Int

record Account
  accountId: Int
  balance: Cents
end

must record Receipt
  transactionId: Int
end

choice TransferOutcome
  Applied(fee: Cents)
  InsufficientFunds(shortfall: Cents)
end

function transfer(
  edit source: Account,
  edit target: Account,
  amount: Cents
) returns TransferOutcome
  requires source.accountId != target.accountId
do
  if source.balance < amount
    let shortfall = amount - source.balance
    return InsufficientFunds(shortfall: shortfall)
  end
  source.balance = source.balance - amount
  target.balance = target.balance + amount
  return Applied(fee: 0 Cents)
end

function settle(
  take receipt: Receipt,
  outcome: TransferOutcome,
  apiKey: Secret<String>
) returns String
  effects [log]
do
  -- apiKey cannot flow into log; receipt is consumed once
  match outcome
    case Applied(fee)
      printText("settled")
      return "applied"
    case InsufficientFunds(shortfall)
      printText("rejected")
      return "insufficientFunds"
  end
end
```

## 5. Formally Verified Guarantees (Waves 1–5 Complete; Wave 6 Burn-In Next)
- **Lean 4 (11 suites, 139 files, 0 `sorry`/custom axioms, cross-provider Red-Team hardened, + standalone `lake exe sal-oracle`):** `CoreSoundness` (host-read `pure_determinism`, recursive `Secret` non-flow across `log`/`net`/`io`/`ffi`/`hw`), `Check` (`compileClosed`), `MvsMemory` (zero-GC `rc == 1` in-place vs `rc > 1` CoW + `noalias` + `must` payload identity), `SaceLocality` ($O(1)$ body compiles + derived `reverseIndex` + multi-step `IndexExact`), `ChoiceAndArena` (exhaustive `match` + generational `Pool`), `CodegenRefinement` (real WASM `$sp` live caller-frame preservation), `HotSwap` ($O(1)$ live swap + `epochPinCount` retirement + guarded two-phase rollback), `CompilerComplexity` (connected single-symbol bound $\le 5 \cdot |\text{expr}|$ + 0 work on cache hits), **`UnifiedSoundness`** (end-to-end SACE → injective `ContractCodec` compile → WASM → live hot-swap & pinned-call immutability), **`Numeric`** (exact base-10 `Decimal128` `0.1 + 0.2 == 0.3` + checked `Int8..UInt64` widths), and **`InterSymbolCalls`** (live `.callSym` through `HotSwap.dispatch` linked to SACE call graph).
- **Quint (5 models, 31 files, 34 tests, 10,000 traces + 10 nondeterministic planted bugs):** `sal_allocator_budget`, `sal_capability_sandbox`, `sal_hotswap` (epoch pins + two-phase rollback), `sal_dst_interleaving`, `sal_compiler_scheduler`.
- **Differential Conformance (`differential_conformance.rs` + `sal-oracle`):** 21/21 Lean oracle cases + 120/120 seeded cross-backend programs (`reference == cranelift_jit == wasm_1.0`) + short-circuit & block-scoping checks passing with zero C linked into `sal`.
