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

# SAL Language Specification (Canonical Standard)

> **Spec-First Note:** This document defines SAL's canonical, formally verified language standard. Stage 0 (`crates/sal-core`) is progressively refined to match this spec and our Lean 4 / Quint models (Stage 0 currently still accepts early v0.1/v0.2 tokens like `fn`/`->`/`I64` until the Stage 0 syntax-alignment pass).

## 1. Symbol-Addressed Execution Model (`SalStore` v1)
- **Zero files:** SAL has no `import`, `mod`, header files, include paths, or file-order sensitivity (`ordering_sensitive = false`).
- **Write-time compiler metadata:** Every top-level declaration (`unit`, `record`, `must record`, `choice`, `function`, `extern function`) is stored in `SalStore` v1 (`docs/SYMBOL_STORE_CONTRACT.md`) with its full `Contract`, resolved `SymId` references, and maintained `reverseIndex`.
- **100% domain-agnostic core:** Zero domain-specific primitives (no HMI, PLC, web/DOM, or framework hacks) in SAL's core grammar, runtime, or proofs.

## 2. Lexical, Naming & Block Rules
- **Block delimiter:** `do ... end` (and `record ... end`, `choice ... end`, `if ... end`, `while ... end`, `match ... end`). Indentation is purely cosmetic; zero `{}` braces and zero `;` semicolons.
- **Comments:** `--` line comments.
- **Parentheses & arrows:** Keep `(...)` for parameter lists, calls, and expression grouping. Zero `->` arrows anywhere (`returns Type` on functions; `case Variant(field)` in `match`).
- **Complete vocabulary & zero underscores:**
  - Use full, unambiguous English words (never cryptic shorthand like `amt`, `bal`, `tx`, `fn`).
  - `PascalCase` for types, units, and variants; `camelCase` for functions, variables, parameters, and fields; acronyms follow normal capitalization (`userId`, `apiKey`, `httpUrl`, `HttpClient`).
- **Operators:** `=` for assignment; `==`, `!=`, `<`, `<=`, `>`, `>=` for comparison (never `===`/`!==`); `and`, `or`, `not` for boolean logic (never `&&`/`||`/`!`).

## 3. Portable Type System (MCU / ESP32 -> WASM -> Server -> GPU)
- **Everyday 6:** `Int` (fixed signed 64-bit everywhere), `Decimal` (exact base-10 `Decimal128`, 16 stack bytes, zero GC, `0.1 + 0.2 == 0.3`), `Bool`, `String` (valid UTF-8; static literals in flash/ROM), `List<Item>`, `Map<Key, Value>`.
- **Exact hardware widths:** `Int8`, `Int16`, `Int32`, `Int64`, `UInt8`, `UInt16`, `UInt32`, `UInt64`, `Float32` (native ESP32/GPU FPU), `Float64` (`Float` = `Float64`). Plain literals (`42`, `3.14`, `0xFF`, `0b1010`) adopt expected context types; narrowing requires explicit conversion; overflow is checked by default.
- **Zero-heap & graph containers:** `Bytes` (raw binary), `Array<Item, size>` (stack/static zero-alloc buffer), `Set<Item>`, `Queue<Item>`, and `Pool<Node>` + generational `Id<Node>` (zero-GC cyclic graphs with ABA safety, proved in `SAL.ChoiceAndArena`).
- **Absence, errors & nominal safety:** `Option<Value>`, `Result<Value, Error>` (`try`), `Unit`, `unit Name: NumericType`, `Secret<Value>`, and `must record`.
- **Local type inference:** Required on symbol contracts (`function`, `record`, `choice`); inferred automatically for `let` bindings inside function bodies.

## 4. Safety, Memory & Effect Laws (Formally Verified in Lean 4 + Quint)
1. **Zero-GC Mutable Value Semantics (`SAL.MvsMemory`):** `read` (default), `edit` (exclusive mutable — proved `noalias`), `take` (move). Transparent Copy-on-Write (`rc == 1` mutates in place; `rc > 1` clones) is proved equivalent to deep-copy value semantics, with deterministic scope-exit drops and zero leaks.
2. **Effects & Purity (`SAL.CoreSoundness`):** Pure by default (`effects none`). Declared effect budgets (`[alloc, io, log, net, hw, ffi]`) are statically checked; pure functions emit zero host events and execute deterministically.
3. **Linear `must` Conservation (`SAL.CoreSoundness`, `SAL.MvsMemory`):** Every `must` value is consumed or transferred exactly once on every path (zero leaks, zero double-consumes, zero use-after-move).
4. **Secret Non-Flow & Zero-Cost Erasure (`SAL.CoreSoundness`, `SAL.CodegenRefinement`):** `Secret<Value>` cannot flow to `log`/`net`/`io`/`ffi`/`hw` sinks. Units, `Secret` wrappers, effect budgets, and zero-sized `must` tokens erase completely before codegen with exact behavioral preservation.
5. **Incremental Speed & Live Hot-Swapping (`SAL.SaceLocality`, `SAL.HotSwap`):** Body-only edits re-check/emit $O(1)$ (1 symbol); contract-preserving hot-swaps flip 1 dispatch entry ($O(1)$) with epoch-safe code retirement and atomic rollback on ABI mismatch.
