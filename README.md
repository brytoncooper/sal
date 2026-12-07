# SAL — Symbol-Addressed Language (Stage 0)

SAL is a SACE-native, zero-GC, statically verified programming language built for AI agents and native speed on ARM64, x86-64, RISC-V, WASM, microcontrollers (ESP32), and industrial PLCs.

## Core Principles

- **Symbols, not files:** Every `unit`, `record`, `choice`, `interface`, and `function` is a standalone, content-addressed symbol with zero `import` blocks and 100% compiler-derived metadata.
- **Tiny, readable, `end`-closed syntax:** Zero `{}` braces, zero `;` semicolons, zero `->` arrows, zero `<'a>` lifetimes, zero `null`, zero exceptions, zero whitespace fragility.
- **Mutable Value Semantics (MVS) + Linear `must`:** `read` (default), `edit` (exclusive mutable), and `take` (move) eliminate lifetime annotations while preserving C/Rust-tier native speed. `must record` values cannot be silently dropped.
- **Explicit Effects & Semantic Safety:** `effects none` guarantees purity, zero heap allocation, and determinism. Units of measure (`unit Cents: Int`) and taint tags (`Secret<T>`) are checked at compile time and erased completely in machine code.
- **Native Execution + Runs Everywhere:**
  - Instant in-memory ARM64 / x86-64 JIT execution via Cranelift (`sal run`, `sal bench`)
  - Zero-alloc emitters for **C11**, **Rust**, **Swift**, **Kotlin**, **Browser JS/TS**, and **IEC 61131-3 Structured Text (PLC)** (`sal emit <target>`)
  - First-class `LanguageAdapter` plugging directly into SACE's MVCC engine (`crates/sal-sace`)

## Quickstart

```bash
# Type, MVS exclusivity, linear obligation, effect, and secret-flow check
cargo run -p sal-cli -- check examples/bank.sal

# Compile straight to native ARM64 / x86-64 machine code via Cranelift and run
cargo run -p sal-cli -- run examples/bank.sal transferDemo 1000 250

# Benchmark compile time (µs) vs native execution speed (ns)
cargo run -p sal-cli -- bench examples/bank.sal transferDemo 1000 250

# Emit target code / host bindings from verified SAL
cargo run -p sal-cli -- emit c examples/plc_interlock.sal
cargo run -p sal-cli -- emit st examples/plc_interlock.sal
cargo run -p sal-cli -- emit swift examples/bank.sal
cargo run -p sal-cli -- emit kotlin examples/bank.sal
cargo run -p sal-cli -- emit js examples/bank.sal
cargo run -p sal-cli -- emit rust examples/bank.sal
```

Read the full language specification in [`docs/SPEC.md`](./docs/SPEC.md).
