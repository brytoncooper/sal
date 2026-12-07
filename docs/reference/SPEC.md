<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# SAL language specification

This reference defines the Phase 0 language and distinguishes checked behavior, backend coverage, and planned extensions. The [cheat sheet](CHEATSHEET.md) lists CLI commands. The [roadmap](../ROADMAP.md) tracks future phases.

## Symbols and projections

Top-level `unit`, `record`, `must record`, `choice`, `interface`, `function`, and `extern function` declarations are symbols. The [SalStore v1 contract](SYMBOL_STORE_CONTRACT.md) gives each symbol stable identity, a typed contract, resolved `SymId` references, and an exact reverse index.

A `.sal` text projection contains declarations for the prototype CLI. Declaration order has no semantic effect (`ordering_sensitive = false`). SAL resolves symbols without `import`, `mod`, header files, include paths, or file-private visibility. Domain libraries and hosts define HMI, PLC, and web behavior using the same domain-agnostic core. See the [UI and HMI architecture](UI_AND_HMI_ARCHITECTURE.md) for the host boundary.

## Lexical rules and declarations

- `--` begins a line comment. Indentation is for readability. Blocks close with `end`. Functions open their bodies with `do`. Records, choices, interfaces, `if`, `while`, and `match` open directly.
- Use complete English words, `PascalCase` for types, units, and variants, and `camelCase` for functions, variables, parameters, and fields. Treat acronyms as words (`userId`, `apiKey`, `httpUrl`, `HttpClient`). The canonical naming convention excludes underscores in names.
- Parentheses delimit parameter lists and calls or group an expression. Braces, semicolon separators, and arrow syntax are outside the grammar. Use `function`, `returns`, and `Int` in place of early `fn`, `->`, and `I64` forms.
- Records declare named, typed fields. Choices declare named variants with optional typed payload fields. Construct records and payload variants using named fields. Match variant payloads with positional bindings.
- Function and member contracts specify parameter and field types. An omitted function return type means `Unit`. Interfaces contain function signatures. An `extern function` declares the type and effect boundary for a host call.

## Values and control flow

- `let name = expression` infers the local type. `let name: Type = expression` supplies it. `let mut` declares a writable local. Assignment uses `=` and requires a writable place and a value of the matching type.
- `if` and `while` require `Bool`. `if` optionally includes `else if` and `else` branches. Blocks scope local bindings. `return` exits the function, with a value when the return type requires one.
- A statement `match` must cover its input. For a `choice`, cover all variants or supply a catch-all. Boolean patterns can cover both values. An open integer domain needs a catch-all. Use `else` or `case _` for the wildcard.
- Arithmetic uses `+`, `-`, `*`, `/`, and `%` where the operand type supports them. Comparison uses `==`, `!=`, `<`, `<=`, `>`, `>=`. Boolean operators are `not` and short-circuiting `and` and `or`.
- `requires` and `ensures` are Boolean clauses over the function boundary. `result` binds the return value in `ensures`. `old(expression)` in `ensures` refers to the entry state. The checker checks clause types and restricts effects and moves. Runtime enforcement depends on the execution path. See the [interpreter contract tests](../../crates/sal-burnin/tests/sal_interp_oracle.rs).

## Portable types and numeric rules

| Type | Phase 0 semantics |
| --- | --- |
| `Int`, `Int8`, `Int16`, `Int32`, `Int64` | Checked signed integers with the indicated widths. `Int` is identical to `Int64`. |
| `UInt8`, `UInt16`, `UInt32`, `UInt64` | Checked unsigned integers with the indicated widths. |
| `Float32`, `Float64`, `Float` | Binary floating point. `Float` aliases `Float64`. |
| `Decimal` | Exact base-10 coefficient and scale. The Stage 0 implementation supports up to 34 coefficient digits and a scale up to 28. It checks range and scale for exact addition, subtraction, and multiplication. |
| `Bool`, `Unit`, `String`, `Bytes` | Booleans, the empty return value, UTF-8 text, and raw bytes. |
| `Array<Item, size>` | Fixed-size array with a positive integer size. Lowering and allocation depend on the target. |
| `unit Name: NumericType` | Nominal numeric wrapper. `expression Name` constructs the unit from its base. `as` can convert to the base explicitly. Matching numeric representation alone does not make two units interchangeable. |
| `Secret<Value>`, `must record` | Confidentiality and linearity annotations. See the safety rules below. |

Literals include decimal integers, hexadecimal (`0xFF`), binary (`0b1010`), and fractional values. Expected types guide literal interpretation. An explicit `as` conversion narrows a checked integer. A standalone integer literal can take the cast type. Arithmetic inside the conversion uses its own operand width before conversion, so `(128 - 1) as Int8` computes `127` as `Int` before narrowing.

The checker recognizes `List`, `Map`, `Set`, `Queue`, `Pool`, `Id`, `Option`, and `Result` type forms. Phase 0 contains prototype collection builtins and interpreter coverage for typed outcomes, including `try` propagation. Availability varies by backend. The planned APIs give `List` ordered elements, `Map` and `Set` deterministic ordering, `Queue` FIFO order, `Pool<Node>` generational `Id<Node>` handles for cyclic structures, `Option` the variants `Some` and `None`, and `Result` the variants `Ok` and `Err`.

## Ownership, effects, and checked boundaries

1. **Mutable Value Semantics.** `read` gives immutable access, `edit` requires an exclusive writable place, and `take` moves the value. Call-site modes must match their parameter contracts. An overlapping access that conflicts with an exclusive edit is invalid. Use after move is invalid.
2. **Effects.** A function is pure by default (`effects none`). Its call effects must fit its declared budget. The recognized effects are `alloc`, `io`, `log`, `net`, `hw`, and `ffi`.
3. **Linearity.** A `must` value must be consumed or transferred exactly once along each path. Returning it transfers the obligation to the caller. The obligation also applies to values that contain a linear field.
4. **Confidentiality.** `Secret<Value>` marks secret-bearing values, including nested fields. The checker rejects covered secret flows to calls with `log`, `net`, `io`, `ffi`, or `hw` effects. Host code must honor its declared boundary.
5. **Target support.** Passing `check` establishes the checker’s rules for the projection. A target can still reject a feature it cannot lower. In particular, the JIT CLI accepts integer arguments and calls supported integer entry points.

## Formal scope

| Evidence | Model result |
| --- | --- |
| [CoreSoundness](../../proofs/SAL/CoreSoundness.lean), [Check](../../proofs/SAL/Check.lean) | Typing, effect budgets, pure determinism, secret non-flow, linear conservation, and correctness of the modeled checker. |
| [MvsMemory](../../proofs/SAL/MvsMemory.lean) | Exclusive access and deep-copy-equivalent copy-on-write. Unique storage mutates in place, shared storage clones on edit, and modeled scope exit drops values deterministically without a tracing GC. |
| [ChoiceAndArena](../../proofs/SAL/ChoiceAndArena.lean), [Numeric](../../proofs/SAL/Numeric.lean) | Exhaustive choice elimination, generational handle safety, exact decimal operations, and checked integer widths. |
| [CodegenRefinement](../../proofs/SAL/CodegenRefinement.lean) | Behavior-preserving lowering of the modeled erased core to WASM, including caller-frame preservation. Units, secret labels, effect budgets, and zero-sized linear tokens are compile-time metadata in the erasure model. |
| [SaceLocality](../../proofs/SAL/SaceLocality.lean), [HotSwap](../../proofs/SAL/HotSwap.lean), [InterSymbolCalls](../../proofs/SAL/InterSymbolCalls.lean), [UnifiedSoundness](../../proofs/SAL/UnifiedSoundness.lean) | Single-symbol body-edit work sets, direct-caller impact, contract-preserving dispatch swaps, epoch-pinned execution, and rollback on incompatibility. |

Lean theorems cover their formal models. Bounded Quint checks and interpreter and backend comparisons supply separate evidence. See the [differential conformance tests](../../crates/sal-codegen/tests/differential_conformance.rs) for executable comparisons. Live deployment and hot-swap integration are planned in Phase 3. Phase 1 plans `var`, expression-valued `if` and `match`, generic collections and closures, and function bodies without the standalone `do`.

[Documentation hub](../README.md) · [Symbol-store contract](SYMBOL_STORE_CONTRACT.md)
