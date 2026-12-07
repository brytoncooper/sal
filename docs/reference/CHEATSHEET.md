<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# SAL cheat sheet

Look up Phase 0 syntax, types, and CLI commands. A `.sal` file is a text projection. Symbols carry identity and dependencies in [SalStore v1](SYMBOL_STORE_CONTRACT.md).

## Phase 0 · Syntax and effects

| Need | Syntax |
| --- | --- |
| Declare a symbol | `unit Cents: Int`, `record Account … end`, `must record Receipt … end`, `choice Outcome … end` |
| Define a function | `function total(read account: Account) returns Cents do … end` |
| Declare a host function | `extern function write(text: String) effects [io]` |
| Bind or assign | `let total = 0`, `let mut count: Int = 0`, `count = count + 1` |
| Branch or loop | `if … else if … else … end`, `while … end` |
| Match exhaustively | `match … case Applied(fee) … else … end` |
| Compare and combine | `==` `!=` `<` `<=` `>` `>=` · `and` `or` `not` |
| Compute and convert | `+` `-` `*` `/` `%` where supported by the type · `value as Int8` · `20 Cents` |
| Declare effects | Omit the clause or use `effects none` for purity. Declare effects with `effects [alloc, io, log, net, hw, ffi]`. Printing builtins use `io`. |
| State contracts | Put Boolean `requires` and `ensures` clauses before `do`. Use `old(expression)` in `ensures` for the entry value. |
| Comment and name | `--` starts a line comment. Use complete words in `PascalCase` for types and variants and `camelCase` for other names. |

| Mode | At the call |
| --- | --- |
| `read` | Pass `value` for immutable access. This is the default. |
| `edit` | Pass `edit value` for exclusive mutable access to a writable place. |
| `take` | Pass `take value` to transfer ownership. The moved value is unavailable to the caller. |

## Phase 0 · Types

| Type | Use |
| --- | --- |
| `Int` / `Int64` | Signed 64-bit integer with checked arithmetic. Also `Int8`, `Int16`, `Int32`, `UInt8`, `UInt16`, `UInt32`, `UInt64`. |
| `Decimal` | Exact base-10 arithmetic within the supported range. For example, `0.1 + 0.2 == 0.3` with `Decimal` operands. |
| `Float32`, `Float64` / `Float` | Binary floating point. `Float` means `Float64`. |
| `Bool`, `Unit` | `true` / `false` for conditions and an empty return value, respectively. |
| `String`, `Bytes`, `Array<Item, size>` | UTF-8 text, raw bytes, and fixed-size arrays. Support varies by target. |
| `unit Name: NumericType` | Distinct numeric units. Assignments and arithmetic must respect unit identity. |
| `Secret<Value>`, `must record` | Secret tracking at covered effectful sinks and resources that must be consumed or transferred exactly once. |

Phase 0 includes prototype collection and typed-outcome features. Phase 1 plans the standard `List<Item>`, `Map<Key, Value>`, `Set<Item>`, `Queue<Item>`, `Option<Value>`, and `Result<Value, Error>` APIs, generic functions, `var`, and expression-valued `if` and `match`. See the [spec](SPEC.md) for the boundary and the [roadmap](../ROADMAP.md) for phase status.

## Phase 0 · CLI

Run from the workspace with `cargo run -q -p sal-cli --` followed by a command.

| Command | Result |
| --- | --- |
| `check projection.sal` | Parse and check the declarations. |
| `run projection.sal functionName [intArgs...]` | Call a supported integer entry point in the native JIT. |
| `bench projection.sal functionName [intArgs...]` | Time repeated native JIT calls. |
| `build --target native projection.sal -o program.o` | Write a native object file. |
| `build --target wasm projection.sal -o program.wasm` | Write a WebAssembly module. |
| `emit c`, `emit rust`, `emit swift`, `emit kotlin`, `emit js`, `emit st`, `emit wgsl`, each followed by `projection.sal` | Write the selected target source to stdout. WGSL accepts supported 32-bit types such as `Int32` and excludes `Int`. |

## Phase 0 · Try the CLI

Save this projection as `projection.sal`.

```sal
function addAmounts(left: Int, right: Int) returns Int do
  return left + right
end
```

Run `cargo run -q -p sal-cli -- run projection.sal addAmounts 20 22`. The result starts with `addAmounts([20, 22]) = 42`.

[Documentation hub](../README.md) · [Language specification](SPEC.md)
