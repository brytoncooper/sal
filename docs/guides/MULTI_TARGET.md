<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Build SAL for a target

**Phase 0 (live).** From the SAL repository root with Rust 1.96 or later, check the ledger projection before compiling it.

```bash
cargo run -p sal-cli -- check examples/bank.sal
```

Expect six verified symbols. The CLI reads `.sal` text projections. In SACE, the symbols carry identity, contracts, and dependencies. Each recipe below starts from a checked projection and names the host tools it needs.

## 1. Cranelift JIT

```bash
cargo run -p sal-cli -- run examples/bank.sal transferDemo 1000 250
cargo run -p sal-cli -- bench examples/bank.sal transferDemo 1000 250
```

Expect `transferDemo([1000, 250]) = 250` and a benchmark for one million calls with the same result. Use an entry point with 64-bit integer arguments and return. Wrap a richer function with a scalar demo entry if the CLI reports a signature mismatch.

## 2. Native AOT

On a host with a C compiler, build an object for the current native target, then link it to a C-ABI caller. Save the following as `bank-main.c`. Reuse it for C11 below.

```c
#include <stdint.h>
#include <stdio.h>
extern int64_t transferDemo(int64_t, int64_t);
int main(void) {
    printf("%lld\n", (long long)transferDemo(1000, 250));
    return 0;
}
```

```bash
cargo run -p sal-cli -- build --target native examples/bank.sal -o bank.o
cc bank-main.c bank.o -o bank-native
./bank-native
```

The build lists `transferDemo` among the C-ABI exports, and the executable prints `250`. Match the generated calling convention and target architecture when linking. This integer-only example links directly. Programs using runtime helpers may need those helpers at link time.

## 3. WASM 1.0

```bash
cargo run -p sal-cli -- build --target wasm examples/bank.sal -o bank.wasm
node --input-type=module -e 'import {readFileSync} from "node:fs"; import {instantiateSal} from "./bank.wasm.mjs"; console.log((await instantiateSal(readFileSync("bank.wasm"))).transferDemo(1000n, 250n).toString());'
```

Keep the `.wasm` and generated `.mjs` together. The Node.js smoke test prints `250`. Use JavaScript `BigInt` for WASM `i64` values and retain the generated loader for modules with Decimal host imports.

## 4–8. C11, Rust, Swift 6, Kotlin/JVM, and JavaScript/V8

Run the command for your target. `emit` writes source to standard output. The next step in each row uses your target toolchain. The C, Kotlin and JS smoke tests print `250`.

| Target | Emit with SAL | Compile or run |
| --- | --- | --- |
| C11 | `cargo run -p sal-cli -- emit c examples/bank.sal > bank.c` | `cc -std=c11 bank-main.c bank.c -o bank-c && ./bank-c` |
| Rust | `cargo run -p sal-cli -- emit rust examples/bank.sal > bank.rs` | `rustc --crate-type lib bank.rs -o libbank.rlib` |
| Swift 6 | `cargo run -p sal-cli -- emit swift examples/bank.sal > Bank.swift` | `swiftc -swift-version 6 -typecheck Bank.swift` |
| Kotlin/JVM | `cargo run -p sal-cli -- emit kotlin examples/bank.sal > Bank.kt` | Save `fun main() { println(transferDemo(1000L, 250L)) }` as `Main.kt`. Run `kotlinc Bank.kt Main.kt -include-runtime -d bank.jar && java -jar bank.jar`. |
| JavaScript/V8 | `cargo run -p sal-cli -- emit js examples/bank.sal > bank.mjs` | `node --input-type=module -e 'import {transferDemo} from "./bank.mjs"; console.log(transferDemo(1000n, 250n).toString());'` |

Rust produces a library and Swift type-checks the source. For an application, call the generated `transferDemo` with two `i64` or `Int64` arguments in the respective host. Kotlin and JavaScript run under their host memory managers. If emission rejects a construct, start with the scalar fixture above and add the constructs you need one at a time.

## 9. WebGPU WGSL

Save this compute projection as `adjust.sal`.

```sal
function adjust() returns Int32
  effects none
do
  let level: Int32 = 40
  return level + 2
end
```

```bash
cargo run -p sal-cli -- check adjust.sal
cargo run -p sal-cli -- emit wgsl adjust.sal > adjust.wgsl
cargo run --manifest-path tools/wgsl-runner/Cargo.toml -- adjust.wgsl --entry adjust --expect-i32 42
```

With a compatible GPU backend, the [shader runner](../../tools/wgsl-runner/src/main.rs) wraps the emitted function in a compute entry, dispatches it, and prints `RESULT=42 FAULT=0`. For WebGPU integration, supply your own compute entry and bindings. Use supported fixed-width types such as `Int32`, `UInt32`, and `Float32`. The subset excludes heap types and `Decimal`. If the runner cannot find an adapter, check your GPU backend and driver before dispatching.

## 10. IEC 61131-3 Structured Text

Use the PLC interlock projection for an emission and translation smoke test. With MatIEC installed, set `MATIEC_LIB` to its library directory.

```bash
cargo run -p sal-cli -- check examples/plc_interlock.sal
cargo run -p sal-cli -- emit st examples/plc_interlock.sal > interlock.st
mkdir -p plc-c
iec2c -I "$MATIEC_LIB" -T plc-c interlock.st
```

The translator writes C files, including `plc-c/POUS.c`. For a PLC application, import the emitted declarations into your toolchain and call the generated function from a scan program. Pass writable variables to `VAR_IN_OUT` parameters, including `SAL_FAULT` and `SAL_FAULT_CODE`. Initialize the flag to false and the code to zero before the top-level call. Nested calls propagate the pair. If the flag is set, disregard the return value and handle the fault before using outputs. Choose integer units for this target because the emitter rejects `Decimal`. [Fault propagation tests](../../crates/sal-codegen/tests/st_faults.rs)

**Phase 3 (planned).** Packaged platform bridges and device I/O integration are tracked in the [roadmap](../ROADMAP.md#phase-3--structured-concurrency-and-platform-bridges).
