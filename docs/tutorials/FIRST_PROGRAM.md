<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Write your first SAL program

**Phase 0 (live).** In about five minutes, write a zero-GC ledger that transfers $2.50 between two accounts, run it in the JIT, and build it for WebAssembly. Start in the SAL repository root with Rust 1.96 or later. Allow extra time for the first Cargo build.

## 1. Write the ledger

Save this complete projection as `ledger.sal`.

```sal
unit Dollars: Decimal

record Account
  balance: Dollars
end

function transfer(edit source: Account, edit destination: Account, amount: Dollars) returns Bool
  effects none
do
  if amount <= 0.00 Dollars or source.balance < amount
    return false
  end
  let nextDestination = destination.balance + amount
  source.balance = source.balance - amount
  destination.balance = nextDestination
  return true
end

function transferDemo() returns Int
  effects none
do
  let mut checking = Account(balance: 10.00 Dollars)
  let mut savings = Account(balance: 0.10 Dollars)
  if transfer(edit checking, edit savings, 2.50 Dollars)
    if checking.balance == 7.50 Dollars and savings.balance == 2.60 Dollars
      return 1
    end
  end
  return 0
end
```

`Dollars` is a nominal unit backed by `Decimal`. The checker keeps amounts in this unit distinct from untagged numbers and other units. The two `edit` parameters grant exclusive access to the account records during the call. `effects none` allows the edits through those parameters and rules out ambient I/O. The ledger needs no tracing collector, and the decimal runtime manages its temporary handles by scope.

The transfer checks for a positive amount and sufficient funds before changing either balance. It computes the recipient's new balance before writing either record, so an overflow in that calculation happens before mutation.

## 2. Check and run it

```bash
cargo run -p sal-cli -- check ledger.sal
cargo run -p sal-cli -- run ledger.sal transferDemo
```

The checker reports `4 symbol(s) verified`. The JIT prints `transferDemo([]) = 1` before its timing line. The demo returns `1` when checking holds exactly $7.50 and savings holds exactly $2.60. The wrapper returns an `Int` because the CLI accepts integer arguments and results at its JIT entry point.

## 3. Build it

```bash
cargo run -p sal-cli -- build --target wasm ledger.sal -o ledger.wasm
```

Look for `ledger.wasm` and `ledger.wasm.mjs`. The loader supplies the Decimal host imports and exposes the exported functions after instantiation.

You wrote a `.sal` text projection for the prototype CLI. In SACE, the declarations are symbols with stable identities, checked contracts, and resolved dependency edges.

[Build for another target](../guides/MULTI_TARGET.md) · [Why SAL uses these rules](../explanation/PHILOSOPHY.md)
