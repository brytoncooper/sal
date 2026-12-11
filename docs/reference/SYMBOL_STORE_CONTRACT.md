<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# SalStore v1 contract

Use this boundary to read and update SAL's symbol graph. Phase 0 ships the SACE `SalAdapter` library for import and scoped validation. `SalStore` v1 defines the interface for native integration and portable snapshots. See the [roadmap](../ROADMAP.md) for rollout.

## Symbol records

A `.sal` projection can display declarations. The store carries identity, types, and dependency metadata at write time, independent of declaration order and paths.

| Field | Invariant |
| --- | --- |
| `sym_id` | Stable, globally unique symbol identity. |
| `contract` | Parameter types and `read`/`edit`/`take` modes, return type, effect budget, `must` obligations, `Secret` labels, and ABI/layout hash. Body-only edits preserve this contract. |
| `body` | Parsed IR with references resolved to `SymId`. |
| `refs` | Exact outgoing `SymId` edges. |
| `reverse_index` | Exact incoming caller edges, maintained with each edit (`IndexExact`). |
| `artifacts` | Content-addressed compiled code or verification certificates. `ContentKey` identifies the body, its contract, and the referenced contracts. |

## Operations

| Operation | Contract |
| --- | --- |
| `get_symbol(sym_id) -> Option<SymbolRecord>` | Read the identity, contract, body, and outgoing references. |
| `get_contract(sym_id) -> Option<Contract>` | Read boundary metadata. |
| `get_callers(sym_id) -> Vec<SymId>` | Read exact incoming caller IDs. |
| `get_artifact(content_key) -> Option<CompiledBlob>` | Read the artifact for that content key, if available. |
| `changed_since(rev) -> Vec<SymId>` | Read the exact set of symbol IDs edited since the supplied revision. |
| `apply_edit(edit_batch) -> Result<Rev, StoreError>` | Atomically insert, update, or delete a batch of symbols and maintain incoming edges. Return the committed revision or fail the batch. |

The versioned wire format carries `protocol_version = 1`, uses deterministic serialization with sorted maps and sets, and permits additive evolution. A breaking change requires a separate v2 with side-by-side compatibility.

## Derived contract fields

**Phase 1.0 (live).** `SalAdapter::symbol_contracts(&snapshot)` returns each symbol's `surface` and `hash` plus three optional fields:

| Field | Contents | Omitted when |
| --- | --- | --- |
| `resource_facts` | `may_alloc`, `may_suspend`, `uses_decimal`, `uses_ffi`, `is_recursive`, `capability_tier`, `compatible_targets` | Not derived |
| `target_compat` | For each target, `Compatible` or `Incompatible` with reason codes | Empty |
| `opt_deps` | Reserved for Phase 4 inlining, region, and specialization dependencies. Always empty today. | Empty |

None of these fields enters `hash`. A body edit can change a symbol's facts, or an optimizer can change its `opt_deps`, without invalidating callers' semantic contracts. A consumer that caches facts must therefore key them by the bodies in the dependency closure, not by the contract hash.

The fields are additive. A v1 payload without them still deserializes, and serializing it again produces no new keys.

For `function addFee(amount: Decimal, fee: Decimal) returns Decimal`, the contract serializes as follows (formatted, hash shortened):

```json
{
  "surface": "function addFee(amount: Decimal, fee: Decimal) returns Decimal effects none",
  "hash": "8520812343be2766…",
  "resource_facts": {
    "may_alloc": false,
    "may_suspend": false,
    "uses_decimal": true,
    "uses_ffi": false,
    "is_recursive": false,
    "capability_tier": "Core64",
    "compatible_targets": ["Native", "Wasm", "C11", "Rust", "Swift", "Kotlin", "Js"]
  },
  "target_compat": {
    "Native": "Compatible",
    "Wasm": "Compatible",
    "C11": "Compatible",
    "Rust": "Compatible",
    "Swift": "Compatible",
    "Kotlin": "Compatible",
    "Js": "Compatible",
    "Wgsl": { "Incompatible": ["UsesDecimal"] },
    "St": { "Incompatible": ["UsesDecimal"] }
  }
}
```

### Capability tiers

A symbol's tier is the highest tier it or any dependency needs.

| Tier | Admits | Typical host |
| --- | --- | --- |
| `Core32` | `Bool`, integers up to 32 bits, `Float32`, and aggregates of them | MCU, GPU, PLC |
| `Core64` | Adds 64-bit scalars and `Decimal` | CPU, WASM, JVM |
| `Alloc` | Adds heap values and the `alloc`, `io`, `net`, and `log` effects | Hosted applications |

A tier is a summary. Use `target_compat` to decide whether a target compiles a symbol: for example, the PLC target accepts `Float64`, and WGSL rejects `Int8`.

### Target compatibility

`analyze_module_targets` in `sal-core` computes verdicts from declared types, effects, constructs, builtins, and the call graph. Its text form is one line:

```text
Native ✓ / WASM ✓ / C11 ✓ / Rust ✓ / Swift ✓ / Kotlin ✓ / JS ✓ / WGSL ✗ (UsesDecimal) / PLC ✗ (UsesDecimal)
```

| Reason code | The symbol uses |
| --- | --- |
| `UsesEffect(name)` | An effect the target cannot provide |
| `UsesHeapType(name)` | `String`, `Bytes`, or a heap collection |
| `UsesGenericType(name)` | A generic type such as `Option`, `Result`, or `Secret` |
| `UsesDecimal` | `Decimal` |
| `Uses64BitScalar(name)`, `UsesNarrowScalar(name)` | A scalar width the target lacks |
| `UsesChoiceOrMatch`, `UsesPayloadChoice` | A `choice` or `match`, or a variant with fields |
| `UsesScalarEdit` | An `edit` parameter the target cannot pass by reference |
| `UsesFixedArray` | A fixed-size `Array` |
| `UsesRecursion` | Direct or mutual recursion |
| `UsesExternFn`, `UsesInterface` | An `extern` declaration, or an interface |
| `UsesBuiltin(name)` | A builtin the backend does not lower |
| `TransitiveCallee(name)` | A call to an incompatible or undeclared function |

The analysis does not infer expression types, so a backend can still reject an expression it accepts, such as `%` on floats in WASM. Backends stay the final authority and fail closed. `Native` also assumes that every `extern` symbol is supplied at link or JIT registration time.

## Signed package certificates (Phase 2, planned)

A published symbol will carry a certificate that binds:

- A cryptographic `ContentKey` (BLAKE3 or SHA3-256) over the body, its contract, and the referenced contracts.
- The contract hash.
- An ML-DSA-65 or SLH-DSA signature and the signer's key identifier.

A consumer verifies the content key and signature before use and derives `resource_facts` and `target_compat` locally instead of trusting the publisher's copy. The Phase 0 `ContentKey` is a non-cryptographic cache key and cannot serve this purpose. See the [cryptography architecture](CRYPTO_ARCHITECTURE.md).

## Incremental work and proof scope

- A body-only edit checks and emits one symbol in the locality model. The constant bound counts the size of the work set. Checking that symbol still scales with its body. [Locality](../../proofs/SAL/Sace/Locality.lean) · [Compiler complexity](../../proofs/SAL/CompilerComplexity.lean)
- A contract edit includes the changed symbols and their direct callers. Maintaining the reverse index for an edit visits its old and new edges. [Impact](../../proofs/SAL/Sace/Impact.lean) · [Index maintenance](../../proofs/SAL/Sace/IndexMaint.lean)
- A contract-preserving hot-swap flips one dispatch entry in the runtime model. Active calls pin their entered epoch. Incompatible swaps preserve the previous dispatch. [Hot-swap model](../../proofs/SAL/HotSwap.lean)

## Implementations and isolation

- **Phase 0 (live).** `SalAdapter` implements in-memory import and scoped validation over SACE snapshots. SACE supplies symbol-level MVCC and maintains the graph relationships used by `callers` and `impacted`. [Adapter](../../crates/sal-sace/src/lib.rs)
- **Phase 2 (planned).** Native integration uses the versioned SACE stdio/IPC extension boundary (`sace-adapter-stdio`) or optional `sal=builtin` host registration. An embedded `.salstore` implements the same six operations for offline builds, archives, and self-hosting bootstrap. Model guarantees apply when an implementation preserves the contract invariants.
- Keep the SACE-specific dependency in `sal-sace` and pin it to an exact revision or tag for releases. Keep SACE internals out of `sal-core`, `sal-codegen`, `sal-cli`, and the proofs. The compiler contract uses symbol identities and edges independent of projection paths.

[Documentation hub](../README.md) · [Language specification](SPEC.md) · [Cryptography architecture](CRYPTO_ARCHITECTURE.md)
