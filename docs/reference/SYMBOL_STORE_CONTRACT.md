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

## Incremental work and proof scope

- A body-only edit checks and emits one symbol in the locality model. The constant bound counts the size of the work set. Checking that symbol still scales with its body. [Locality](../../proofs/SAL/Sace/Locality.lean) · [Compiler complexity](../../proofs/SAL/CompilerComplexity.lean)
- A contract edit includes the changed symbols and their direct callers. Maintaining the reverse index for an edit visits its old and new edges. [Impact](../../proofs/SAL/Sace/Impact.lean) · [Index maintenance](../../proofs/SAL/Sace/IndexMaint.lean)
- A contract-preserving hot-swap flips one dispatch entry in the runtime model. Active calls pin their entered epoch. Incompatible swaps preserve the previous dispatch. [Hot-swap model](../../proofs/SAL/HotSwap.lean)

## Implementations and isolation

- **Phase 0 (live).** `SalAdapter` implements in-memory import and scoped validation over SACE snapshots. SACE supplies symbol-level MVCC and maintains the graph relationships used by `callers` and `impacted`. [Adapter](../../crates/sal-sace/src/lib.rs)
- **Phase 2 (planned).** Native integration uses the versioned SACE stdio/IPC extension boundary (`sace-adapter-stdio`) or optional `sal=builtin` host registration. An embedded `.salstore` implements the same six operations for offline builds, archives, and self-hosting bootstrap. Model guarantees apply when an implementation preserves the contract invariants.
- Keep the SACE-specific dependency in `sal-sace` and pin it to an exact revision or tag for releases. Keep SACE internals out of `sal-core`, `sal-codegen`, `sal-cli`, and the proofs. The compiler contract uses symbol identities and edges independent of projection paths.

[Documentation hub](../README.md) · [Language specification](SPEC.md)
