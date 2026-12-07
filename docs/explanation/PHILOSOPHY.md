<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Zero shortcuts, zero workarounds, zero legacy baggage

SAL is designed for engineers and agents who need to understand the consequences of changing one symbol. A signature tells you what a call can read, edit, take, and do. The graph tells you which callers depend on that contract. The language keeps these answers explicit so a local change can stay local.

## Put meaning in symbols

A SAL declaration has a stable identity, a checked contract, and resolved dependency edges. Its position in a text projection has no bearing on name resolution. The symbol store can identify the dependents of a changed contract directly. A body-only edit that preserves the contract limits the recompilation work set to the edited symbol, while compiling that body still costs work proportional to its size in the formal model. [Locality proof](../../proofs/SAL/SaceLocality.lean)

**Phase 0 (live).** The prototype CLI checks and compiles `.sal` text projections, and the adapter can import and validate stored symbols. **Phase 2 (planned).** Integrated tooling will use the symbol store directly for everyday checking, building, and navigation. [Roadmap](../ROADMAP.md)

## Earn features with evidence

Start with Lean 4 theorems for the intended semantics and Quint state machines for failure and interleaving. Apalache checks those state machines within explicit bounds. Planted bugs give the invariants concrete opportunities to fail. The four-layer execution oracle then puts the Rust implementation and generated artifacts against independent evaluators and transformations. A feature has to fit these foundations before it expands the language. [Verification evidence](FORMAL_VERIFICATION.md)

This costs time up front. It makes failures attributable to a rule, a model, or a lowering step. It also preserves the freedom to emit C11 for an embedded host, run a WASM module in a browser, or link an AOT object into a native program while keeping a common source contract. Host effects and target integration live at explicit boundaries. [Target guide](../guides/MULTI_TARGET.md)

## The deliberate “no” list

| SAL leaves out | SAL uses |
| --- | --- |
| Rust-style trait-solver complexity | Explicit behavior arguments and planned opaque type parameters. |
| `'a` lifetimes | `read`, exclusive `edit`, and ownership transfer with `take`. |
| Tracing GC pauses in the SAL runtime | Scope-based drops, copy-on-write, and explicit pools. |
| Hidden I/O | Checked effect budgets and explicit host interfaces. |
| Proof claims across foreign calls | **Phase 1.1 (planned).** `effects [ffi]` marks unverified OS, C, and TLS code as a trust boundary. |
| Silent integer overflow | Checked arithmetic with a target-defined fault path. |
| File-order compilation and headers | Stable symbol IDs and resolved dependencies. |

In **Phase 0**, nominal units keep dollars distinct from milliseconds, and `Decimal` gives supported arithmetic exact base-10 semantics within its range. The checker tracks `must` obligations and restricts covered secret flows. **Phase 1.1 (planned)** adds typed outcomes and practical libraries with explicit host effects. Generated programs on managed platforms still run under the host's memory manager.

## Performance-verifiable core

**Phase 3 (planned).** Decidable compile-time `guarantees` contracts let engineers and agents declare `alloc = 0`, `rc = 0`, `locks = 0`, or `no_recursion`. A change that breaks one of those promises fails the build.

SAL rules out undecidable general `O(n)` provers, opaque global ILP cost solvers, whole-compiler CompCert-style proof requirements, and effect-polymorphic continuations and trait solvers. Phase 4+ can add targeted optimizations and proofs as workloads justify them. [Roadmap](../ROADMAP.md)

[Try the ledger](../tutorials/FIRST_PROGRAM.md) · [Ownership and concurrency](CONCURRENCY.md)
