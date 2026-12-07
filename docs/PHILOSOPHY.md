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

# No Shortcuts, No Workarounds, No Legacy Baggage

SAL is a language for engineers and AI agents working on the same codebase. Both should be able to read a symbol’s contract, see what it can change, find its callers, and reason about a local edit before shipping it.

## Start with the rules we want to keep

SAL owns its semantics from the first symbol. The language does not inherit C’s header model, nullable pointer conventions, or signed-overflow behavior. A C ABI belongs at a host boundary where layout and data crossing can be reviewed explicitly. Compiling to C11 leaves the SAL source semantics intact.

Declarations live in a symbol graph. Putting a declaration earlier in a projection cannot change what a call resolves to. The contract records parameter modes, effects, return types, and layout information. Resolved dependency edges tell SACE which callers depend on it. A body-only edit can stay local because the store already knows the dependency graph.

Values have deliberate defaults. Integers have checked overflow. `Decimal` gives amounts exact base-10 semantics for supported operations within the representable range. Units keep a count of cents distinct from a count of milliseconds. `Secret<T>` carries a checked restriction on outward flow, and `must` exposes obligations the checker can follow across branches and calls.

## Prove the foundation first

A convenient feature can be removed. An unsound rule that every program depends on is harder to repair. SAL specifies the core invariants before expanding the language surface.

- **Lean 4** states the unbounded laws for the formal model, including checking, value semantics, linear resource transfer, non-flow, incremental locality, and modeled lowering. Proofs close without `sorry`, `admit`, or custom axioms.
- **Quint and Apalache** explore bounded state machines for resource budgets, scheduling, and failure. Planted negative bugs check that the invariants are capable of detecting known violations.
- **Deterministic simulation testing** makes fault interleavings replayable. A seed and recorded choices let engineers investigate the same failure and make it a regression case.
- **The four-layer oracle** combines a checked-AST interpreter, an executable Lean specification, independent numeric and backend comparisons, and metamorphic, determinism, and round-trip checks.
- **Red-team review** looks for cases that slip between these layers, especially when individually sound features interact. A concrete counterexample becomes a regression case and gets fixed at the layer that owns the invariant.

These methods answer different questions. The proof applies to the formal model and its assumptions. The bounded checker explores to its configured depth. Executed tests exercise real implementations and toolchains. Keep the evidence for each claim visible, and keep failing checks intact when a new feature exposes a fault. The [Phase 0 scorecard](../README.md#verified-by-numbers) records the run results. The [verification development notes](FORMAL_VERIFICATION.md) describe the proof and model work.

## The deliberate “no” list

| SAL leaves out | SAL uses |
| --- | --- |
| Rust-style trait-solver complexity | Built-in generic containers, planned Gleam-style opaque type parameters, and explicit functions for type-specific behavior. Concrete specializations are intended to use the SACE cache. |
| Escaping mutable references and `&'a mut` lifetime annotations | `read`, exclusive `edit`, and ownership transfer through `take`. Graphs use pools and checked generational handles. |
| Tracing GC pauses | Scope-based drops, transparent copy-on-write, and explicit pools. Host runtimes can retain their own memory managers. |
| Implicit `null` and exceptions | Exhaustive choices and the planned application-level `Option` and `Result` APIs. Absence and failure appear in the type contract. |
| Hidden I/O and ambient capabilities | Statically checked effect budgets and explicit host boundaries. |
| File-order compilation, headers, and import scaffolding | Stable symbol IDs, checked contracts, resolved edges, and canonical projection. |

The compiler and language stay domain-agnostic. A web renderer, a GPU host, and a PLC driver can each expose a different interface to the same kind of pure SAL core. Platform requirements belong in the host integration and target adapter. That keeps the common rules small enough to learn and the platform-specific code visible to reviewers.

## Keep the language small enough to hold in your head

SAL’s `end`-closed syntax gives declarations and control flow a consistent shape. Read a signature to learn what goes in, what comes out, and which effects can occur. Read the parameter mode to determine who can touch a value. Follow a graph edge for the callee’s contract. Local inference reduces repetitive spelling while keeping symbol contracts explicit.

Humans can review an edit in terms of the contract it preserves or changes. Agents can retrieve the same symbol and its precise dependencies instead of reconstructing those boundaries from unrelated sources. The [language specification](SPEC.md) describes the rules. The [roadmap](ROADMAP.md) describes how the language grows without changing those foundations.
