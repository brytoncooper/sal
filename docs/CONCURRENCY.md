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

# Concurrency in SAL

SAL can already run independent compiled calls on multiple OS threads when the
host and target support it. Today the host owns those threads. Phase 3 brings
task creation, communication, and cancellation into SAL itself.

## 1. Can SAL use multiple threads?

**Yes. Real OS threads can execute SAL work on different CPU cores.**

In **Phase 0**, a host can run independent calls on its own workers, subject to
the backend's host and runtime contracts. For example, a host can partition
input records across workers, give each worker its own writable output, and
combine the results after the workers finish.

The compiler provides Cranelift JIT, native AOT, and WASM paths, plus C11, Rust,
Swift, and Kotlin emitters. Native and source-emitted code can use the host's
threading facilities. For the current WASM path, a host can run separate
instances on separate workers. Threading and instance ownership are part of
the embedding environment.

The Phase 0 burn-in recorded **207.9 million concurrent runtime operations on
96 cores** on an AWS `c8id.24xlarge`, with **zero observed races or leaks**.
The workers exercised decimal scopes, generational pools, and copy-on-write
list and map operations. Backend execution and parity have their own coverage
in the scorecard. [Run results](../README.md#verified-by-numbers) ·
[Runtime stress harness](../crates/sal-burnin/src/concurrency.rs)

**Phase 3** adds first-class scoped tasks and typed channels to SAL. The planned
work-stealing scheduler distributes runnable tasks across OS worker threads,
so an idle worker can pick up work queued elsewhere. The task API builds on
the same checked ownership, effect, and resource rules as the core.

## 2. What is a data race, and why can't safe SAL have one?

A data race happens when two threads access the same memory, at least one access
writes, and the conflicting accesses lack the synchronization needed to order
them. For example, unsynchronized increments can both read 10 and both write
11, silently losing one update. Data races can cause corruption, crashes, or
bugs that disappear when logging changes the timing.

| Language | How it handles data races | What a programmer manages |
| --- | --- | --- |
| C / C++ | Conflicting non-atomic accesses without synchronization can cause undefined behavior. | Shared memory, atomics, locks, and object lifetimes. |
| Go / Java / JS | Go and Java permit racy shared-memory programs under their respective memory models. JS workers usually communicate by messages, while shared buffers require memory-ordering discipline. | Channels, locks, or atomics where applicable. Managed memory handles reclamation. |
| Rust | Safe Rust prevents data races through borrowing and thread-safety bounds such as `Send` and `Sync`. | Ownership, borrows, lifetime relationships, and explicit synchronization for shared mutation. |
| SAL | The checked core rules out shared mutable aliases. Declared host effects define where external operations can occur. | Parameter modes, effect budgets, and linear obligations. The core uses scope-based drops and reference counting without tracing GC pauses or `'a` annotations. |

### Mutable Value Semantics

- `read` grants immutable access for a call. Multiple readers can observe the
  same immutable value.
- `edit` grants exclusive mutation for a call. Two independent calls can edit
  disjoint values in parallel.
- `take` moves ownership. After the move, the original owner loses access.

Mutable references cannot escape an edit. A pool follows the same ownership
rule. Its generational `Id<Node>` identifies a slot whose validity the pool
checks when accessed. The ID by itself confers no mutable access.

### Transparent copy-on-write

Two logical values can share a backing buffer and still behave like separate
copies. With `rc == 1`, the owner can edit the buffer in place. With `rc > 1`,
the writer splits off a private copy before mutation, so readers of the old
buffer keep seeing the old value.

Phase 0 exercises this behavior for lists and maps. Its native runtime uses
mutex-protected handle tables and ordinary reference counts. Cloning a handle
avoids copying the payload, while the table still has a lookup and insertion
cost. In a cross-thread CoW design for shared `List`, `Map`, or `String`
buffers, an atomic reference-count increment would make retaining a buffer
$O(1)$ in payload size, and readers could access immutable payloads without a
buffer lock. The runtime still needs a safe way to publish and pin the buffer.

### Pure calls and linear resources

A function with `effects none` cannot touch ambient mutable state or perform
hidden I/O in the checked core. Independent pure calls with disjoint writable
values can fan out across cores with deterministic per-call results. A caller
that merges results in arrival order can still observe different orders, so use
an explicit result order when the combined output needs to be reproducible.

The checker tracks whether a linear `must` obligation is consumed or
transferred. In the Phase 3 channel design, sending a `must` value with `take`
moves its obligation along with the handle. For a lock guard, socket, or
receipt, the send, receive, failure, and cancellation paths must each account
for who owns cleanup or completion. A failed send must return the obligation
to the sender or resolve it according to the channel contract.

These guarantees apply within checked SAL and depend on the host respecting
ownership and effect contracts at the boundary.

## 3. Structured concurrency and zero function coloring

The Phase 3 design gives every child task a parent scope. Typed channels declare
what values can cross between tasks. On normal completion the scope joins its
children. On cancellation it requests cancellation, waits for cleanup, and
joins before returning. A child cannot outlive its scope.

```mermaid
flowchart TD
    Scope["Enter task scope"] --> Spawn["Create typed channels and spawn workers"]
    Spawn --> A["Worker A processes its input"]
    Spawn --> B["Worker B processes its input"]
    A --> Results["Parent receives typed results"]
    B --> Results
    Scope --> Cancel["On cancellation, signal children and resolve pending transfers"]
    Results --> Join["Join every child"]
    Cancel --> Join
    Join --> Exit["Exit task scope"]
```

The diagram shows the planned lifecycle. Phase 0 covers scheduling, messages,
and ownership transitions in models and tests. Application task syntax and the
scheduler are Phase 3 work.

Function coloring is the split between synchronous and asynchronous functions
that changes how callers can invoke them. SAL's design uses ordinary calls.
A function can declare `effects [io, net]` for file or network work, and callers
must allow those effects. At supported waits, the planned runtime suspends the
task cooperatively and lets the worker execute another runnable task. The
effect budget remains visible in the function contract and the call syntax
stays uniform.

## 4. Deterministic simulation testing and live hot-swap

### Replaying schedules and faults

Declared effects give a simulator a place to supply controlled inputs. A
production scheduler can run work on multiple cores. The Phase 3 design lets a
simulator drive the same tasks with seeded scheduling choices and scripted
host responses. Replaying requires the same starting state, inputs, and
choices, including clock readings and message deliveries.

The Phase 0 Quint model already exercises dropped, duplicated, and reordered
messages, clock skew, and crashes followed by restarts. It tracks pending
requests and linear delivery tickets so a replay can detect duplicate
execution. Its configured bounded Apalache checks returned `NoError`. The
planted replay bug checks that the invariant catches duplicate execution.
[DST model](../models/sal_dst_interleaving.qnt) ·
[Planted bug](../models/sal_dst_interleaving_bug.qnt) ·
[Verification history](FORMAL_VERIFICATION.md)

### Epoch pins and planned lock-free publication

An active call pins the epoch of the code it entered. Publishing a compatible
replacement atomically changes the symbol's dispatch entry. Later calls can
enter the new code while existing calls finish on their pinned version. The
runtime retires an old artifact after dispatch stops selecting it and its
last pin is released. If staging detects an ABI mismatch, the current dispatch
entry stays in place.

The Phase 3 goal is to publish and dispatch without a global stop-the-world
pause. A single dispatch update can be constant time once the compatible
artifact is ready. Compilation, validation, and waiting for old epochs to
drain have their own costs.

The Quint model exercises concurrent pins, blocked retirement, ABI rollback,
and recovery after failed allocation. Lean 4 formalizes the lifecycle. The
Phase 0 WASM harness uses an `RwLock` to test concurrent calls against old and
new callees. Lock-free publication in the SACE development loop is Phase 3
work. [Hot-swap model](../models/sal_hotswap.qnt) ·
[Lean proofs](../proofs/SAL/HotSwap.lean) ·
[WASM execution test](../crates/sal-burnin/src/quality_suites/swap.rs)

## 5. Phase 0 and Phase 3 status

| Capability | Phase 0 today | Phase 3 plan |
| --- | --- | --- |
| Multi-core execution | Host-owned OS workers and concurrent runtime burn-in. | SAL scoped tasks on a work-stealing scheduler. |
| Ownership and effects | Checked `read`, `edit`, `take`, effect budgets, and linear `must` in the supported core. | Apply the same checks to task boundaries and typed channel transfers. |
| Copy-on-write | List and map isolation and reference-counted drops in the runtime. | Preserve value isolation as tasks exchange values across workers. |
| Waiting and cancellation | Effect contracts and modeled scheduling and resource transitions. | Cooperative waits with ordinary call syntax, plus scope-bound cancellation and joins. |
| Deterministic replay | Seeded model and stress harnesses with planted fault checks. | Replay application tasks and injected host effects through a simulation scheduler. |
| Live hot-swap | Epoch model, Lean proofs, and a host-managed WASM execution test. | Integrate compatible symbol publication and epoch retirement into the SACE workflow. |

[SAL overview](../README.md) · [Design philosophy](PHILOSOPHY.md) ·
[Delivery roadmap](ROADMAP.md)
