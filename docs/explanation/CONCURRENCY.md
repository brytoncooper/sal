<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Concurrency in SAL

In **Phase 0 (live)**, a host can call compiled SAL on multiple OS threads when its backend and runtime contracts allow it. A host can hand each worker a different shard of input, give it independent writable outputs, and combine those outputs in a defined order. A WASM host can run separate instances on separate workers. **Phase 3 (planned)** brings lightweight fibers, scoped tasks, and typed channels into SAL.

## Where data races come from

A data race occurs when two threads access the same memory, at least one access writes, and the accesses lack the synchronization needed to order them. In a shared counter, two workers can each read 10 and write back 11, losing an increment.

| Language | How it handles data races | What a programmer manages |
| --- | --- | --- |
| C / C++ | Conflicting non-atomic accesses can cause undefined behavior. | Locks, atomics, object lifetimes, and runtime race hunting. |
| Go | Shared-memory races can compile. | Locks, channels, atomics, and a tracing GC. |
| Rust | Safe Rust rules out data races with borrowing and thread-safety bounds. | Borrow splitting, lifetimes, `Send`/`Sync`, and synchronized sharing. |
| **SAL** | Exclusive mutation in the checked core. | `read` / `edit` / `take`. |

## How values keep mutation local

Mutable Value Semantics gives `read` callers immutable access, an `edit` caller exclusive mutation, and a `take` caller ownership of the moved value. The checker rejects simultaneous conflicting access and use after move. Mutable aliases cannot escape the call. These rules avoid `'a` annotations and let independent calls edit disjoint values in parallel.

Copy-on-write lets distinct values share an immutable backing buffer. An exclusive owner can reuse a unique buffer. When a buffer is shared, a writer edits a private copy and the readers keep their original contents. Reference counts and deterministic scope exits reclaim storage without tracing GC. The Phase 0 native list and map runtime protects shared handle tables with mutexes. The safety of an embedding still depends on the host respecting SAL's ownership and effect boundaries. [MVS formal model](../../proofs/SAL/MvsMemory.lean) · [CoW runtime](../../crates/sal-codegen/src/runtime/cow.rs)

Pure-by-default calls rule out hidden I/O and ambient mutable state in the checked core. With a fixed input, a pure call has a deterministic outcome, including its edits to explicitly supplied values. A host that collects results in arrival order can still observe schedule-dependent ordering. The Phase 0 burn-in recorded **207.9 million concurrent runtime operations** across 96 AWS cores with zero observed races or leaks in that workload. [Burn-in scope](FORMAL_VERIFICATION.md#96-core-aws-burn-in)

## Structured concurrency and zero function coloring

**Phase 1.0 (planned).** Model cancellation in Quint and Lean 4 before implementing the runtime. Every live linear `must` handle has exactly one accountable owner across every transition, including failed delivery and asynchronous cancellation. A successful `take` transfers the obligation. Consumption discharges it.

**Phase 3 (planned).** A parent scope owns its spawned tasks. Tasks exchange values through typed channels. On cancellation, the parent signals its children, waits for cleanup, and joins them before returning.

```mermaid
flowchart TD
    taskScope["Parent scope spawns children"] --> workerTasks["Children work and send typed results"]
    workerTasks --> joinChildren["Parent joins every child"]
    taskScope --> cancelChildren["Cancellation signals children"]
    cancelChildren --> finishCleanup["Children resolve pending transfers and clean up"]
    finishCleanup --> joinChildren
    joinChildren --> scopeExit["Parent scope exits"]
    classDef action fill:#171B20,color:#F4EBD9,stroke:#477F91
    classDef outcome fill:#F4EBD9,color:#171B20,stroke:#C99536
    class taskScope,workerTasks,cancelChildren,finishCleanup action
    class joinChildren,scopeExit outcome
```

Lightweight fibers suspend at supported I/O waits so another task can run on the same worker. The compiler derives a `may_suspend` bit and propagates it through calls. Call syntax stays uniform, with zero function coloring. Effect budgets still govern file and network I/O. Phase 4+ can use the bit to lower hot paths to stackless continuations.

## Replay schedules and pin live code

Deterministic simulation testing (DST) controls the initial state, scheduling choices, and host responses so a failing interleaving can be replayed. The Phase 0 model covers message loss, duplication, reordering, skewed clocks, and crash/restart. It tracks delivery tickets so a planted replay bug is caught as duplicate execution. [DST model](../../models/sal_dst_interleaving.qnt) · [Planted replay bug](../../models/sal_dst_interleaving_bug.qnt)

Epoch-pinned hot-swap lets an active call finish on the version it entered. After validating a compatible replacement, an atomic dispatch update sends new calls to it. Old code can be retired once dispatch no longer selects it and its final pin is released. A replacement with a mismatched ABI leaves current dispatch in place. The model covers retirement and rollback, and the Phase 0 WASM harness tests concurrent callers using an `RwLock`. Lock-free publication and dispatch without pausing all workers is the Phase 3 integration goal. [Hot-swap model](../../models/sal_hotswap.qnt) · [Lean proofs](../../proofs/SAL/HotSwap.lean) · [WASM harness](../../crates/sal-burnin/src/quality_suites/swap.rs)

## Delivery status

| Capability | Phase 0 (live) | Phase 3 (planned) |
| --- | --- | --- |
| Multicore execution | Host-owned workers. | Scoped SAL tasks and work stealing. |
| Ownership | Checked parameter modes and effect budgets. | One accountable owner through transfer and cancellation. |
| Waiting | Effect contracts and modeled transitions. | Fibers suspend at supported waits. |
| Replay | Seeded models and stress harnesses. | Replay application tasks and injected effects. |
| Hot-swap | Epoch model, proofs, and WASM harness. | Lock-free dispatch and epoch retirement in SACE. |

[Design philosophy](PHILOSOPHY.md) · [Roadmap](../ROADMAP.md)
