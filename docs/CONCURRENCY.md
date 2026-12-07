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

# Concurrency and deterministic simulation

SAL starts with a straightforward ownership rule. An executing call can read a value, edit it exclusively, or take ownership. The concurrency design builds on that rule so task scheduling does not introduce shared mutable aliases.

## Pure work and value isolation

A pure function has an empty effect budget (`effects none`). Given the same inputs, it produces the same result and any changes to its explicitly edited arguments. Independent pure calls are data-race-free and can run in parallel with deterministic results. If one call needs a value produced by another, that dependency still determines the order.

Mutable Value Semantics makes cross-task ownership explicit. `read` gives immutable access. `edit` grants exclusive mutation during a call. `take` moves the value, together with any linear `must` obligation. Transparent copy-on-write can share backing storage between logical values while giving each value an independent view of mutations. A mutable pool belongs to its owner. A generational `Id<Node>` is a checked handle into that pool and grants no independent mutable access.

These are properties of the checked core. The Phase 0 concurrency burn-in exercises the implementation and infrastructure. The application task API is scheduled for Phase 3.

## Scoped tasks and channels

The planned structured-concurrency runtime ties child tasks to a parent scope. A child is joined or cancelled through that scope. Communication goes through channels with explicit value ownership, and resource obligations must survive sends, receives, and cancellation paths.

The design uses ordinary functions with checked effects, including for operations that can suspend. That keeps the call syntax uniform without a parallel ecosystem of async-only functions. Production may run independent work in parallel. In deterministic simulation testing (DST), the scheduler chooses interleavings from controlled inputs so a failure can be replayed.

[`sal_dst_interleaving.qnt`](../models/sal_dst_interleaving.qnt) models actors, messages, and schedule-sensitive failure behavior. It exercises duplicate delivery, reordering, drops, clock skew, and crashes followed by restarts. A [planted replay bug](../models/sal_dst_interleaving_bug.qnt) checks that the invariants detect duplicate execution. These are building blocks for testing the future task and channel runtime. The model also makes pending requests and linear delivery tickets explicit, so a replay can be checked against the state transitions that produced it.

A simulation records scheduling decisions and injected faults. Equal inputs and the same scripted decisions should reproduce the same trace. External responses, clocks, and other host effects must be supplied as controlled inputs for a replay. Different schedules are worth exercising because message order can change observable behavior.

## Epoch-pinned live hot-swap

A call pins the epoch of the code it enters. Publishing a compatible replacement changes one symbol dispatch entry, so later calls can enter the new code while already active calls retain their pinned version. The old artifact remains live until nothing dispatches to it and its active epoch pins are gone. A staged ABI mismatch rolls back without disturbing active calls.

[`sal_hotswap.qnt`](../models/sal_hotswap.qnt) exercises concurrent pins, blocked retirement, ABI rollback, and recovery after a failed allocation. The [Lean hot-swap suite](../proofs/SAL/HotSwap.lean) formalizes the lifecycle. The constant-time dispatch update applies to compatible swaps once the replacement is ready. The time to build and validate the replacement depends on the edited code and its contract.

The planned SACE development loop connects these mechanics to editing and recompilation. DST can then replay schedules where a task enters, a replacement is published, another task enters the new version, and the earlier task finishes. For the integration milestones, see [Phase 3](ROADMAP.md#phase-3--structured-concurrency-and-platform-bridges).
