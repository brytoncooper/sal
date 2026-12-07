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

# SAL roadmap

SAL starts with checked semantics, a symbol graph, and a compiler that can exercise the same core across very different targets. The next phases turn those pieces into an application language, then a daily-driver workflow and a public release.

| Phase | Status | What engineers will be able to do |
| --- | --- | --- |
| **0 · Foundation and verification** | Core implemented, foundation wrap-up | Check, run, build, and emit prototype programs, and inspect the formal and runtime evidence. |
| **1 · Real programs and Stdlib v1** | Planned | Write useful applications with cleaner syntax, typed errors, general-purpose collections, and effect-tracked I/O. |
| **2 · Daily-driver DX and native SACE** | Planned | Build and navigate symbol-addressed applications through an integrated CLI, LSP, and SACE workflow. |
| **3 · Structured concurrency and platform bridges** | Planned | Run replayable task graphs, connect to platform hosts, and hot-swap compatible symbols in development. |
| **4 · Optimization, flagship apps, and public v0.1** | Planned | Evaluate end-to-end applications and use documented, packaged toolchains for the public release. |

## Phase 0 — Foundation and verification

The foundation is implemented. The Rust compiler has a lexer, parser, formatter, local checker, Cranelift JIT, native AOT, WASM 1.0 and source emitters. It checks types, nominal units, MVS exclusivity, effect budgets, linear `must`, use after move, secret flow, and exhaustive statement `match` in the supported core. The prototype CLI works on text projections, and `sal-sace` provides a `SalAdapter` library with import and scoped validation over SACE snapshots.

Lean 4, Quint and Apalache, deterministic simulation, and differential execution underpin the checked core. See the [Phase 0 scorecard](../README.md#verified-by-numbers) for measured results, and the [formal verification notes](FORMAL_VERIFICATION.md) for the development history. Try the [Quick start](../README.md#quick-start) for current commands and the [target table](../README.md#how-one-core-reaches-10-targets) for implemented compilation paths.

## Phase 1 — Real programs and Stdlib v1

- **Everyday syntax.** Make the already supported pure-by-default signatures idiomatic. Add `var` and expression-valued `match` and `if`, remove standalone `do` from function bodies, and retain `end`-closed blocks and explicit public contracts.
- **Generics with a small surface.** Build out generic containers and support Gleam-style lowercase opaque type parameters. A generic helper can pass, return, or store its values. Type-specific behavior comes from an explicit function argument or a concrete type. Specialize on concrete types and cache the result in SACE using the symbol, type arguments, and dependency contracts. There is no trait solver.
- **Closures and typed outcomes.** Add closures with captures that obey MVS and the enclosing effect contract. Establish `Result` and `Option` as the everyday interfaces for recoverable errors and absence, including clear propagation syntax.
- **Stdlib v1.** Provide files, JSON, HTTP, time, crypto, and SQLite through explicit effect boundaries. Pure parsing and transformations stay callable from pure functions. Files, network access, clocks, entropy, and SQLite/C FFI use checked effects and host capabilities.

Phase 1 should support programs with ordinary I/O and recoverable failures while preserving what Phase 0 checks about ownership, effects, and portability. See [Phase 1 syntax sketches](../README.md#phase-1-language-design).

## Phase 2 — Daily-driver DX and native SACE

- **Native SACE workflow.** Wire the existing `SalAdapter` into a supported SACE host integration. Build symbol-first commands over the versioned `SalStore` v1 boundary for checking, running, building, testing, and inspecting dependencies. Carry validation and cache locality into the normal developer workflow.
- **CLI, LSP, and diagnostics.** Turn the current `sal` prototype into a daily tool. Map diagnostics to symbols and readable spans. Aim for Rust-grade errors with clear causes and actionable suggestions, plus editor navigation, completion, and rename.
- **Symbol-addressed packages.** Define package identity, public contracts, and reproducible resolution. Resolve dependencies by symbol and package identity independent of projection paths. Support portable snapshot workflows through the same [symbol-store contract](SYMBOL_STORE_CONTRACT.md).

## Phase 3 — Structured concurrency and platform bridges

- **Structured concurrency.** Add scoped tasks and channels, with deterministic scheduling in simulation, explicit ownership transfer, replayable faults, and zero function coloring. Make a task's completion and cancellation part of its parent scope. The present model coverage and planned runtime behavior are documented in [Concurrency](CONCURRENCY.md).
- **Browser and GPU.** Package the WASM, WebGPU, and JavaScript bridges into a browser workflow. Keep host capabilities explicit and use the WGSL subset for compute kernels.
- **Mobile.** Package Swift bindings for iOS and Kotlin bindings for Android, with documented ownership and effect boundaries across the host interface.
- **Embedded and industrial.** Package embedded runtimes and PLC Structured Text integration around target toolchains, device I/O, and scan loops. The [UI and HMI design](UI_AND_HMI_ARCHITECTURE.md) describes a pure update/view core with platform rendering at the edge.
- **Live hot-swap.** Connect the epoch-pinned, contract-preserving swap design to the SACE development loop. Active calls keep the code they entered, and staged incompatible replacements leave the previous dispatch intact.

## Phase 4 — Optimization, flagship apps, and public v0.1

Profile real workloads and optimize the common lowering path, runtime allocation, target code size, and incremental development loop. Use existing checks to guard the semantics during performance work.

Build flagship applications that exercise the library, packages, tooling, concurrency, and host integration together. Publish the supported target matrix, reproducible examples, and release packages with the public v0.1 so engineers can evaluate an entire workflow.

Longer-term research includes self-hosting, deeper contract discharge, and mechanically linking executable SAL symbols to Lean proofs. The [earlier vision notes](VISION_AND_ROADMAP.md) retain those ideas and the original stage terminology. The phase table above is the current delivery plan.
