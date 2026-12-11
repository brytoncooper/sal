<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# SAL documentation

Check and run SAL's symbol-addressed core today. Choose a page by what you want to do.

| Quadrant | Reader's goal | Pages |
| --- | --- | --- |
| Tutorials | Learn by running a small program | [Run the ledger](tutorials/FIRST_PROGRAM.md) |
| How-to guides | Build and validate an output for a target | [Multi-target build guide](guides/MULTI_TARGET.md) |
| Explanation | Understand the design and its tradeoffs | [Philosophy](explanation/PHILOSOPHY.md) · [Architecture decisions](explanation/ARCHITECTURE_DECISIONS.md) · [Concurrency](explanation/CONCURRENCY.md) · [Formal verification](explanation/FORMAL_VERIFICATION.md) |
| Reference | Look up syntax, a contract, or an asset | [Cheat sheet](reference/CHEATSHEET.md) · [Spec](reference/SPEC.md) · [Symbol-store contract](reference/SYMBOL_STORE_CONTRACT.md) · [Cryptography architecture (planned)](reference/CRYPTO_ARCHITECTURE.md) · [UI and HMI architecture](reference/UI_AND_HMI_ARCHITECTURE.md) · [Apollo brand and logo kit](reference/BRAND.md) |

## Where should I start?

- **New to SAL.** Run the [ledger demo](../README.md#quick-start), then keep the [cheat sheet](reference/CHEATSHEET.md) nearby.
- **Systems engineer.** Pick a [compilation target](../README.md#how-one-core-reaches-10-targets), then read about [ownership and concurrency](explanation/CONCURRENCY.md).
- **Formal methods.** Start with the [verification evidence](explanation/FORMAL_VERIFICATION.md), then look up the [language semantics](reference/SPEC.md).
- **Contributor.** Read the [symbol-store contract](reference/SYMBOL_STORE_CONTRACT.md) and [SAL agent rules](../AGENTS.md). Use the [documentation skill](../.agents/skills/sal-docs/SKILL.md) when editing docs.

[Project overview](../README.md) · [Roadmap and phase status](ROADMAP.md)
