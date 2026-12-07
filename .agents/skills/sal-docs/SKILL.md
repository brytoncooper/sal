---
name: sal-docs
description: Write, review, or reorganize SAL technical and product documentation. Use for the README, roadmap, tutorials, guides, explanations, reference pages, and verification claims.
---

# Write SAL documentation

Start with the reader's goal. Identify what they can use today, the shortest way to try it, and the source that backs each claim. Read the [documentation hub](../../../docs/README.md) to find the canonical page before adding a page.

## Give each page one job

| Reader's question | Diátaxis quadrant | Home | What belongs there |
| --- | --- | --- | --- |
| How do I learn this? | Tutorial | `docs/tutorials/` | A guided, runnable lesson with checkpoints and a concrete result. Start with `FIRST_PROGRAM.md`. |
| How do I get this done? | How-to guide | `docs/guides/` | A task with prerequisites, commands, expected outputs, and recovery steps. Put target workflows in `MULTI_TARGET.md`. |
| Why does SAL work this way? | Explanation | `docs/explanation/` | Design choices, tradeoffs, and the scope of guarantees. Use `PHILOSOPHY.md`, `CONCURRENCY.md`, and `FORMAL_VERIFICATION.md`. |
| What exactly is supported? | Reference | `docs/reference/` | Lookup material. Use `CHEATSHEET.md` for syntax at a glance, `SPEC.md` for normative semantics, `SYMBOL_STORE_CONTRACT.md` for the store boundary, `UI_AND_HMI_ARCHITECTURE.md` for host architecture, and `BRAND.md` for Apollo assets. |

The root `README.md` owns the product pitch, a runnable example, and navigation. `docs/README.md` routes readers by goal. `docs/ROADMAP.md` owns phase status and future commitments. Keep these entry points brief and link to the quadrant that owns the detail.

Choose one quadrant per page. Link to another page when readers need background or a procedure. When moving a page, update inbound links in the same wave and remove the superseded copy. Keep every page reachable from the hub or a page it links to.

## Lead with the outcome

- Follow Google Developer Documentation's task-oriented structure, Stripe's runnable examples, and TigerBeetle's precision about system guarantees. Write short, active sentences and use concrete terms.
- Lead with why the reader should care. On entry points and hands-on pages, put a runnable command or a complete example within the first 20 seconds of reading. Give the expected output and move setup details and edge cases below the common path.
- Label capabilities and examples **Phase 0 (live)** or **Phase 1+ (planned)**. Use the exact phase number when known. Explain that `.sal` text is a projection and symbols carry identity and dependencies. State target-specific limits where they matter.
- Report measured numbers with the run, units, and evidence. Separate unbounded theorems, bounded model checks, simulations, and observed execution. A proof covers its formal model. A burn-in count describes the workload that ran. Update run totals only when you can point to the new evidence.

## Use the Apollo assets

Center a dark/light `<picture>` in the root README with `assets/logo/sal-apollo-banner-dark.svg` and `assets/logo/sal-apollo-banner-light.svg`. Use the compact mark on documentation pages. Adjust the relative path to the page depth. For a quadrant page:

```html
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>
```

Use the Apollo palette for visual accents and Shields.io badges. Slate `#171B20`, cream `#F4EBD9`, terracotta `#D86036`, ochre `#C99536`, and teal `#477F91`. Use descriptive alt text and link badges to the evidence, target list, or license. Keep diagrams legible in both themes.

## Verify before publishing

- [ ] Resolve relative links, heading anchors, and HTML `src` and `srcset` paths against the published tree. Check inbound links after a rename or heading change.
- [ ] Parse and render every changed Mermaid diagram. Use descriptive node IDs such as `symGraph` and `checkedCore`. Keep reserved words such as `graph`, `end`, and `subgraph` out of node IDs.
- [ ] Check every Phase 0 SAL block with `cargo run -p sal-cli -- check <projection.sal>`. Extract the exact block into a temporary projection and supply any documented fixture it depends on. Run command examples and compare their output with the page. Keep planned examples labeled.
- [ ] Trace each number and guarantee to named evidence. Match the measured scope, backend, and result.
- [ ] Keep every changed file below 450 lines, with one canonical home per topic and a route to each page. Review `sgp diff --validate` before committing to SAL `main`.
