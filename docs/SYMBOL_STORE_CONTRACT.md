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

# SAL Versioned Symbol-Store Contract (`SalStore` v1)

## 1. Core Design: Zero Files, 100% Symbol-Addressed

SAL is **not** a file-based programming language.

- **No source files as a semantic unit:** SAL has no `import`, no `mod`, no header files, no include paths, no file-private visibility, and no file-order sensitivity (`ordering_sensitive = false`).
- **Write-time compiler metadata:** Every SAL symbol is stored as a self-describing, content-addressed record carrying everything the compiler needs at write time:
  1. `sym_id` — stable, globally unique symbol identifier
  2. `contract` — parameter types + MVS modes (`read` / `edit` / `take`), return type, effect budget, `must` linearity, `Secret` labels, and ABI/layout hash
  3. `body` — parsed, symbol-resolved IR (callees referenced directly by `SymId`, never by string path search)
  4. `refs` — exact outgoing `SymId` dependency edges
  5. `reverse_index` — exact incoming caller edges maintained on every edit
  6. `artifacts` — content-addressed compiled code & verification certificates keyed by `ContentKey = (body, contract, refContracts)`
- **Why this makes the compiler extraordinarily fast:** Because types, contracts, and dependency relationships are already attached as first-class metadata in the store, the compiler does **zero file scanning, zero re-parsing of untouched code, and zero global name resolution**.
  - A body-only edit preserving `contract` checks and emits **literally 1 symbol ($O(1)$)** — proven in `proofs/SAL/Sace/Locality.lean` (`body_edit_locality_o1`).
  - A contract-changing edit checks and emits **only** the edited symbols plus their direct callers ($O(|E| + |\text{callers}|)$) — proven in `contract_edit_exact_impact`.
  - A contract-preserving symbol hot-swap is an **$O(1)$ atomic dispatch flip** with epoch-safe code retirement.

## 2. The Protection Problem: SACE as a Superpower, Never a Single Point of Failure

SAL compiles **straight from SACE** as its primary live store, gaining:
- Symbol-level MVCC parallelism (10–20+ agents editing symbols concurrently without file conflicts)
- Live pre-maintained reverse-dependency graphs (`callers`, `impacted`)
- Architectural guardrails (`sace.toml`), `seam_signals`, and `slice_pr`

At the same time, **SAL must remain 100% stable even if SACE refactors its internal Rust crates, redeploys a stock server, or is temporarily unavailable.** SAL must never couple its compiler core (`sal-core`, `sal-codegen`, `sal-cli`, `proofs/`) to SACE's moving internal crates (`sace-engine`, `sace-sgp`, `sace-server`).

## 3. Frozen `SalStore` v1 Interface

All SAL tooling, verification, compilation, and hot-swapping talk **only** to a frozen, versioned 5-read + 1-write symbol-store contract (`SalStore` v1):

### Read Operations (Compiler, Verifier & Hot-Swapper)
1. `get_symbol(sym_id) -> Option<SymbolRecord>` — returns `{ sym_id, contract, body, refs }` directly from the graph.
2. `get_contract(sym_id) -> Option<Contract>` — boundary metadata only (excludes body; never changes on body-only edits).
3. `get_callers(sym_id) -> Vec<SymId>` — exact incoming edges from the maintained `reverse_index` (`IndexExact`).
4. `get_artifact(content_key) -> Option<CompiledBlob>` — content-addressed lookup for cached machine code, WASM, or proof certificates.
5. `changed_since(rev) -> Vec<SymId>` — exact delta of symbol IDs edited since revision `rev`.

### Write Operation (Store Maintenance)
6. `apply_edit(edit_batch) -> Result<Rev, StoreError>` — atomically inserts, updates, or deletes symbols while incrementally updating `reverse_index` in $O(|\text{oldRefs}| + |\text{newRefs}|)$ time so `IndexExact` holds after every commit.

### Wire & Protocol Rules
- **Versioned & additive-only:** `SalStore` v1 schemas carry an explicit `protocol_version = 1` and canonical deterministic serialization (sorted maps/sets, zero `HashMap` ordering). Breaking changes require `SalStore` v2 with side-by-side compatibility.
- **No SACE internal Rust types across the boundary:** `sal-core` and `sal-codegen` depend only on `SalStore` v1 types — never on `sace-model`, `sace-engine`, or `sace-server`.

## 4. Two First-Class Implementations (Both 100% Symbol-Addressed, Zero Files)

1. **SACE Backend (Primary Live Superpower):**
   - Connects via SACE's versioned stdio/IPC adapter protocol (`sace-adapter-stdio`) or optional `sal=builtin` host registration.
   - Using the versioned sidecar protocol guarantees stock `sace-server` upgrades keep serving SAL repos without recompiling `sace-server`.
   - Provides multi-agent MVCC, server-side test sandboxes, `sace.toml` enforcement, and `slice_pr`.
2. **Embedded `.salstore` Snapshot Store (Zero-Dependency Escape Hatch):**
   - A small (~200-line), self-contained content-addressed local symbol database implementing the **exact same `SalStore` v1 contract** — still **100% symbol-addressed, ZERO source files**.
   - Enables offline builds, reproducible archival snapshots, standalone distribution, and Stage 1 self-hosting bootstrap even if no SACE server is running.
   - Because `SAL.SaceLocality` proves incremental soundness and $O(1)$ speed over the abstract `Repo` (`SalStore` v1) interface, **both SACE and `.salstore` inherit the exact same Lean 4 guarantees.**

## 5. Adapter Coupling Guardrails

- Pin any SACE crate dependency in `crates/sal-sace` to an exact commit or release tag (never floating `branch = "main"` for releases).
- Keep `crates/sal-sace` strictly isolated from `sal-core` and `sal-codegen` (already enforced by `sace.toml` `forbid_import`).
- Never design any SAL language feature, compiler pass, or formal proof around text files, directories, or disk paths.
