import Lean

/-!
# `sal-axiom-audit`: kernel-level axiom gate for the SAL proofs

Imports the given root modules (default `SAL`) from compiled `.olean` files, then walks the
type and value of every declaration defined in a module under one of those roots,
transitively. The walk is the one `Lean.collectAxioms` performs, but it never consults the
per-module axiom summaries stored in `.olean` files: every body is walked directly.

The gate fails (exit code 1) when any audited declaration depends on an axiom outside the
standard three `propext`, `Classical.choice` and `Quot.sound`. That catches `sorryAx`,
`Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide`, `bv_decide`), the auxiliary
axioms `bv_decide` adds for its SAT certificates, and any user `axiom` (even an unused one:
it is itself an audited declaration). Usage: `lake exe sal-axiom-audit [Root ...]`.
-/

namespace SAL.AxiomAudit

open Lean

/-- The only axioms SAL proofs may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `true` when `mod` is one of the `roots` or a submodule of one. -/
def underRoots (roots : Array Name) (mod : Name) : Bool :=
  roots.any (·.isPrefixOf mod)

/-- Every constant defined in a module under `roots`, sorted by name for stable output. -/
def auditedConstants (env : Environment) (roots : Array Name) : Array Name :=
  let names := env.constants.fold (init := #[]) fun acc name _ =>
    match env.getModuleIdxFor? name with
    | some idx =>
      match env.header.moduleNames[idx.toNat]? with
      | some mod => if underRoots roots mod then acc.push name else acc
      | none => acc
    | none => acc
  names.qsort Name.lt

/-- One audited declaration whose axiom closure leaves the allowed set. -/
structure Violation where
  decl : Name
  bad : Array Name

/-- Per-constant cache of the (transitive) axioms each visited constant depends on. -/
abbrev AxiomCache := NameMap NameSet

/-- Adds every axiom in `axs` to `acc`. -/
def unionInto (acc axs : NameSet) : NameSet :=
  axs.foldl (init := acc) fun s a => s.insert a

/-- The axioms `c` depends on. A sentinel empty cache entry breaks the cycles between an
inductive type and its constructors. -/
partial def axiomsOf (env : Environment) (c : Name) : StateM AxiomCache NameSet := do
  if let some axs := (← get).find? c then
    return axs
  modify (·.insert c {})
  let viaExpr (acc : NameSet) (e : Expr) : StateM AxiomCache NameSet :=
    e.getUsedConstants.foldlM (init := acc) fun acc d => do
      return unionInto acc (← axiomsOf env d)
  let axs ← match env.find? c with
    | some (.axiomInfo v) => viaExpr (NameSet.empty.insert c) v.type
    | some (.defnInfo v) => do viaExpr (← viaExpr {} v.type) v.value
    | some (.thmInfo v) => do viaExpr (← viaExpr {} v.type) v.value
    | some (.opaqueInfo v) => do viaExpr (← viaExpr {} v.type) v.value
    | some (.quotInfo _) => pure {}
    | some (.ctorInfo v) => viaExpr {} v.type
    | some (.recInfo v) => viaExpr {} v.type
    | some (.inductInfo v) => do
      let tyAxs ← viaExpr {} v.type
      v.ctors.foldlM (init := tyAxs) fun acc ctor => do
        return unionInto acc (← axiomsOf env ctor)
    | none => pure {}
  modify (·.insert c axs)
  return axs

/-- Walks every audited constant (one shared cache), then returns the violations and the
sorted union of every axiom used. -/
def findViolations (env : Environment) (decls : Array Name) : Array Violation × Array Name :=
  Id.run do
    let mut cache : AxiomCache := {}
    let mut violations : Array Violation := #[]
    let mut used : NameSet := {}
    for d in decls do
      let (axs, cache') := (axiomsOf env d).run cache
      cache := cache'
      used := unionInto used axs
      let bad := (axs.toArray.filter (fun a => !allowedAxioms.contains a)).qsort Name.lt
      if !bad.isEmpty then
        violations := violations.push { decl := d, bad }
    return (violations, used.toArray.qsort Name.lt)

/-- Parses command-line module names (default `SAL`). -/
def parseRoots (args : List String) : Array Name :=
  if args.isEmpty then #[`SAL] else (args.map String.toName).toArray

def run (args : List String) : IO UInt32 := do
  let roots := parseRoots args
  initSearchPath (← findSysroot)
  let env ← importModules (roots.map fun m => { module := m }) {} (trustLevel := 0)
  let mods := env.header.moduleNames.filter (underRoots roots)
  let decls := auditedConstants env roots
  if decls.isEmpty then
    IO.eprintln s!"AXIOM_AUDIT FAIL no declarations found under roots {roots}"
    return 2
  let (violations, used) := findViolations env decls
  for v in violations.toList.take 50 do
    IO.eprintln s!"VIOLATION {v.decl} depends on {v.bad.toList}"
  let status := if violations.isEmpty then "PASS" else "FAIL"
  IO.println s!"AXIOM_AUDIT {status} roots={roots.toList} modules={mods.size} \
    decls={decls.size} axioms_used={used.toList} allowed={allowedAxioms} \
    violations={violations.size}"
  return if violations.isEmpty then 0 else 1

end SAL.AxiomAudit

def main (args : List String) : IO UInt32 :=
  SAL.AxiomAudit.run args
