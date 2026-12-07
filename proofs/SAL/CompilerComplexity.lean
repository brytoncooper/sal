import SAL.Complexity.Cached
import SAL.Complexity.Examples

namespace SAL.Complexity

open SAL.Codegen

/-- Connected composition with SACE O(1) body-edit locality and maintained reverse index:
    for any bridge `symOf`, a body edit via `Repo.applyEdit` re-compiles 1 symbol (`workSet = [id]`,
    `(compileWorkSet ...).length = 1`), preserves `RepoSound` + `IndexExact`, and bounds total
    `workSetPipelineWork` across the work set linearly (`≤ 5 * expr.size`) in that edited symbol's AST. -/
theorem body_edit_single_symbol_linear
    {Artifact : Type} (emit : SAL.Sace.ContentKey → Artifact) (cache : SAL.Sace.Cache Artifact)
    (symOf : SAL.Sace.Symbol → Budget × Context × Expr)
    {oldRepo : SAL.Sace.Repo} {id : SAL.Sace.SymId}
    {before : SAL.Sace.Symbol} {body : SAL.Sace.Body}
    (oldSound : SAL.Sace.RepoSound oldRepo) (oldExact : oldRepo.IndexExact)
    (oldEntry : oldRepo.lookup id = some before)
    (checks : SAL.Sace.checkSymbol oldRepo.contracts { before with body, refs := body.refs } = true)
    {ty : Ty} {output : Context} {erased : ErasedExpr}
    (compiled :
      let updated := { before with body, refs := body.refs }
      let (budget, input, expr) := symOf updated
      SAL.compileChecked budget input expr = .ok (ty, output, erased)) :
    let updated := { before with body, refs := body.refs }
    let newRepo := oldRepo.applyEdit id (some updated)
    let (budget, input, expr) := symOf updated
    (SAL.Sace.workSet oldRepo newRepo [id]).toList = [id] ∧
    (SAL.Sace.compileWorkSet emit cache oldRepo newRepo [id]).length = 1 ∧
    SAL.Sace.RepoSound newRepo ∧ newRepo.IndexExact ∧
    workSetPipelineWork symOf oldRepo newRepo [id] ≤ 5 * expr.size ∧
    (checkCosted budget input expr).1 = .ok (ty, output) ∧
    frameDepth erased ≤ expr.size := by
  let updated : SAL.Sace.Symbol := { before with body, refs := body.refs }
  let newRepo : SAL.Sace.Repo := oldRepo.applyEdit id (some updated)
  obtain ⟨hSingleton, hSound, hExact⟩ :=
    SAL.Sace.applyEdit_body_locality_o1 oldSound oldExact oldEntry checks
  have hLookup : newRepo.lookup id = some updated :=
    SAL.Sace.applyEdit_lookup_self oldRepo id (some updated)
  rcases hSym : symOf updated with ⟨budget, input, expr⟩
  have compiled' : SAL.compileChecked budget input expr = .ok (ty, output, erased) := by
    simpa [updated, hSym] using compiled
  obtain ⟨hEq, _, _, _, _, hDepth, hBound⟩ := compile_pipeline_linear budget input expr
  obtain ⟨_, hTreeTotal⟩ := hBound ty output erased compiled'
  have hCompiled := compiled'
  simp only [SAL.compileChecked, SAL.Check.bind_eq_ok, Pure.pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at hCompiled
  obtain ⟨⟨ty0, out0⟩, hOk, rfl, rfl, rfl⟩ := hCompiled
  have hSingleton' : (SAL.Sace.workSet oldRepo newRepo [id]).toList = [id] := hSingleton
  have hWork : workSetPipelineWork symOf oldRepo newRepo [id] =
      (checkCosted budget input expr).2 + (SAL.erase expr).size +
        wasmProgramSize (compileWasm (SAL.erase expr)) := by
    unfold workSetPipelineWork; rw [hSingleton']; simp [symbolPipelineWork, hLookup, hSym]
  change (SAL.Sace.workSet oldRepo newRepo [id]).toList = [id] ∧
    (SAL.Sace.compileWorkSet emit cache oldRepo newRepo [id]).length = 1 ∧
    SAL.Sace.RepoSound newRepo ∧ newRepo.IndexExact ∧
    workSetPipelineWork symOf oldRepo newRepo [id] ≤ 5 * (symOf updated).2.2.size ∧
    (checkCosted (symOf updated).1 (symOf updated).2.1 (symOf updated).2.2).1 = .ok (ty0, out0) ∧
    frameDepth (SAL.erase expr) ≤ (symOf updated).2.2.size
  rw [hSym]
  refine ⟨hSingleton', by simp [SAL.Sace.compileWorkSet, hSingleton'], hSound, hExact,
    by rw [hWork]; exact hTreeTotal, hEq.trans hOk, hDepth⟩

/-- Cache-aware body-edit complexity: on a cache hit (`(compileAt ...).2 = 0`), cache-weighted
    pipeline work is strictly `0`; on any cache miss it remains bounded by `≤ 5 * expr.size`. -/
theorem cache_hit_zero_compile_work
    {Artifact : Type} (emit : SAL.Sace.ContentKey → Artifact) (cache : SAL.Sace.Cache Artifact)
    (symOf : SAL.Sace.Symbol → Budget × Context × Expr)
    {oldRepo : SAL.Sace.Repo} {id : SAL.Sace.SymId}
    {before : SAL.Sace.Symbol} {body : SAL.Sace.Body}
    (oldSound : SAL.Sace.RepoSound oldRepo) (oldExact : oldRepo.IndexExact)
    (oldEntry : oldRepo.lookup id = some before)
    (checks : SAL.Sace.checkSymbol oldRepo.contracts { before with body, refs := body.refs } = true)
    {ty : Ty} {output : Context} {erased : ErasedExpr}
    (compiled :
      let updated := { before with body, refs := body.refs }
      let (budget, input, expr) := symOf updated
      SAL.compileChecked budget input expr = .ok (ty, output, erased)) :
    let updated := { before with body, refs := body.refs }
    let newRepo := oldRepo.applyEdit id (some updated)
    let (_, _, expr) := symOf updated
    ((SAL.Sace.compileAt emit cache newRepo id).2 = 0 →
      cachedWorkSetPipelineWork emit cache symOf oldRepo newRepo [id] = 0) ∧
    cachedWorkSetPipelineWork emit cache symOf oldRepo newRepo [id] ≤ 5 * expr.size := by
  obtain ⟨hSingleton, _, _, _, hWorkLe, _, _⟩ :=
    body_edit_single_symbol_linear emit cache symOf oldSound oldExact oldEntry checks compiled
  refine ⟨?_, Nat.le_trans
    (cachedWorkSetPipelineWork_le_workSetPipelineWork emit cache symOf oldRepo _ [id]) hWorkLe⟩
  intro hZero
  unfold cachedWorkSetPipelineWork
  rw [hSingleton]
  simp [hZero]

end SAL.Complexity
