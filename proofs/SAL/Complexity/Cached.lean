import SAL.Check.GuardProofs
import SAL.Complexity.Size
import SAL.Complexity.CheckCost
import SAL.Complexity.Lowering
import SAL.Sace.Locality
import SAL.Sace.Cache

namespace SAL.Complexity

open SAL.Codegen

/-- Per-symbol AST-visit + erased-AST + nested WASM tree size bound. -/
def symbolPipelineWork (symOf : SAL.Sace.Symbol → Budget × Context × Expr)
    (repo : SAL.Sace.Repo) (id : SAL.Sace.SymId) : Nat :=
  match repo.lookup id with
  | none => 0
  | some sym =>
    let (budget, input, expr) := symOf sym
    (checkCosted budget input expr).2 + (SAL.erase expr).size +
      wasmProgramSize (compileWasm (SAL.erase expr))

/-- Sum of AST-visit and emitted IR/WASM tree sizes across the SACE work set. -/
def workSetPipelineWork (symOf : SAL.Sace.Symbol → Budget × Context × Expr)
    (oldRepo newRepo : SAL.Sace.Repo) (edited : List SAL.Sace.SymId) : Nat :=
  ((SAL.Sace.workSet oldRepo newRepo edited).toList.map (symbolPipelineWork symOf newRepo)).sum

/-- Cache-weighted pipeline work across the SACE work set: cache hits contribute 0 compile work. -/
def cachedWorkSetPipelineWork {Artifact : Type} (emit : SAL.Sace.ContentKey → Artifact)
    (cache : SAL.Sace.Cache Artifact) (symOf : SAL.Sace.Symbol → Budget × Context × Expr)
    (oldRepo newRepo : SAL.Sace.Repo) (edited : List SAL.Sace.SymId) : Nat :=
  ((SAL.Sace.workSet oldRepo newRepo edited).toList.map fun sid =>
    (SAL.Sace.compileAt emit cache newRepo sid).2 * symbolPipelineWork symOf newRepo sid).sum

/-- Linear compiler complexity bound on AST node visits and emitted IR/WASM tree sizes
    (no exponential blowup; assumes O(1) indexed slot/bitset ops and difference-list emission,
    not raw Lean `List` reduction steps): `checkVisits + erasedSize + wasmTreeSize ≤ 5 * expr.size`. -/
theorem compile_pipeline_linear (budget : Budget) (input : Context) (expr : Expr) :
    (checkCosted budget input expr).1 = SAL.check budget input expr ∧
    (checkCosted budget input expr).2 ≤ expr.size ∧
    (SAL.erase expr).size ≤ expr.size ∧
    (compileWasm (SAL.erase expr)).length ≤ 3 * expr.size ∧
    wasmProgramSize (compileWasm (SAL.erase expr)) ≤ 3 * expr.size ∧
    frameDepth (SAL.erase expr) ≤ expr.size ∧
    (∀ ty output erased,
      SAL.compileChecked budget input expr = .ok (ty, output, erased) →
      (checkCosted budget input expr).2 + erased.size + (compileWasm erased).length ≤ 5 * expr.size ∧
      (checkCosted budget input expr).2 + erased.size + wasmProgramSize (compileWasm erased) ≤ 5 * expr.size) := by
  have hEq := checkCosted_eq_check budget input expr
  have hVisits := check_steps_linear budget input expr
  have hErase := erase_size_linear expr
  have hTree := wasm_tree_size_linear (SAL.erase expr)
  have hCode := wasm_code_size_linear (SAL.erase expr)
  have hDepth := frame_depth_linear (SAL.erase expr)
  refine ⟨hEq, hVisits, hErase, by omega, by omega, by omega, ?_⟩
  intro ty output erased compiled
  simp only [SAL.compileChecked, SAL.Check.bind_eq_ok, Pure.pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at compiled
  obtain ⟨⟨_, _⟩, _, rfl, rfl, rfl⟩ := compiled
  exact ⟨by omega, by omega⟩

theorem compileAt_count_le_one {Artifact : Type} (emit : SAL.Sace.ContentKey → Artifact)
    (cache : SAL.Sace.Cache Artifact) (repo : SAL.Sace.Repo) (id : SAL.Sace.SymId) :
    (SAL.Sace.compileAt emit cache repo id).2 ≤ 1 := by
  unfold SAL.Sace.compileAt
  cases repo.lookup id with
  | none => simp
  | some sym =>
    by_cases hId : sym.id = id
    · simp only [hId, ↓reduceIte, SAL.Sace.compileCached]
      by_cases hR : sym.refs = sym.body.refs
      · simp only [hR, ↓reduceIte]
        cases cache (SAL.Sace.contentKey repo.contracts sym) with
        | none => simp
        | some _ => simp
      · simp [hR]
    · simp [hId]

private theorem list_sum_map_le {α : Type} (f g : α → Nat) (h : ∀ x, f x ≤ g x) :
    ∀ xs : List α, (xs.map f).sum ≤ (xs.map g).sum
  | [] => Nat.le_refl 0
  | x :: xs => Nat.add_le_add (h x) (list_sum_map_le f g h xs)

theorem cachedWorkSetPipelineWork_le_workSetPipelineWork {Artifact : Type}
    (emit : SAL.Sace.ContentKey → Artifact) (cache : SAL.Sace.Cache Artifact)
    (symOf : SAL.Sace.Symbol → Budget × Context × Expr)
    (oldRepo newRepo : SAL.Sace.Repo) (edited : List SAL.Sace.SymId) :
    cachedWorkSetPipelineWork emit cache symOf oldRepo newRepo edited ≤
      workSetPipelineWork symOf oldRepo newRepo edited := by
  apply list_sum_map_le
  intro sid
  have hLe := compileAt_count_le_one emit cache newRepo sid
  simpa using Nat.mul_le_mul_right (symbolPipelineWork symOf newRepo sid) hLe

theorem cache_hit_compileAt_zero {Artifact : Type} {emit : SAL.Sace.ContentKey → Artifact}
    {cache : SAL.Sace.Cache Artifact} {repo : SAL.Sace.Repo} {id : SAL.Sace.SymId}
    {sym : SAL.Sace.Symbol} {cached : Option Artifact}
    (hLookup : repo.lookup id = some sym) (hId : sym.id = id) (hRefs : sym.refs = sym.body.refs)
    (hHit : cache (SAL.Sace.contentKey repo.contracts sym) = some cached) :
    (SAL.Sace.compileAt emit cache repo id).2 = 0 := by
  simp [SAL.Sace.compileAt, SAL.Sace.compileCached, hLookup, hId, hRefs, hHit]

end SAL.Complexity
