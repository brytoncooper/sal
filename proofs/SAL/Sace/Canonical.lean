import SAL.Sace.IndexMaint

namespace SAL.Sace

private theorem eq_of_ordered_mem_iff {xs ys : List SymId}
    (hx : xs.Pairwise (fun a b => compare a b = .lt))
    (hy : ys.Pairwise (fun a b => compare a b = .lt))
    (hMem : ∀ z, z ∈ xs ↔ z ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ => exact absurd ((hMem y).mpr List.mem_cons_self) List.not_mem_nil
  | cons x xs ih =>
    cases ys with
    | nil => exact absurd ((hMem x).mp List.mem_cons_self) List.not_mem_nil
    | cons y ys =>
      rw [List.pairwise_cons] at hx hy
      have hxy : x = y := by
        rcases List.mem_cons.mp ((hMem x).mp List.mem_cons_self) with rfl | hxIn
        · rfl
        · rcases List.mem_cons.mp ((hMem y).mpr List.mem_cons_self) with rfl | hyIn
          · rfl
          · have h := Std.OrientedCmp.eq_swap (cmp := compare) (a := y) (b := x)
            rw [hy.1 x hxIn, hx.1 y hyIn] at h; cases h
      subst hxy
      exact congrArg (x :: ·) (ih hx.2 hy.2 fun z => by
        have h := hMem z; simp only [List.mem_cons] at h
        refine ⟨fun hz => (h.mp (Or.inr hz)).resolve_left fun hzx => ?_,
          fun hz => (h.mpr (Or.inr hz)).resolve_left fun hzx => ?_⟩
        · have hlt := hx.1 z hz; rw [hzx, Std.ReflCmp.compare_self (cmp := compare)] at hlt; cases hlt
        · have hlt := hy.1 z hz; rw [hzx, Std.ReflCmp.compare_self (cmp := compare)] at hlt; cases hlt)

/-- Any two `IndexExact` repos with the same symbol table return identical sorted caller lists. -/
theorem callers_eq_of_indexExact {r₁ r₂ : Repo}
    (hLookup : r₁.lookup = r₂.lookup) (hExact₁ : r₁.IndexExact) (hExact₂ : r₂.IndexExact)
    (target : SymId) : r₁.callers target = r₂.callers target :=
  eq_of_ordered_mem_iff Std.TreeSet.ordered_toList Std.TreeSet.ordered_toList fun caller => by
    rw [hExact₁, hExact₂, hLookup]

theorem applyEdit_lookup_congr {r₁ r₂ : Repo} (h : r₁.lookup = r₂.lookup)
    (id : SymId) (next : Option Symbol) :
    (r₁.applyEdit id next).lookup = (r₂.applyEdit id next).lookup := by
  funext k
  by_cases hk : k = id
  · subst hk; simp [applyEdit_lookup_self]
  · have hne : k ∉ [id] := by simpa using hk
    rw [applyEdit_covered r₁ id next k hne, applyEdit_covered r₂ id next k hne, h]

theorem workSet_eq_of_indexExact {o₁ o₂ n₁ n₂ : Repo} (edited : List SymId)
    (ho : o₁.lookup = o₂.lookup) (hn : n₁.lookup = n₂.lookup)
    (he₁ : n₁.IndexExact) (he₂ : n₂.IndexExact) :
    workSet o₁ n₁ edited = workSet o₂ n₂ edited := by
  have hco : o₁.contracts = o₂.contracts := by funext id; simp only [Repo.contracts, ho]
  have hcn : n₁.contracts = n₂.contracts := by funext id; simp only [Repo.contracts, hn]
  have hca : n₁.callers = n₂.callers := funext (callers_eq_of_indexExact hn he₁ he₂)
  simp only [workSet, impacted, directReverseDeps, changedContracts, hco, hcn, hca]

end SAL.Sace
