import SAL.Sace.Model

namespace SAL.Sace

/-- An edit may insert, replace or delete symbols, and must name every changed entry. -/
def EditCovered (oldRepo newRepo : Repo) (edited : List SymId) : Prop :=
  ∀ id, id ∉ edited → newRepo.lookup id = oldRepo.lookup id

def changedContracts (oldRepo newRepo : Repo) (edited : List SymId) : List SymId :=
  edited.filter fun id => decide (oldRepo.contracts id ≠ newRepo.contracts id)

def directReverseDeps (oldRepo newRepo : Repo) (edited : List SymId) : Std.TreeSet SymId :=
  Std.TreeSet.ofList ((changedContracts oldRepo newRepo edited).flatMap newRepo.callers)

def impacted (oldRepo newRepo : Repo) (edited : List SymId) : Std.TreeSet SymId :=
  Std.TreeSet.ofList edited ∪ directReverseDeps oldRepo newRepo edited

/-- The planner checks and emits exactly the affected live entries, and removes deleted entries. -/
def workSet (oldRepo newRepo : Repo) (edited : List SymId) : Std.TreeSet SymId :=
  impacted oldRepo newRepo edited

theorem mem_workSet {oldRepo newRepo : Repo} {edited : List SymId} {id : SymId}
    (index : newRepo.IndexExact) :
    id ∈ workSet oldRepo newRepo edited ↔ id ∈ edited ∨
      ∃ target, target ∈ edited ∧ oldRepo.contracts target ≠ newRepo.contracts target ∧
        ∃ sym, newRepo.lookup id = some sym ∧ target ∈ sym.refs := by
  have edges := index id
  simp [workSet, impacted, directReverseDeps, changedContracts, Std.TreeSet.mem_union_iff, edges, and_assoc]

theorem workSet_size_le (oldRepo newRepo : Repo) (edited : List SymId) :
    (workSet oldRepo newRepo edited).size ≤ (Std.TreeSet.ofList edited).size +
      (directReverseDeps oldRepo newRepo edited).size :=
  Std.TreeSet.size_union_le_size_add_size

/-- One reverse-index probe per changed entry, with at most one candidate per returned edge. -/
theorem impact_planning_bound (oldRepo newRepo : Repo) (edited : List SymId) :
    (changedContracts oldRepo newRepo edited).length ≤ edited.length ∧
    (directReverseDeps oldRepo newRepo edited).size ≤
      ((changedContracts oldRepo newRepo edited).map (fun target => (newRepo.callers target).length)).sum := by
  constructor
  · exact List.length_filter_le ..
  · rw [← List.length_flatMap]
    exact Std.TreeSet.size_ofList_le

theorem inputs_outside {oldRepo newRepo : Repo} {edited : List SymId} {id : SymId}
    (covered : EditCovered oldRepo newRepo edited) (index : newRepo.IndexExact)
    (outside : id ∉ workSet oldRepo newRepo edited) :
    newRepo.lookup id = oldRepo.lookup id ∧
      ∀ sym, newRepo.lookup id = some sym →
        contentKey newRepo.contracts sym = contentKey oldRepo.contracts sym := by
  have notEdited : id ∉ edited := fun h => outside ((mem_workSet index).2 (Or.inl h))
  refine ⟨covered id notEdited, ?_⟩
  intro sym found
  have same : ∀ target ∈ sym.refs, newRepo.contracts target = oldRepo.contracts target := by
    intro target isRef
    by_cases he : target ∈ edited
    · by_cases same : oldRepo.contracts target = newRepo.contracts target
      · exact same.symm
      · exact False.elim (outside ((mem_workSet index).2
          (Or.inr ⟨target, he, same, sym, found, isRef⟩)))
    · simp [Repo.contracts, covered target he]
  simp only [contentKey, List.map_congr_left same]

theorem checkAt_outside {oldRepo newRepo : Repo} {edited : List SymId} {id : SymId}
    (covered : EditCovered oldRepo newRepo edited) (index : newRepo.IndexExact)
    (outside : id ∉ workSet oldRepo newRepo edited) :
    newRepo.checkAt id = oldRepo.checkAt id ∧
      ∀ sym, newRepo.lookup id = some sym →
        checkSymbol newRepo.contracts sym = checkSymbol oldRepo.contracts sym := by
  obtain ⟨sameLookup, sameKey⟩ := inputs_outside covered index outside
  have sameCheck : ∀ sym, newRepo.lookup id = some sym →
      checkSymbol newRepo.contracts sym = checkSymbol oldRepo.contracts sym := by
    intro sym found
    simp only [checkSymbol, sameKey sym found]
  refine ⟨?_, sameCheck⟩
  cases found : newRepo.lookup id with
  | none => simp [Repo.checkAt, found, ← sameLookup]
  | some sym => simp [Repo.checkAt, found, ← sameLookup, sameCheck sym found]

/-- An executable, deduplicated check of the plan. Deleted entries require no check. -/
def checkWorkSet (oldRepo newRepo : Repo) (edited : List SymId) : Bool :=
  (workSet oldRepo newRepo edited).toList.all newRepo.checkAt

theorem checkWorkSet_eq_true {oldRepo newRepo : Repo} {edited : List SymId} :
    checkWorkSet oldRepo newRepo edited = true ↔
      ∀ id ∈ workSet oldRepo newRepo edited, newRepo.checkAt id = true := by
  simp [checkWorkSet, List.all_eq_true, Std.TreeSet.mem_toList]

end SAL.Sace
