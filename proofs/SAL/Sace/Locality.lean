import SAL.Sace.IndexMaint

namespace SAL.Sace

theorem contract_edit_exact_impact {oldRepo newRepo : Repo} {edited : List SymId}
    (oldSound : RepoSound oldRepo) (covered : EditCovered oldRepo newRepo edited)
    (index : newRepo.IndexExact) :
    (workSet oldRepo newRepo edited).size ≤ (Std.TreeSet.ofList edited).size +
      (directReverseDeps oldRepo newRepo edited).size ∧
    ∀ id, id ∉ workSet oldRepo newRepo edited →
      newRepo.checkAt id = true ∧
        ∀ sym, newRepo.lookup id = some sym →
          checkSymbol newRepo.contracts sym = checkSymbol oldRepo.contracts sym := by
  refine ⟨workSet_size_le oldRepo newRepo edited, ?_⟩
  intro id outside
  have unchanged := checkAt_outside covered index outside
  exact ⟨unchanged.1.trans (oldSound id), unchanged.2⟩

theorem incremental_implies_global_soundness {oldRepo newRepo : Repo} {edited : List SymId}
    (oldSound : RepoSound oldRepo) (covered : EditCovered oldRepo newRepo edited)
    (index : newRepo.IndexExact) :
    checkWorkSet oldRepo newRepo edited = true ↔ RepoSound newRepo := by
  rw [checkWorkSet_eq_true]
  constructor
  · intro checked id
    by_cases inPlan : id ∈ workSet oldRepo newRepo edited
    · exact checked id inPlan
    · exact ((checkAt_outside covered index inPlan).1).trans (oldSound id)
  · exact fun sound id _ => sound id

theorem body_edit_locality_o1 {oldRepo newRepo : Repo} {id : SymId}
    {before : Symbol} {body : Body}
    (oldSound : RepoSound oldRepo) (covered : EditCovered oldRepo newRepo [id])
    (oldEntry : oldRepo.lookup id = some before)
    (newEntry : newRepo.lookup id = some { before with body, refs := body.refs })
    (checks : checkSymbol newRepo.contracts { before with body, refs := body.refs } = true) :
    (workSet oldRepo newRepo [id]).toList = [id] ∧ RepoSound newRepo := by
  have sameContract : oldRepo.contracts id = newRepo.contracts id := by
    simp [Repo.contracts, oldEntry, newEntry]
  have noChanged : changedContracts oldRepo newRepo [id] = [] := by
    simp [changedContracts, sameContract]
  have singleton : (workSet oldRepo newRepo [id]).toList = [id] := by
    simp only [workSet, impacted, directReverseDeps, noChanged, List.flatMap_nil, Std.TreeSet.ofList_nil]
    rw [Std.TreeSet.ofList_singleton]
    rfl
  refine ⟨singleton, ?_⟩
  have sameContracts : newRepo.contracts = oldRepo.contracts := by
    funext target
    by_cases edit : target = id
    · subst target
      exact sameContract.symm
    · simp [Repo.contracts, covered target (by simpa using edit)]
  intro target
  by_cases edit : target = id
  · subst target
    have oldChecked := oldSound id
    simp [Repo.checkAt, oldEntry] at oldChecked
    rw [Repo.checkAt, newEntry]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true oldChecked.1, checks⟩
  · change newRepo.checkAt target = true
    simpa only [Repo.checkAt, covered target (by simpa using edit), sameContracts] using
      (show oldRepo.checkAt target = true from oldSound target)

/-- Composed O(1) body-edit locality with maintained reverse index:
    applying a body-only edit via `Repo.applyEdit` re-checks only `[id]`,
    preserves global `RepoSound`, and maintains `IndexExact` for subsequent edits. -/
theorem applyEdit_body_locality_o1 {oldRepo : Repo} {id : SymId}
    {before : Symbol} {body : Body}
    (oldSound : RepoSound oldRepo) (oldExact : oldRepo.IndexExact)
    (oldEntry : oldRepo.lookup id = some before)
    (checks : checkSymbol oldRepo.contracts { before with body, refs := body.refs } = true) :
    let newRepo := oldRepo.applyEdit id (some { before with body, refs := body.refs })
    (workSet oldRepo newRepo [id]).toList = [id] ∧
      RepoSound newRepo ∧ newRepo.IndexExact := by
  let updated : Symbol := { before with body, refs := body.refs }
  let newRepo : Repo := oldRepo.applyEdit id (some updated)
  have covered : EditCovered oldRepo newRepo [id] :=
    applyEdit_covered oldRepo id (some updated)
  have newEntry : newRepo.lookup id = some updated :=
    applyEdit_lookup_self oldRepo id (some updated)
  have sameContracts : newRepo.contracts = oldRepo.contracts := by
    funext target
    by_cases edit : target = id
    · subst target
      simp [Repo.contracts, oldEntry, newEntry, updated]
    · simp [Repo.contracts, covered target (by simpa using edit)]
  have newChecks : checkSymbol newRepo.contracts updated = true := by
    simpa [sameContracts] using checks
  obtain ⟨hWork, hSound⟩ := body_edit_locality_o1 oldSound covered oldEntry newEntry newChecks
  exact ⟨hWork, hSound, applyEdit_preserves_indexExact oldExact id (some updated)⟩

end SAL.Sace
