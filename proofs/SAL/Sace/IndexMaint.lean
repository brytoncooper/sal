import SAL.Sace.Impact

namespace SAL.Sace

def callersSet (idx : ReverseIndex) (target : SymId) : Std.TreeSet SymId :=
  idx[target]?.getD ∅

def removeCallerFrom (idx : ReverseIndex) (caller : SymId) : List SymId → ReverseIndex
  | [] => idx
  | target :: rest =>
      let updated := (callersSet idx target).erase caller
      removeCallerFrom (idx.insert target updated) caller rest

def addCallerTo (idx : ReverseIndex) (caller : SymId) : List SymId → ReverseIndex
  | [] => idx
  | target :: rest =>
      let updated := (callersSet idx target).insert caller
      addCallerTo (idx.insert target updated) caller rest

/-- Incremental SalStore v1 write operation: updates one symbol slot and maintains
    `reverseIndex` in O(|oldRefs| + |newRefs|) bucket updates without scanning the repo. -/
def Repo.applyEdit (repo : Repo) (id : SymId) (next : Option Symbol) : Repo :=
  let oldRefs := ((repo.lookup id).map Symbol.refs).getD []
  let cleaned := removeCallerFrom repo.reverseIndex id oldRefs
  match next with
  | none => ⟨repo.symbols.erase id, cleaned⟩
  | some sym => ⟨repo.symbols.insert id sym, addCallerTo cleaned id sym.refs⟩

private theorem callersSet_insert (idx : ReverseIndex) (k target : SymId) (s : Std.TreeSet SymId) :
    callersSet (idx.insert k s) target = if k = target then s else callersSet idx target := by
  by_cases h : k = target
  · subst h; simp [callersSet]
  · simp [callersSet, h, Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]

private theorem mem_removeCallerFrom (idx : ReverseIndex) (caller : SymId) (targets : List SymId)
    (c target : SymId) :
    c ∈ callersSet (removeCallerFrom idx caller targets) target ↔
      c ∈ callersSet idx target ∧ ¬(c = caller ∧ target ∈ targets) := by
  induction targets generalizing idx with
  | nil => simp [removeCallerFrom]
  | cons t rest ih =>
    rw [removeCallerFrom, ih, callersSet_insert]
    by_cases ht : t = target
    · subst ht
      simp only [ite_true, Std.TreeSet.mem_erase, List.mem_cons, true_or, and_true]
      by_cases hc : c = caller
      · subst hc; simp [Std.ReflCmp.compare_self]
      · have hne : caller ≠ c := Ne.symm hc
        simp [hc, hne, Std.LawfulEqCmp.compare_eq_iff_eq]
    · have hne : target ≠ t := Ne.symm ht
      simp [ht, hne]

theorem mem_addCallerTo (idx : ReverseIndex) (caller : SymId) (targets : List SymId)
    (c target : SymId) :
    c ∈ callersSet (addCallerTo idx caller targets) target ↔
      c ∈ callersSet idx target ∨ (c = caller ∧ target ∈ targets) := by
  induction targets generalizing idx with
  | nil => simp [addCallerTo]
  | cons t rest ih =>
    rw [addCallerTo, ih, callersSet_insert]
    by_cases ht : t = target
    · subst ht
      simp only [ite_true, Std.TreeSet.mem_insert, List.mem_cons, true_or, and_true]
      by_cases hc : c = caller
      · subst hc; simp [Std.ReflCmp.compare_self]
      · have hne : caller ≠ c := Ne.symm hc
        simp [hc, hne, Std.LawfulEqCmp.compare_eq_iff_eq]
    · have hne : target ≠ t := Ne.symm ht
      simp [ht, hne]

theorem applyEdit_lookup_self (repo : Repo) (id : SymId) (next : Option Symbol) :
    (repo.applyEdit id next).lookup id = next := by
  cases next with
  | none => simp [Repo.applyEdit, Repo.lookup]
  | some _ => simp [Repo.applyEdit, Repo.lookup]

theorem applyEdit_covered (repo : Repo) (id : SymId) (next : Option Symbol) :
    EditCovered repo (repo.applyEdit id next) [id] := by
  intro other notEdited
  have hne : id ≠ other := fun h => notEdited (by simp [h])
  cases next with
  | none => simp [Repo.applyEdit, Repo.lookup, Std.TreeMap.getElem?_erase, Std.LawfulEqCmp.compare_eq_iff_eq, hne]
  | some _ => simp [Repo.applyEdit, Repo.lookup, Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, hne]

theorem applyEdit_preserves_indexExact {repo : Repo} (exact : repo.IndexExact)
    (id : SymId) (next : Option Symbol) :
    (repo.applyEdit id next).IndexExact := by
  intro caller target
  have hOld : caller ∈ callersSet repo.reverseIndex target ↔
      ∃ sym, repo.lookup caller = some sym ∧ target ∈ sym.refs := by
    simpa [Repo.callers, callersSet, Std.TreeSet.mem_toList] using exact caller target
  cases next with
  | none =>
    simp only [Repo.applyEdit, Repo.callers, Std.TreeSet.mem_toList]
    change caller ∈ callersSet (removeCallerFrom repo.reverseIndex id _) target ↔ _
    rw [mem_removeCallerFrom, hOld]
    by_cases hEq : caller = id
    · subst hEq; cases repo.lookup caller with | none => simp [Repo.lookup] | some _ => simp [Repo.lookup]
    · have hne : id ≠ caller := Ne.symm hEq
      simp [Repo.lookup, hEq, hne, Std.TreeMap.getElem?_erase, Std.LawfulEqCmp.compare_eq_iff_eq]
  | some sym =>
    simp only [Repo.applyEdit, Repo.callers, Std.TreeSet.mem_toList]
    change caller ∈ callersSet (addCallerTo (removeCallerFrom repo.reverseIndex id _) id sym.refs) target ↔ _
    rw [mem_addCallerTo, mem_removeCallerFrom, hOld]
    by_cases hEq : caller = id
    · subst hEq; cases repo.lookup caller with | none => simp [Repo.lookup] | some _ => simp [Repo.lookup]
    · have hne : id ≠ caller := Ne.symm hEq
      simp [Repo.lookup, hEq, hne, Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]

end SAL.Sace
