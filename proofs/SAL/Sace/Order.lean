import SAL.Sace.Canonical

namespace SAL.Sace

private def symbolEntries (symbols : List Symbol) : List (SymId × Symbol) :=
  symbols.map fun sym => (sym.id, sym)

/-- Import assigns each distinct ID its symbol and derives `reverseIndex` deterministically. -/
def Repo.fromSymbols (symbols : List Symbol) : Repo :=
  ⟨Std.TreeMap.ofList (symbolEntries symbols),
   symbols.foldl (fun idx sym => addCallerTo idx sym.id sym.refs) ∅⟩

private theorem lookup_fromSymbols_iff {symbols : List Symbol}
    (distinct : (symbols.map Symbol.id).Nodup) (id : SymId) (sym : Symbol) :
    (Repo.fromSymbols symbols).lookup id = some sym ↔ sym ∈ symbols ∧ sym.id = id := by
  have unique : (symbolEntries symbols).Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
    simpa [symbolEntries, List.pairwise_map, List.Nodup] using distinct
  constructor
  · intro found
    by_cases hMem : ∃ s ∈ symbols, s.id = id
    · obtain ⟨s, hs, hid⟩ := hMem
      have entry : (id, s) ∈ symbolEntries symbols := List.mem_map.mpr ⟨s, hs, by simp [hid]⟩
      have hEq := Std.TreeMap.getElem?_ofList_of_mem (Std.ReflCmp.compare_self) unique entry
      rw [Repo.fromSymbols, Repo.lookup] at found
      rw [hEq] at found; cases found; exact ⟨hs, hid⟩
    · have missing : ((symbolEntries symbols).map Prod.fst).contains id = false := by
        simpa [symbolEntries] using hMem
      have hNone := Std.TreeMap.getElem?_ofList_of_contains_eq_false (cmp := compare) missing
      rw [Repo.fromSymbols, Repo.lookup] at found
      rw [hNone] at found; cases found
  · rintro ⟨hs, rfl⟩
    have entry : (sym.id, sym) ∈ symbolEntries symbols := List.mem_map.mpr ⟨sym, hs, rfl⟩
    exact Std.TreeMap.getElem?_ofList_of_mem (Std.ReflCmp.compare_self) unique entry

private theorem mem_buildReverseIndex (idx : ReverseIndex) (symbols : List Symbol)
    (caller target : SymId) :
    caller ∈ callersSet (symbols.foldl (fun acc sym => addCallerTo acc sym.id sym.refs) idx) target ↔
      caller ∈ callersSet idx target ∨ ∃ sym ∈ symbols, sym.id = caller ∧ target ∈ sym.refs := by
  induction symbols generalizing idx with
  | nil => simp
  | cons sym rest ih =>
    rw [List.foldl_cons, ih, mem_addCallerTo]
    constructor
    · rintro ((h | ⟨rfl, hRef⟩) | ⟨s, hs, hid, hRef⟩)
      · exact Or.inl h
      · exact Or.inr ⟨sym, List.mem_cons_self, rfl, hRef⟩
      · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hid, hRef⟩
    · rintro (h | ⟨s, hs, hid, hRef⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hs with rfl | hrest
        · exact Or.inl (Or.inr ⟨hid.symm, hRef⟩)
        · exact Or.inr ⟨s, hrest, hid, hRef⟩

theorem fromSymbols_indexExact {symbols : List Symbol}
    (distinct : (symbols.map Symbol.id).Nodup) :
    (Repo.fromSymbols symbols).IndexExact := by
  intro caller target
  simp only [Repo.callers, Repo.fromSymbols, Std.TreeSet.mem_toList]
  change caller ∈ callersSet _ target ↔ _
  rw [mem_buildReverseIndex]
  simp only [callersSet, Std.TreeMap.getElem?_emptyc, Option.getD_none,
    Std.TreeSet.not_mem_emptyc, false_or]
  constructor
  · rintro ⟨sym, hs, hid, hRef⟩
    exact ⟨sym, (lookup_fromSymbols_iff distinct caller sym).mpr ⟨hs, hid⟩, hRef⟩
  · rintro ⟨sym, found, hRef⟩
    obtain ⟨hs, hid⟩ := (lookup_fromSymbols_iff distinct caller sym).mp found
    exact ⟨sym, hs, hid, hRef⟩

theorem order_independence {left right : List Symbol}
    (permutation : left.Perm right) (distinct : (left.map Symbol.id).Nodup) :
    let leftRepo := Repo.fromSymbols left
    let rightRepo := Repo.fromSymbols right
    leftRepo.checkAt = rightRepo.checkAt ∧
      (RepoSound leftRepo ↔ RepoSound rightRepo) ∧
      leftRepo.IndexExact ∧ rightRepo.IndexExact ∧
      (∀ id, leftRepo.callers id = rightRepo.callers id) ∧
      (∀ id next edited,
        workSet leftRepo (leftRepo.applyEdit id next) edited =
          workSet rightRepo (rightRepo.applyEdit id next) edited) := by
  have distinctRight : (right.map Symbol.id).Nodup := (permutation.map _).nodup_iff.mp distinct
  have hLookup : (Repo.fromSymbols left).lookup = (Repo.fromSymbols right).lookup := by
    funext id
    cases hL : (Repo.fromSymbols left).lookup id with
    | some sym =>
      obtain ⟨hs, hid⟩ := (lookup_fromSymbols_iff distinct id sym).mp hL
      exact ((lookup_fromSymbols_iff distinctRight id sym).mpr ⟨permutation.mem_iff.mp hs, hid⟩).symm
    | none =>
      cases hR : (Repo.fromSymbols right).lookup id with
      | none => rfl
      | some sym =>
        obtain ⟨hs, hid⟩ := (lookup_fromSymbols_iff distinctRight id sym).mp hR
        have := (lookup_fromSymbols_iff distinct id sym).mpr ⟨permutation.mem_iff.mpr hs, hid⟩
        rw [hL] at this; cases this
  have hContracts : (Repo.fromSymbols left).contracts = (Repo.fromSymbols right).contracts := by
    funext id; simp only [Repo.contracts, hLookup]
  have hCheckAt : (Repo.fromSymbols left).checkAt = (Repo.fromSymbols right).checkAt := by
    funext id; simp only [Repo.checkAt, hLookup, hContracts]
  have hExactL := fromSymbols_indexExact distinct
  have hExactR := fromSymbols_indexExact distinctRight
  refine ⟨hCheckAt, by simp only [RepoSound, hCheckAt], hExactL, hExactR,
    callers_eq_of_indexExact hLookup hExactL hExactR, ?_⟩
  intro id next edited
  exact workSet_eq_of_indexExact edited hLookup (applyEdit_lookup_congr hLookup id next)
    (applyEdit_preserves_indexExact hExactL id next)
    (applyEdit_preserves_indexExact hExactR id next)

end SAL.Sace
