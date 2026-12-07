import SAL.Calls.MustStep

namespace SAL.Calls

theorem activeOwnedMust_empty_of_synced {rt : HotSwap.RuntimeState} {ledger : Ledger}
    {argVal : Option Value} (hBal : ledger.Balanced [argVal] (fun _ => 0))
    (hSync : LedgerSynced rt ledger)
    (hStored : ∀ v, argVal = some v → ∀ id ∈ v.mustIds, id ∈ rt.mustStore) :
    ∀ id, id ∉ activeOwnedMust rt := by
  intro id hAct
  have hActPos := List.count_pos_iff.mpr hAct; unfold activeOwnedMust at hActPos
  have hc := hSync.ledgerCount id; simp only [HotSwap.mustLedger, List.count_append] at hc
  have hLt : id < ledger.next := by
    by_cases hL : id < ledger.next
    · exact hL
    · simp [hL] at hc; omega
  have hb := hBal id; simp only [hLt, ↓reduceIte, Nat.add_zero] at hb
  by_cases hSp : id ∈ ledger.spent
  · have hConPos := List.count_pos_iff.mpr ((hSync.consumedEq id).mpr hSp)
    simp only [hLt, ↓reduceIte] at hc; omega
  · have hSpZero : ledger.spent.count id = 0 := List.count_eq_zero.mpr hSp
    cases argVal with
    | none => simp [Store.owns, hSpZero] at hb
    | some v =>
      simp only [Store.owns, Option.map_some, Option.getD_some, Nat.add_zero, hSpZero] at hb
      have hStorePos := List.count_pos_iff.mpr (hStored v rfl id ((Value.mem_mustIds_iff v id).mpr hb))
      simp only [hLt, ↓reduceIte] at hc; omega

theorem perm_append_filter_not_contains {xs ts : List Nat}
    (hXs : xs.Nodup) (hTs : ts.Nodup) (hSub : ∀ x ∈ ts, x ∈ xs) :
    (ts ++ xs.filter (fun id => !ts.contains id)).Perm xs := by
  apply List.perm_iff_count.mpr; intro a
  rw [List.count_append, count_filter_eq]
  by_cases hIn : a ∈ ts
  · have h1 : ts.count a = 1 := by simpa [hIn] using hTs.count (a := a)
    have h2 : xs.count a = 1 := by simpa [hSub a hIn] using hXs.count (a := a)
    simp [h1, h2, hIn]
  · have h1 : ts.count a = 0 := List.count_eq_zero.mpr hIn
    simp [h1, hIn]

theorem perm_filter_partition (ts : List Nat) (p : Nat → Bool) :
    (ts.filter p ++ ts.filter (fun id => !p id)).Perm ts := by
  apply List.perm_iff_count.mpr; intro a
  rw [List.count_append, count_filter_eq, count_filter_eq]
  cases p a with
  | false => simp
  | true => simp

theorem callTransferMust_nodup (rt : HotSwap.RuntimeState) (ledger : Ledger) (val : Value) :
    (callTransferMust rt ledger val).Nodup :=
  val.mustIds_nodup.filter _

theorem callTransferMust_subset_mustStore {rt : HotSwap.RuntimeState} {ledger : Ledger}
    {store : Store} {frame : Nat → Nat} {val : Value}
    (hBal : ledger.Balanced store (hold frame val)) (hSync : CallLedgerSync rt ledger) :
    ∀ id ∈ callTransferMust rt ledger val, id ∈ rt.mustStore := by
  intro id hMem
  have ⟨hInVal, hPred⟩ := List.mem_filter.mp hMem
  have hOwns : val.owns id = 1 := (Value.mem_mustIds_iff val id).mp hInVal
  have hb := hBal id; simp only [hold, hOwns] at hb
  have hLt : id < ledger.next := by
    by_cases hL : id < ledger.next
    · exact hL
    · simp [hL] at hb
  have hNotSp : id ∉ ledger.spent := by
    intro hSp; have hPos := List.count_pos_iff.mpr hSp; simp [hLt] at hb; omega
  have hSpF : ledger.spent.contains id = false := by
    cases hC : ledger.spent.contains id with
    | false => rfl
    | true => exact False.elim (hNotSp (List.contains_iff_mem.mp hC))
  simp only [hSpF, Bool.or_false, Bool.not_eq_true'] at hPred
  have hNotAct : id ∉ activeOwnedMust rt := fun hA => by
    have := List.contains_iff_mem.mpr hA; rw [hPred] at this; cases this
  have hNotCon : id ∉ rt.consumedMust := fun hC => hNotSp (hSync.consumedSub id hC)
  have hc := hSync.ledgerCount id; simp [hLt] at hc
  have hInLed : id ∈ HotSwap.mustLedger rt := List.count_pos_iff.mp (by omega)
  simp only [HotSwap.mustLedger, List.mem_append] at hInLed
  rcases hInLed with (hStore | hAct) | hCon
  · exact hStore
  · exact False.elim (hNotAct hAct)
  · exact False.elim (hNotCon hCon)

end SAL.Calls
