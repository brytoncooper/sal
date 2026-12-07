import SAL.Calls.MustSync

namespace SAL.Calls

theorem count_filter_eq (xs : List Nat) (p : Nat → Bool) (a : Nat) :
    (xs.filter p).count a = if p a then xs.count a else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.count_cons, beq_iff_eq]
    by_cases hp : p x = true
    · simp only [hp, ↓reduceIte, List.count_cons, beq_iff_eq, ih]
      by_cases hEq : x = a
      · subst hEq; simp [hp]
      · simp [hEq]
    · have hpf : p x = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hEq : x = a
      · subst hEq; simp [hpf]
      · simp [hEq]

theorem allocMustInRuntime_preserves {rt : HotSwap.RuntimeState} {ledger : Ledger}
    {store : Store} {frame : Nat → Nat}
    (hWF : HotSwap.WellFormed rt) (hBal : ledger.Balanced store frame)
    (hSync : CallLedgerSync rt ledger) :
    HotSwap.WellFormed (allocMustInRuntime rt ledger.next) ∧
    RuntimeFrameEq rt (allocMustInRuntime rt ledger.next) ∧
    CallLedgerSync (allocMustInRuntime rt ledger.next) { ledger with next := ledger.next + 1 } := by
  have hFreshLed : ledger.next ∉ HotSwap.mustLedger rt := by
    have hc := hSync.ledgerCount ledger.next
    simp only [Nat.lt_irrefl, ↓reduceIte] at hc
    exact List.count_eq_zero.mp hc
  have hLedEq : HotSwap.mustLedger (allocMustInRuntime rt ledger.next) =
      ledger.next :: HotSwap.mustLedger rt := by
    simp [HotSwap.mustLedger, allocMustInRuntime]
  have hNodup : (HotSwap.mustLedger (allocMustInRuntime rt ledger.next)).Nodup := by
    rw [hLedEq]; exact List.nodup_cons.mpr ⟨hFreshLed, hWF.mustUnique⟩
  refine ⟨⟨⟨hWF.codeSafe.dispatchLive, hWF.codeSafe.callsLive, hWF.codeSafe.liveDisjointFreed⟩,
      hWF.pinsExact, hWF.freshEpoch, hNodup, hWF.callIdsUnique⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, hSync.consumedSub, ?_⟩⟩
  · intro id
    rw [hLedEq, List.count_cons, hSync.ledgerCount id]
    by_cases hEq : ledger.next = id
    · subst hEq; simp
    · have hLt : (id < ledger.next + 1) ↔ (id < ledger.next) := by omega
      simp [beq_false_of_ne hEq, hLt]
  · intro id hSp hIn
    simp only [allocMustInRuntime, List.mem_cons] at hIn
    rcases hIn with rfl | hOld
    · exact Nat.lt_irrefl _ (Ledger.spent_lt_of_balanced hBal hSp)
    · exact hSync.spentNotStored id hSp hOld

theorem consumeMustInRuntime_preserves {rt : HotSwap.RuntimeState} {ledger : Ledger} {tid : Nat}
    (hWF : HotSwap.WellFormed rt) (hSync : CallLedgerSync rt ledger) :
    HotSwap.WellFormed (consumeMustInRuntime rt tid) ∧
    RuntimeFrameEq rt (consumeMustInRuntime rt tid) ∧
    CallLedgerSync (consumeMustInRuntime rt tid) { ledger with spent := tid :: ledger.spent } := by
  unfold consumeMustInRuntime
  cases hCont : rt.mustStore.contains tid with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hNotIn : tid ∉ rt.mustStore := fun hMem => by
      have := List.contains_iff_mem.mpr hMem; rw [hCont] at this; cases this
    refine ⟨hWF, RuntimeFrameEq.refl rt, ⟨hSync.ledgerCount, ?_, ?_⟩⟩
    · intro id hCon; exact List.mem_cons_of_mem _ (hSync.consumedSub id hCon)
    · intro id hSp; simp only [List.mem_cons] at hSp
      exact hSp.elim (fun hEq => hEq ▸ hNotIn) (hSync.spentNotStored id)
  | true =>
    simp only [↓reduceIte]
    have hIn : tid ∈ rt.mustStore := List.contains_iff_mem.mp hCont
    have hStoreNodup : rt.mustStore.Nodup :=
      (List.nodup_append.mp (List.nodup_append.mp hWF.mustUnique).1).1
    have hPerm : (HotSwap.mustLedger rt).Perm (HotSwap.mustLedger
        { rt with mustStore := rt.mustStore.filter (fun id => id != tid)
                  consumedMust := tid :: rt.consumedMust }) := by
      apply List.perm_iff_count.mpr; intro a
      simp only [HotSwap.mustLedger, List.count_append, List.count_cons, beq_iff_eq]
      rw [count_filter_eq]
      by_cases hEq : a = tid
      · subst hEq
        have hOne : rt.mustStore.count a = 1 := by simpa [hIn] using hStoreNodup.count (a := a)
        simp [hOne]; omega
      · have hBne : (a != tid) = true := bne_iff_ne.mpr hEq
        simp [hBne, Ne.symm hEq]
    refine ⟨⟨⟨hWF.codeSafe.dispatchLive, hWF.codeSafe.callsLive, hWF.codeSafe.liveDisjointFreed⟩,
        hWF.pinsExact, hWF.freshEpoch, hPerm.nodup hWF.mustUnique, hWF.callIdsUnique⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_⟩⟩
    · intro id; rw [← hPerm.count_eq id]; exact hSync.ledgerCount id
    · intro id hCon; simp only [List.mem_cons] at hCon ⊢
      exact hCon.elim .inl (fun hOld => .inr (hSync.consumedSub id hOld))
    · intro id hSp hInF
      have ⟨hInS, hNe⟩ := List.mem_filter.mp hInF
      simp only [List.mem_cons] at hSp
      rcases hSp with rfl | hOld
      · simp at hNe
      · exact hSync.spentNotStored id hOld hInS

end SAL.Calls
