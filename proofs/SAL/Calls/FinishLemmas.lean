import SAL.Calls.PinLemmas

namespace SAL.Calls

/-- Finishing the pinned call settles owned `mustIds` into `consumedMust` / `mustStore`,
    releases the epoch pin, and preserves `HotSwap.WellFormed`, `RuntimeFrameEq`, and `CallLedgerSync`. -/
theorem finishCall_entered_ok {baseRt bodyRt : HotSwap.RuntimeState}
    {symId : Sace.SymId} {entry : HotSwap.Entry} {mustIds : List Nat} {bodyLedger : Ledger}
    (hNodup : mustIds.Nodup) (hBodyWF : HotSwap.WellFormed bodyRt)
    (hBodySync : CallLedgerSync bodyRt bodyLedger)
    (hFrame : RuntimeFrameEq
      { baseRt with
        activeCalls := ⟨freshCallId baseRt.activeCalls, symId, entry.codeId, entry.epoch,
          entry.contract, mustIds⟩ :: baseRt.activeCalls
        epochPinCount := fun e => baseRt.epochPinCount e + if entry.epoch = e then 1 else 0
        mustStore := baseRt.mustStore.filter (fun id => !mustIds.contains id) }
      bodyRt) :
    let callId := freshCallId baseRt.activeCalls
    let consumed := mustIds.filter (fun id => bodyLedger.spent.contains id)
    let returned := mustIds.filter (fun id => !bodyLedger.spent.contains id)
    let rtDone : HotSwap.RuntimeState := { bodyRt with
      activeCalls := baseRt.activeCalls
      epochPinCount := baseRt.epochPinCount
      mustStore := returned ++ bodyRt.mustStore
      consumedMust := consumed ++ bodyRt.consumedMust }
    HotSwap.finishCallReturning bodyRt callId consumed returned = .ok rtDone ∧
    HotSwap.WellFormed rtDone ∧ RuntimeFrameEq baseRt rtDone ∧ CallLedgerSync rtDone bodyLedger := by
  have hPart := perm_filter_partition mustIds (fun id => bodyLedger.spent.contains id)
  have hAccNodup : (mustIds.filter (fun id => bodyLedger.spent.contains id) ++
      mustIds.filter (fun id => !bodyLedger.spent.contains id)).Nodup := hPart.symm.nodup hNodup
  have hAccPerm := List.isPerm_iff.mpr hPart
  have hPins : (fun e => bodyRt.epochPinCount e - if entry.epoch = e then 1 else 0) =
      baseRt.epochPinCount := by
    funext e; rw [hFrame.epochPinCount]; exact Nat.add_sub_cancel _ _
  have hFin : HotSwap.finishCallReturning bodyRt (freshCallId baseRt.activeCalls)
      (mustIds.filter (fun id => bodyLedger.spent.contains id))
      (mustIds.filter (fun id => !bodyLedger.spent.contains id)) =
      .ok { bodyRt with
        activeCalls := baseRt.activeCalls
        epochPinCount := baseRt.epochPinCount
        mustStore := mustIds.filter (fun id => !bodyLedger.spent.contains id) ++ bodyRt.mustStore
        consumedMust := mustIds.filter (fun id => bodyLedger.spent.contains id) ++ bodyRt.consumedMust } := by
    unfold HotSwap.finishCallReturning
    simp only [hFrame.activeCalls, List.find?, beq_self_eq_true, hAccNodup, not_true_eq_false,
      ↓reduceIte, hAccPerm, List.erase_cons_head, hPins]
  obtain ⟨hDoneWF, hLedPerm, _⟩ := HotSwap.finishCall_preserves hBodyWF hFin
  refine ⟨hFin, hDoneWF, ⟨hFrame.dispatch, hFrame.codePages, rfl, rfl, hFrame.freedCodes,
    hFrame.nextEpoch, hFrame.swapWork⟩, ⟨?_, ?_, ?_⟩⟩
  · intro id; rw [← hLedPerm.count_eq id]; exact hBodySync.ledgerCount id
  · intro id hCon; simp only [List.mem_append] at hCon
    rcases hCon with hF | hOld
    · exact List.contains_iff_mem.mp (List.mem_filter.mp hF).2
    · exact hBodySync.consumedSub id hOld
  · intro id hSp hStore; simp only [List.mem_append] at hStore
    rcases hStore with hR | hOld
    · exact (by simpa using (List.mem_filter.mp hR).2 : id ∉ bodyLedger.spent) hSp
    · exact hBodySync.spentNotStored id hSp hOld

theorem enterCall_nil_ok {codec : Unified.ContractCodec} {sys : CallSystem}
    (wf : CallSystemWellFormed codec sys) {symId : Sace.SymId} {entry : HotSwap.Entry}
    (hDisp : sys.runtime.dispatch[symId]? = some entry) :
    let callId := freshCallId sys.runtime.activeCalls
    let call : HotSwap.ActiveCall := ⟨callId, symId, entry.codeId, entry.epoch, entry.contract, []⟩
    let rtEntered : HotSwap.RuntimeState := { sys.runtime with
      activeCalls := call :: sys.runtime.activeCalls
      epochPinCount := fun e => sys.runtime.epochPinCount e + if entry.epoch = e then 1 else 0 }
    HotSwap.enterCall sys.runtime symId callId [] = .ok rtEntered ∧
    CallSystemWellFormed codec { sys with runtime := rtEntered } := by
  have hExec := wf.dispatch_executeCode hDisp
  have hUnused := freshCallId_unused sys.runtime.activeCalls
  have hFilt : sys.runtime.mustStore.filter (fun (_ : Nat) => true) = sys.runtime.mustStore := by
    induction sys.runtime.mustStore with
    | nil => rfl
    | cons _ _ ih => exact congrArg (List.cons _) ih
  have hPerm : sys.runtime.mustStore.isPerm sys.runtime.mustStore = true :=
    List.isPerm_iff.mpr (List.Perm.refl _)
  have hEnter : HotSwap.enterCall sys.runtime symId (freshCallId sys.runtime.activeCalls) [] =
      .ok { sys.runtime with
        activeCalls := ⟨freshCallId sys.runtime.activeCalls, symId, entry.codeId, entry.epoch,
          entry.contract, []⟩ :: sys.runtime.activeCalls
        epochPinCount := fun e => sys.runtime.epochPinCount e + if entry.epoch = e then 1 else 0 } := by
    unfold HotSwap.enterCall
    simp only [hDisp, hExec, hUnused, Bool.false_eq_true, ↓reduceIte, List.nodup_nil,
      not_true_eq_false, List.contains_nil, Bool.not_false, List.nil_append, hFilt, hPerm]
  exact ⟨hEnter, wf.withRuntime (HotSwap.enterCall_preserves wf.runtimeWF hEnter).1 rfl rfl⟩

theorem finishCall_nil_ok (rt : HotSwap.RuntimeState) (symId : Sace.SymId) (entry : HotSwap.Entry) :
    let callId := freshCallId rt.activeCalls
    let call : HotSwap.ActiveCall := ⟨callId, symId, entry.codeId, entry.epoch, entry.contract, []⟩
    let rtEntered : HotSwap.RuntimeState := { rt with
      activeCalls := call :: rt.activeCalls
      epochPinCount := fun e => rt.epochPinCount e + if entry.epoch = e then 1 else 0 }
    HotSwap.finishCallReturning rtEntered callId [] [] = .ok rt := by
  have hPins : (fun e => (rt.epochPinCount e + if entry.epoch = e then 1 else 0) -
      if entry.epoch = e then 1 else 0) = rt.epochPinCount := by
    funext e; exact Nat.add_sub_cancel _ _
  have hNilPerm : ([] : List Nat).isPerm [] = true := rfl
  unfold HotSwap.finishCallReturning
  simp only [List.find?, beq_self_eq_true, List.append_nil, List.nodup_nil, not_true_eq_false,
    ↓reduceIte, hNilPerm, List.erase_cons_head, List.nil_append, hPins]

end SAL.Calls
