import SAL.Calls.MustTransfer

namespace SAL.Calls

private theorem foldl_max_ge (calls : List HotSwap.ActiveCall) (acc : Nat) :
    acc ≤ calls.foldl (fun a c => max a (c.callId + 1)) acc := by
  induction calls generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons c cs ih =>
    exact Nat.le_trans (Nat.le_max_left acc (c.callId + 1)) (ih (max acc (c.callId + 1)))

private theorem foldl_max_gt (calls : List HotSwap.ActiveCall) (acc : Nat)
    {call : HotSwap.ActiveCall} (hMem : call ∈ calls) :
    call.callId < calls.foldl (fun a c => max a (c.callId + 1)) acc := by
  induction calls generalizing acc with
  | nil => cases hMem
  | cons c cs ih =>
    simp only [List.mem_cons] at hMem
    simp only [List.foldl_cons]
    rcases hMem with rfl | hTail
    · have h1 : call.callId + 1 ≤ max acc (call.callId + 1) := Nat.le_max_right _ _
      have h2 := foldl_max_ge cs (max acc (call.callId + 1))
      omega
    · exact ih (max acc (c.callId + 1)) hTail

theorem freshCallId_gt {calls : List HotSwap.ActiveCall} {call : HotSwap.ActiveCall}
    (hMem : call ∈ calls) : call.callId < freshCallId calls :=
  foldl_max_gt calls 0 hMem

theorem freshCallId_unused (calls : List HotSwap.ActiveCall) :
    calls.any (fun c => c.callId == freshCallId calls) = false := by
  cases hAny : calls.any (fun c => c.callId == freshCallId calls) with
  | false => rfl
  | true =>
    obtain ⟨c, hMem, hEq⟩ := List.any_eq_true.mp hAny
    have hGt := freshCallId_gt hMem
    have hId : c.callId = freshCallId calls := beq_iff_eq.mp hEq
    omega

theorem resolveDispatched_ok {codec : Unified.ContractCodec} {sys : CallSystem}
    (wf : CallSystemWellFormed codec sys) {symId : Sace.SymId}
    {entry : HotSwap.Entry} {art : CallArtifact}
    (hDisp : sys.runtime.dispatch[symId]? = some entry)
    (hArt : sys.codeStore[entry.codeId]? = some art) :
    resolveDispatched sys sys.runtime symId = .ok (entry, art) := by
  have hExec := wf.dispatch_executeCode hDisp
  simp [resolveDispatched, bind, Except.bind, hDisp, hExec, hArt]

/-- Entering a dispatched call transfers `mustIds` from `mustStore` into the active call,
    pins `entry.epoch`, and preserves `CallSystemWellFormed` and `CallLedgerSync`. -/
theorem enterCall_fresh_ok {codec : Unified.ContractCodec} {sys : CallSystem}
    (wf : CallSystemWellFormed codec sys) {symId : Sace.SymId} {entry : HotSwap.Entry}
    {ledger : Ledger} {mustIds : List Nat}
    (hDisp : sys.runtime.dispatch[symId]? = some entry)
    (hSync : CallLedgerSync sys.runtime ledger)
    (hNodup : mustIds.Nodup) (hSub : ∀ id ∈ mustIds, id ∈ sys.runtime.mustStore) :
    let callId := freshCallId sys.runtime.activeCalls
    let rem := sys.runtime.mustStore.filter (fun id => !mustIds.contains id)
    let call : HotSwap.ActiveCall := ⟨callId, symId, entry.codeId, entry.epoch, entry.contract, mustIds⟩
    let rtEntered : HotSwap.RuntimeState := { sys.runtime with
      activeCalls := call :: sys.runtime.activeCalls
      epochPinCount := fun e => sys.runtime.epochPinCount e + if entry.epoch = e then 1 else 0
      mustStore := rem }
    HotSwap.enterCall sys.runtime symId callId mustIds = .ok rtEntered ∧
    HotSwap.WellFormed rtEntered ∧
    CallSystemWellFormed codec { sys with runtime := rtEntered } ∧
    CallLedgerSync rtEntered ledger ∧
    rtEntered.epochPinCount entry.epoch = sys.runtime.epochPinCount entry.epoch + 1 := by
  have hExec := wf.dispatch_executeCode hDisp
  have hUnused := freshCallId_unused sys.runtime.activeCalls
  have hStoreNodup : sys.runtime.mustStore.Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp wf.runtimeWF.mustUnique).1).1
  have hPerm : (mustIds ++ sys.runtime.mustStore.filter (fun id => !mustIds.contains id)).isPerm
      sys.runtime.mustStore = true :=
    List.isPerm_iff.mpr (perm_append_filter_not_contains hStoreNodup hNodup hSub)
  have hEnter : HotSwap.enterCall sys.runtime symId (freshCallId sys.runtime.activeCalls) mustIds =
      .ok { sys.runtime with
        activeCalls := ⟨freshCallId sys.runtime.activeCalls, symId, entry.codeId, entry.epoch,
          entry.contract, mustIds⟩ :: sys.runtime.activeCalls
        epochPinCount := fun e => sys.runtime.epochPinCount e + if entry.epoch = e then 1 else 0
        mustStore := sys.runtime.mustStore.filter (fun id => !mustIds.contains id) } := by
    unfold HotSwap.enterCall
    simp only [hDisp, hExec, hUnused, Bool.false_eq_true, ↓reduceIte, hNodup,
      not_true_eq_false, hPerm]
  obtain ⟨hRtWF, hLedPerm, _⟩ := HotSwap.enterCall_preserves wf.runtimeWF hEnter
  refine ⟨hEnter, hRtWF, wf.withRuntime hRtWF rfl rfl, ⟨?_, hSync.consumedSub, ?_⟩, by simp⟩
  · intro id; rw [← hLedPerm.count_eq id]; exact hSync.ledgerCount id
  · intro id hSp hMem; exact hSync.spentNotStored id hSp (List.mem_filter.mp hMem).1

end SAL.Calls
