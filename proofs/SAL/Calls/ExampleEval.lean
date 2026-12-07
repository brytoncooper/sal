import SAL.Calls.ExampleWF

namespace SAL.Calls.Examples

theorem eval_caller_helper {sys : CallSystem} {calleeEntry : HotSwap.Entry}
    {calleeArt : CallArtifact} {delta : Int64}
    (wf : CallSystemWellFormed codec sys)
    (hDisp1 : sys.runtime.dispatch[1]? = some entry1)
    (hArt1 : sys.codeStore[11]? = some art1)
    (hDisp0 : sys.runtime.dispatch[0]? = some calleeEntry)
    (hArt0 : sys.codeStore[calleeEntry.codeId]? = some calleeArt)
    (hBody0 : calleeArt.body = .add (.nominal "Psi") .param (.number (.nominal "Psi") delta))
    (x : Int64) :
    evalSymbol 2 sys 1 (.number (.nominal "Psi") x) {} =
      .ok ⟨.number (.nominal "Psi") (x + delta), none, {}, [], sys.runtime⟩ := by
  have hRes1 := resolveDispatched_ok wf hDisp1 hArt1
  obtain ⟨hEnt1, hSys1WF⟩ := enterCall_nil_ok wf hDisp1
  let rt1 : HotSwap.RuntimeState := { sys.runtime with
    activeCalls := ⟨freshCallId sys.runtime.activeCalls, 1, entry1.codeId, entry1.epoch,
      entry1.contract, []⟩ :: sys.runtime.activeCalls
    epochPinCount := fun e => sys.runtime.epochPinCount e + if entry1.epoch = e then 1 else 0 }
  have hEnt1' : HotSwap.enterCall sys.runtime 1 (freshCallId sys.runtime.activeCalls) [] = .ok rt1 := hEnt1
  have hRes0 : resolveDispatched { sys with runtime := rt1 } rt1 0 = .ok (calleeEntry, calleeArt) :=
    resolveDispatched_ok hSys1WF hDisp0 hArt0
  obtain ⟨hEnt0, _⟩ := enterCall_nil_ok hSys1WF hDisp0
  let rt2 : HotSwap.RuntimeState := { rt1 with
    activeCalls := ⟨freshCallId rt1.activeCalls, 0, calleeEntry.codeId, calleeEntry.epoch,
      calleeEntry.contract, []⟩ :: rt1.activeCalls
    epochPinCount := fun e => rt1.epochPinCount e + if calleeEntry.epoch = e then 1 else 0 }
  have hEnt0' : HotSwap.enterCall rt1 0 (freshCallId rt1.activeCalls) [] = .ok rt2 := hEnt0
  have hFin0 : HotSwap.finishCallReturning rt2 (freshCallId rt1.activeCalls) [] [] = .ok rt1 :=
    finishCall_nil_ok rt1 0 calleeEntry
  have hFin1 : HotSwap.finishCallReturning rt1 (freshCallId sys.runtime.activeCalls) [] [] =
      .ok sys.runtime := finishCall_nil_ok sys.runtime 1 entry1
  have hBody0Ev : evalCall 0 { sys with runtime := rt2 } calleeArt.contract.budget calleeArt.body
      (some (.number (.nominal "Psi") x)) {} =
      .ok ⟨.number (.nominal "Psi") (x + delta), some (.number (.nominal "Psi") x), {}, [], rt2⟩ := by
    rw [hBody0, evalCall]
    have hp : evalCall 0 { sys with runtime := rt2 } calleeArt.contract.budget .param
        (some (.number (.nominal "Psi") x)) {} =
        .ok ⟨.number (.nominal "Psi") x, some (.number (.nominal "Psi") x), {}, [], rt2⟩ := by
      rw [evalCall]; rfl
    have hc : evalCall 0 { sys with runtime := rt2 } calleeArt.contract.budget
        (.number (.nominal "Psi") delta) (some (.number (.nominal "Psi") x)) {} =
        .ok ⟨.number (.nominal "Psi") delta, some (.number (.nominal "Psi") x), {}, [], rt2⟩ := by
      rw [evalCall]
    simp only [bind, Except.bind, hp, readCallNumber, ↓reduceIte, hc, CallResult.prepend, List.nil_append]
  have hBody1Ev : evalCall 1 { sys with runtime := rt1 } art1.contract.budget art1.body
      (some (.number (.nominal "Psi") x)) {} =
      .ok ⟨.number (.nominal "Psi") (x + delta), some (.number (.nominal "Psi") x), {}, [], rt1⟩ := by
    change evalCall 1 { sys with runtime := rt1 } art1.contract.budget (.callSym 0 .param) _ _ = _
    rw [evalCall]
    have hp : evalCall 1 { sys with runtime := rt1 } art1.contract.budget .param
        (some (.number (.nominal "Psi") x)) {} =
        .ok ⟨.number (.nominal "Psi") x, some (.number (.nominal "Psi") x), {}, [], rt1⟩ := by
      rw [evalCall]; rfl
    have hTr : callTransferMust rt1 {} (.number (.nominal "Psi") x) = [] := rfl
    simp only [bind, Except.bind, hp, hRes0, hTr, hEnt0', mapSwapFault, hBody0Ev,
      checkParamReturned, Value.type, NumberKind.type, Ty.copyable, ↓reduceIte,
      List.filter_nil, hFin0, List.nil_append]
  unfold evalSymbol
  simp only [bind, Except.bind, hRes1, Value.mustIds, hEnt1', mapSwapFault, hBody1Ev,
    checkParamReturned, Value.type, NumberKind.type, Ty.copyable, ↓reduceIte,
    List.filter_nil, hFin1]

/-- Concrete execution BEFORE hot-swap: unmodified Symbol 1 (`caller`) invokes Symbol 0 (`v1`: +10)
    on `32 Psi` and returns `42 Psi` with empty audit and exact unchanged `RuntimeState` / epoch pins. -/
theorem call_before_hotswap_witness :
    evalSymbol 2 initialCallSys 1 (.number (.nominal "Psi") 32) {} =
      .ok ⟨.number (.nominal "Psi") 42, none, {}, [], initialCallRuntime⟩ :=
  eval_caller_helper callFixture_wellFormed rfl rfl rfl rfl rfl 32

/-- Concrete O(1) live hot-swap of Symbol 0 (`v1` +10 → `v2` +100) with ZERO change to Symbol 1:
    `workSet = [0]`, `CallSystemWellFormed` is preserved, Symbol 1 is untouched, and
    `caller(32 Psi)` immediately returns `132 Psi` with exact unchanged epoch pins. -/
theorem call_hotswap_o1_witness :
    (Sace.workSet initialCallRepo swappedCallRepo [0]).toList = [0] ∧
    CallSystemWellFormed Unified.canonicalCodec swappedCallSys ∧
    swappedCallSys.runtime.dispatch[1]? = some entry1 ∧
    swappedCallSys.codeStore[11]? = some art1 ∧
    evalSymbol 2 swappedCallSys 1 (.number (.nominal "Psi") 32) {} =
      .ok ⟨.number (.nominal "Psi") 132, none, {}, [], swappedCallRuntime⟩ := by
  have hSwapOk : HotSwap.applySwap initialCallRuntime 0 20 (psiContract.toRuntime codec) true =
      .ok swappedCallRuntime :=
    HotSwap.applySwap_ok_of_guards (existing := entry0) rfl rfl rfl rfl (by simp [initialCallRuntime])
  obtain ⟨hWork, hNextWF, _, hDisp0, hArt0, hUnmod⟩ :=
    hotswap_preserves_caller_soundness callFixture_wellFormed (callee := 0) (before := sym0V1)
      (newBody := sym0BodyV2) (newArt := art0V2) (candidateCode := 20)
      rfl rfl (fun _ h => h) rfl rfl hSwapOk
  have hDisp1 : swappedCallSys.runtime.dispatch[1]? = some entry1 := (hUnmod 1 (by decide)).1
  have hArt1 : swappedCallSys.codeStore[11]? = some art1 := (hUnmod 1 (by decide)).2 entry1 rfl
  exact ⟨hWork, hNextWF, hDisp1, hArt1,
    eval_caller_helper hNextWF hDisp1 hArt1 hDisp0 hArt0 rfl 32⟩

end SAL.Calls.Examples
