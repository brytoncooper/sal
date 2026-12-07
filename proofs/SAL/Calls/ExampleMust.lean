import SAL.Calls.ExampleEval

namespace SAL.Calls.Examples

theorem eval_ticket_cross_call :
    evalSymbol 2 ticketCallSys 3 (.resource "Ticket" 0) ⟨1, []⟩ =
      .ok ⟨.unit, none, ⟨1, [0]⟩, [], consumedTicketRuntime⟩ := by
  have hRes3 := resolveDispatched_ok ticketCallSys_wellFormed (symId := 3) (entry := entry3) (art := art3) rfl rfl
  obtain ⟨hEnt3, _, hSys3WF, _, _⟩ := enterCall_fresh_ok ticketCallSys_wellFormed (symId := 3)
    (entry := entry3) (mustIds := [0]) rfl ticketCallRuntime_synced.toCallSync (by simp)
    (by simp [ticketCallSys, ticketCallRuntime])
  let rt1 : HotSwap.RuntimeState := { ticketCallSys.runtime with
    activeCalls := ⟨freshCallId ticketCallSys.runtime.activeCalls, 3, entry3.codeId, entry3.epoch,
      entry3.contract, [0]⟩ :: ticketCallSys.runtime.activeCalls
    epochPinCount := fun e => ticketCallSys.runtime.epochPinCount e + if entry3.epoch = e then 1 else 0
    mustStore := ticketCallSys.runtime.mustStore.filter (fun id => !([0] : List Nat).contains id) }
  have hEnt3' : HotSwap.enterCall ticketCallSys.runtime 3 (freshCallId ticketCallSys.runtime.activeCalls) [0] =
      .ok rt1 := hEnt3
  have hRes2 : resolveDispatched { ticketCallSys with runtime := rt1 } rt1 2 = .ok (entry2, art2) :=
    resolveDispatched_ok hSys3WF (symId := 2) (entry := entry2) (art := art2) rfl rfl
  obtain ⟨hEnt2, _⟩ := enterCall_nil_ok hSys3WF (symId := 2) (entry := entry2) rfl
  let rt2 : HotSwap.RuntimeState := { rt1 with
    activeCalls := ⟨freshCallId rt1.activeCalls, 2, entry2.codeId, entry2.epoch,
      entry2.contract, []⟩ :: rt1.activeCalls
    epochPinCount := fun e => rt1.epochPinCount e + if entry2.epoch = e then 1 else 0 }
  have hEnt2' : HotSwap.enterCall rt1 2 (freshCallId rt1.activeCalls) [] = .ok rt2 := hEnt2
  have hFin2 : HotSwap.finishCallReturning rt2 (freshCallId rt1.activeCalls) [] [] = .ok rt1 :=
    finishCall_nil_ok rt1 2 entry2
  have hFin3 : HotSwap.finishCallReturning rt1 (freshCallId ticketCallSys.runtime.activeCalls) [0] [] =
      .ok consumedTicketRuntime := by
    have hPins : (fun e => (ticketCallSys.runtime.epochPinCount e + if entry3.epoch = e then 1 else 0) -
        if entry3.epoch = e then 1 else 0) = ticketCallSys.runtime.epochPinCount := by
      funext e; exact Nat.add_sub_cancel _ _
    unfold HotSwap.finishCallReturning
    simp only [rt1, List.find?, beq_self_eq_true, List.append_nil,
      show ([0] : List Nat).isPerm [0] = true from rfl, List.erase_cons_head, hPins]
    simp [ticketCallSys, ticketCallRuntime, consumedTicketRuntime, initialCallRuntime]
  have hBody2Ev : evalCall 0 { ticketCallSys with runtime := rt2 } art2.contract.budget art2.body
      (some (.resource "Ticket" 0)) ⟨1, []⟩ = .ok ⟨.unit, none, ⟨1, [0]⟩, [], rt2⟩ := by
    change evalCall 0 { ticketCallSys with runtime := rt2 } art2.contract.budget (.consume .param) _ _ = _
    rw [evalCall]
    have hp : evalCall 0 { ticketCallSys with runtime := rt2 } art2.contract.budget .param
        (some (.resource "Ticket" 0)) ⟨1, []⟩ = .ok ⟨.resource "Ticket" 0, none, ⟨1, []⟩, [], rt2⟩ := by rw [evalCall]; rfl
    have hRtCon : consumeMustInRuntime rt2 0 = rt2 := by
      simp [consumeMustInRuntime, rt2, rt1, ticketCallSys, ticketCallRuntime]
    simp only [bind, Except.bind, hp, show Ledger.consume ⟨1, []⟩ 0 = .ok ⟨1, [0]⟩ from rfl, mapLedgerFault, hRtCon]
  have hBody3Ev : evalCall 1 { ticketCallSys with runtime := rt1 } art3.contract.budget art3.body
      (some (.resource "Ticket" 0)) ⟨1, []⟩ = .ok ⟨.unit, none, ⟨1, [0]⟩, [], rt1⟩ := by
    change evalCall 1 { ticketCallSys with runtime := rt1 } art3.contract.budget (.callSym 2 .param) _ _ = _
    rw [evalCall]
    have hp : evalCall 1 { ticketCallSys with runtime := rt1 } art3.contract.budget .param
        (some (.resource "Ticket" 0)) ⟨1, []⟩ = .ok ⟨.resource "Ticket" 0, none, ⟨1, []⟩, [], rt1⟩ := by rw [evalCall]; rfl
    have hTr : callTransferMust rt1 ⟨1, []⟩ (.resource "Ticket" 0) = [] := by
      simp [callTransferMust, Value.mustIds, activeOwnedMust, rt1]
    simp only [bind, Except.bind, hp, hRes2, hTr, hEnt2', mapSwapFault, hBody2Ev,
      checkParamReturned, List.filter_nil, hFin2, List.nil_append]
  unfold evalSymbol
  simp only [bind, Except.bind, hRes3, Value.mustIds, hEnt3', mapSwapFault, hBody3Ev, checkParamReturned,
    show ([0] : List Nat).filter (fun id => ([0] : List Nat).contains id) = [0] from rfl,
    show ([0] : List Nat).filter (fun id => !([0] : List Nat).contains id) = [] from rfl, hFin3]

/-- Direct `.callSym` boundary also transfers `Ticket #0` through `HotSwap.enterCall` /
    `HotSwap.finishCallReturning` and reconciles `mustStore` / `consumedMust`. -/
theorem eval_direct_callSym_ticket :
    evalCall 1 ticketCallSys [] (.callSym 2 .param) (some (.resource "Ticket" 0)) ⟨1, []⟩ =
      .ok ⟨.unit, none, ⟨1, [0]⟩, [], consumedTicketRuntime⟩ := by
  have hRes2 := resolveDispatched_ok ticketCallSys_wellFormed (symId := 2) (entry := entry2) (art := art2) rfl rfl
  obtain ⟨hEnt2, _, _, _, _⟩ := enterCall_fresh_ok ticketCallSys_wellFormed (symId := 2)
    (entry := entry2) (mustIds := [0]) rfl ticketCallRuntime_synced.toCallSync (by simp)
    (by simp [ticketCallSys, ticketCallRuntime])
  let rt1 : HotSwap.RuntimeState := { ticketCallSys.runtime with
    activeCalls := ⟨freshCallId ticketCallSys.runtime.activeCalls, 2, entry2.codeId, entry2.epoch,
      entry2.contract, [0]⟩ :: ticketCallSys.runtime.activeCalls
    epochPinCount := fun e => ticketCallSys.runtime.epochPinCount e + if entry2.epoch = e then 1 else 0
    mustStore := ticketCallSys.runtime.mustStore.filter (fun id => !([0] : List Nat).contains id) }
  have hEnt2' : HotSwap.enterCall ticketCallSys.runtime 2 (freshCallId ticketCallSys.runtime.activeCalls) [0] =
      .ok rt1 := hEnt2
  have hFin2 : HotSwap.finishCallReturning rt1 (freshCallId ticketCallSys.runtime.activeCalls) [0] [] =
      .ok consumedTicketRuntime := by
    have hPins : (fun e => (ticketCallSys.runtime.epochPinCount e + if entry2.epoch = e then 1 else 0) -
        if entry2.epoch = e then 1 else 0) = ticketCallSys.runtime.epochPinCount := by
      funext e; exact Nat.add_sub_cancel _ _
    unfold HotSwap.finishCallReturning
    simp only [rt1, List.find?, beq_self_eq_true, List.append_nil,
      show ([0] : List Nat).isPerm [0] = true from rfl, List.erase_cons_head, hPins]
    simp [ticketCallSys, ticketCallRuntime, consumedTicketRuntime, initialCallRuntime]
  have hp : evalCall 1 ticketCallSys [] .param (some (.resource "Ticket" 0)) ⟨1, []⟩ =
      .ok ⟨.resource "Ticket" 0, none, ⟨1, []⟩, [], ticketCallSys.runtime⟩ := by rw [evalCall]; rfl
  have hTr : callTransferMust ticketCallSys.runtime ⟨1, []⟩ (.resource "Ticket" 0) = [0] := by
    simp [callTransferMust, Value.mustIds, activeOwnedMust, ticketCallSys, ticketCallRuntime, initialCallRuntime]
  have hBody2 : evalCall 0 { ticketCallSys with runtime := rt1 } art2.contract.budget art2.body
      (some (.resource "Ticket" 0)) ⟨1, []⟩ = .ok ⟨.unit, none, ⟨1, [0]⟩, [], rt1⟩ := by
    change evalCall 0 { ticketCallSys with runtime := rt1 } art2.contract.budget (.consume .param) _ _ = _
    rw [evalCall]
    have hp2 : evalCall 0 { ticketCallSys with runtime := rt1 } art2.contract.budget .param
        (some (.resource "Ticket" 0)) ⟨1, []⟩ = .ok ⟨.resource "Ticket" 0, none, ⟨1, []⟩, [], rt1⟩ := by rw [evalCall]; rfl
    have hRtCon : consumeMustInRuntime rt1 0 = rt1 := by
      simp [consumeMustInRuntime, rt1, ticketCallSys, ticketCallRuntime]
    simp only [bind, Except.bind, hp2, show Ledger.consume ⟨1, []⟩ 0 = .ok ⟨1, [0]⟩ from rfl, mapLedgerFault, hRtCon]
  rw [evalCall]
  simp only [bind, Except.bind, hp, hRes2, hTr, hEnt2', mapSwapFault, hBody2, checkParamReturned,
    show ([0] : List Nat).filter (fun id => ([0] : List Nat).contains id) = [0] from rfl,
    show ([0] : List Nat).filter (fun id => !([0] : List Nat).contains id) = [] from rfl, hFin2, List.nil_append]

end SAL.Calls.Examples
