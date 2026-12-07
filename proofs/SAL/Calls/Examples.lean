import SAL.Calls.ExampleMust

namespace SAL.Calls.Examples

/-- Concrete linear `must Ticket` ownership transfer across a live `.callSym` boundary:
    Symbol 3 moves `Ticket #0` into Symbol 2, which consumes it once — removing `0` from
    `HotSwap.RuntimeState.mustStore`, recording `0` in `consumedMust`, preserving `LedgerSynced`,
    and making any subsequent `HotSwap.enterCall` with `[0]` fail with `.error .unknownMust`. -/
theorem linear_must_cross_call_witness :
    CallSystemWellFormed Unified.canonicalCodec ticketCallSys ∧
    LedgerSynced ticketCallRuntime ⟨1, []⟩ ∧
    evalSymbol 2 ticketCallSys 3 (.resource "Ticket" 0) ⟨1, []⟩ =
      .ok ⟨.unit, none, ⟨1, [0]⟩, [], consumedTicketRuntime⟩ ∧
    evalCall 1 ticketCallSys [] (.callSym 2 .param) (some (.resource "Ticket" 0)) ⟨1, []⟩ =
      .ok ⟨.unit, none, ⟨1, [0]⟩, [], consumedTicketRuntime⟩ ∧
    0 ∉ consumedTicketRuntime.mustStore ∧
    0 ∈ consumedTicketRuntime.consumedMust ∧
    LedgerSynced consumedTicketRuntime ⟨1, [0]⟩ ∧
    HotSwap.enterCall consumedTicketRuntime 2 99 [0] = .error .unknownMust ∧
    HotSwap.enterCall consumedTicketRuntime 3 99 [0] = .error .unknownMust :=
  ⟨ticketCallSys_wellFormed, ticketCallRuntime_synced, eval_ticket_cross_call,
    eval_direct_callSym_ticket,
    by simp [consumedTicketRuntime], by simp [consumedTicketRuntime], consumedTicketRuntime_synced,
    consumedTicketRuntime_synced.spent_enterCall_unknownMust
      (entry := entry2) (page := entry2.page 2) rfl rfl rfl (by simp),
    consumedTicketRuntime_synced.spent_enterCall_unknownMust
      (entry := entry3) (page := entry3.page 3) rfl rfl rfl (by simp)⟩

/-- Concrete Theorem 3 witness: changing Symbol 0's contract puts caller Symbol 1 into
    `Sace.workSet` AND makes `HotSwap.applySwap` reject with `.error .abiMismatch`. -/
theorem contract_change_impact_witness :
    let breakingRepo := initialCallSys.repo.applyEdit 0 (some sym0Breaking)
    1 ∈ Sace.workSet initialCallSys.repo breakingRepo [0] ∧
    breakingRepo.IndexExact ∧
    HotSwap.applySwap initialCallSys.runtime 0 20 (breakingContract.toRuntime codec) true =
      .error .abiMismatch :=
  symContract_change_forces_caller_impact callFixture_wellFormed
    (caller := 1) (callee := 0) (callerEntry := entry1) (calleeEntry := entry0)
    (callerArt := art1) (calleeArt := art0V1) (before := sym0V1) (updated := sym0Breaking)
    (newContract := breakingContract) (candidateCode := 20) (allocOk := true)
    rfl rfl List.mem_cons_self rfl rfl rfl rfl rfl (by decide)

/-- Concrete `.secretAtSink` rejection both statically (`checkSymBody`) and dynamically across a
    live `.callSym` boundary (`evalCall`). -/
theorem secret_at_sink_cross_call_rejected :
    checkSymBody initialCallSys.contractTable logPsiContract evilLeakBody =
      .error (.secretAtSink .log) ∧
    evalCall 2 evilLeakSys [.log] (.callSym 4 (.number (.nominal "Psi") 7)) none {} =
      .error .secretAtSink := by
  refine ⟨rfl, ?_⟩
  let rtE : HotSwap.RuntimeState := { evilLeakSys.runtime with
    activeCalls := [⟨0, 4, 14, 4, logPsiContract.toRuntime codec, []⟩]
    epochPinCount := fun e => if 4 = e then 1 else 0 }
  have hNum : evalCall 2 evilLeakSys [.log] (.number (.nominal "Psi") 7) none {} =
      .ok ⟨.number (.nominal "Psi") 7, none, {}, [], evilLeakSys.runtime⟩ := by rw [evalCall]
  have hRes : resolveDispatched evilLeakSys evilLeakSys.runtime 4 = .ok (entryEvil, evilLeakArt) := by
    simp [resolveDispatched, evilLeakSys, initialCallRuntime, initialCallCodeStore, entryEvil,
      HotSwap.executeCode, bind, Except.bind]
  have hEnt : HotSwap.enterCall evilLeakSys.runtime 4 (freshCallId evilLeakSys.runtime.activeCalls) [] = .ok rtE := by
    simp [HotSwap.enterCall, evilLeakSys, initialCallRuntime, HotSwap.executeCode, entryEvil, freshCallId, rtE]; rfl
  have hLeak : evalCall 1 { evilLeakSys with runtime := rtE } evilLeakArt.contract.budget
      evilLeakArt.body (some (.number (.nominal "Psi") 7)) {} = .error .secretAtSink := by
    change evalCall 1 { evilLeakSys with runtime := rtE } [.log] (.emit .log (.secret .param)) _ _ = _
    rw [evalCall]
    have hSec : evalCall 1 { evilLeakSys with runtime := rtE } [.log] (.secret .param)
        (some (.number (.nominal "Psi") 7)) {} =
        .ok ⟨.secret (.number (.nominal "Psi") 7), some (.number (.nominal "Psi") 7), {}, [], rtE⟩ := by
      rw [evalCall]
      have hp : evalCall 1 { evilLeakSys with runtime := rtE } [.log] .param
          (some (.number (.nominal "Psi") 7)) {} =
          .ok ⟨.number (.nominal "Psi") 7, some (.number (.nominal "Psi") 7), {}, [], rtE⟩ := by
        rw [evalCall]; rfl
      simp only [bind, Except.bind, hp, Value.type, NumberKind.type, Ty.copyable, ↓reduceIte]
    simp only [bind, Except.bind, hSec, List.mem_singleton, decide_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Effect.isSink, Value.type, Ty.secret, Bool.and_self]
  rw [evalCall]
  simp only [bind, Except.bind, hNum, hRes, callTransferMust, Value.mustIds, List.filter_nil,
    hEnt, mapSwapFault, hLeak]

end SAL.Calls.Examples
