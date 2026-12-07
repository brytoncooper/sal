import SAL.Calls.SoundnessEval

namespace SAL.Calls

/-!
Note: `evalCall` / `evalSymbol` evaluate atomically against a fixed `sys` snapshot while pinning
active callee epochs through `HotSwap.enterCall` / `HotSwap.finishCallReturning`;
`SAL.HotSwap.retireCode_preserves` separately enforces that pinned code cannot be retired mid-call.
-/

/-- Theorem 1 (Expression Form): Under `CallSystemWellFormed` and `LedgerSynced`, evaluating ANY
    well-typed `CallExpr` never triggers a safety fault and preserves types, transitive budgets,
    zero `Secret` values at sinks, linear `must` conservation, `HotSwap.WellFormed`,
    `RuntimeFrameEq` (codePages/dispatch/freedCodes/activeCalls/epochPinCount), and `LedgerSynced`. -/
theorem inter_symbol_call_sound {codec : Unified.ContractCodec} {fuel : Nat} {sys : CallSystem}
    {budget : Budget} {paramTy ty : Ty} {paramLive liveAfter : Bool}
    {expr : CallExpr} {argVal : Option Value} {ledger : Ledger}
    (wf : CallSystemWellFormed codec sys)
    (hChk : checkCallExpr sys.contractTable budget paramTy paramLive expr = .ok (ty, liveAfter))
    (hMatch : ParamMatches paramTy paramLive argVal)
    (hBal : ledger.Balanced [argVal] (fun _ => 0))
    (hSync : LedgerSynced sys.runtime ledger)
    (hStored : ∀ v, argVal = some v → ∀ id ∈ v.mustIds, id ∈ sys.runtime.mustStore) :
    evalCall fuel sys budget expr argVal ledger = .error .outOfFuel ∨
    ∃ res consumed,
      evalCall fuel sys budget expr argVal ledger = .ok res ∧
      res.value.type = ty ∧ res.value.Valid ∧ ParamMatches paramTy liveAfter res.argAfter ∧
      (∀ ev ∈ res.trace, ev.effect ∈ budget) ∧
      (∀ entry ∈ res.audit, entry.effect.isSink = true → entry.argument.type.secret = false) ∧
      res.ledger.Balanced [res.argAfter] (hold (fun _ => 0) res.value) ∧
      ledger.next ≤ res.ledger.next ∧ res.ledger.spent = consumed ++ ledger.spent ∧
      (∀ id, consumed.count id + res.value.owns id + Store.owns id [res.argAfter] =
        if id < ledger.next then Store.owns id [argVal]
        else if id < res.ledger.next then 1 else 0) ∧
      HotSwap.WellFormed res.runtime ∧ RuntimeFrameEq sys.runtime res.runtime ∧
      res.runtime.epochPinCount = sys.runtime.epochPinCount ∧
      res.runtime.activeCalls = sys.runtime.activeCalls ∧
      LedgerSynced res.runtime res.ledger := by
  have hNoAct := activeOwnedMust_empty_of_synced hBal hSync hStored
  have hOut := evalCall_sound fuel wf hChk hMatch hBal hSync.toCallSync
  cases hEv : evalCall fuel sys budget expr argVal ledger with
  | error f =>
    rw [hEv] at hOut; cases f with | outOfFuel => exact .inl rfl | _ => exact False.elim hOut
  | ok res =>
    rw [hEv] at hOut
    obtain ⟨hTy, hVal, hM, hB, hAud, ⟨hNext, consumed, hSpent⟩, hRtWF, hFr, hCSync⟩ := hOut
    obtain ⟨hTr, hSink⟩ := auditSafe_trace_and_sinks hAud
    have hResSync : LedgerSynced res.runtime res.ledger :=
      hCSync.toLedgerSynced (fun _ hSp => Ledger.spent_lt_of_balanced hB hSp)
        (fun id hAct => False.elim (hNoAct id (by simpa [activeOwnedMust, hFr.activeCalls] using hAct)))
    exact .inr ⟨res, consumed, rfl, hTy, hVal, hM, hTr, hSink, hB, hNext, hSpent,
      total_conservation_of_balanced hBal hB hNext hSpent, hRtWF, hFr,
      hFr.epochPinCount, hFr.activeCalls, hResSync⟩

/-- Theorem 1 (Dispatched Symbol Entry Point): Invoking ANY dispatched symbol `symId` via
    `evalSymbol` never triggers a safety fault and reconciles `SAL.Ledger` with `HotSwap.RuntimeState`
    (`LedgerSynced`), preserving `HotSwap.WellFormed`, `RuntimeFrameEq`, and `epochPinCount`. -/
theorem evalSymbol_sound {codec : Unified.ContractCodec} {fuel : Nat} {sys : CallSystem}
    {symId : Sace.SymId} {entry : HotSwap.Entry} {art : CallArtifact}
    {argVal : Value} {ledger : Ledger}
    (wf : CallSystemWellFormed codec sys)
    (hDisp : sys.runtime.dispatch[symId]? = some entry)
    (hArt : sys.codeStore[entry.codeId]? = some art)
    (hArgTy : argVal.type = art.contract.paramTy) (hArgValid : argVal.Valid)
    (hBal : ledger.Balanced [some argVal] (fun _ => 0))
    (hSync : LedgerSynced sys.runtime ledger)
    (hStored : ∀ id ∈ argVal.mustIds, id ∈ sys.runtime.mustStore) :
    evalSymbol fuel sys symId argVal ledger = .error .outOfFuel ∨
    ∃ res consumed,
      evalSymbol fuel sys symId argVal ledger = .ok res ∧
      res.value.type = art.contract.retTy ∧ res.value.Valid ∧
      (∀ ev ∈ res.trace, ev.effect ∈ art.contract.budget) ∧
      (∀ e ∈ res.audit, e.effect.isSink = true → e.argument.type.secret = false) ∧
      res.ledger.Balanced [none] (hold (fun _ => 0) res.value) ∧
      ledger.next ≤ res.ledger.next ∧ res.ledger.spent = consumed ++ ledger.spent ∧
      (∀ id, consumed.count id + res.value.owns id =
        if id < ledger.next then argVal.owns id else if id < res.ledger.next then 1 else 0) ∧
      HotSwap.WellFormed res.runtime ∧ RuntimeFrameEq sys.runtime res.runtime ∧
      res.runtime.epochPinCount = sys.runtime.epochPinCount ∧
      LedgerSynced res.runtime res.ledger := by
  cases fuel with
  | zero => exact .inl rfl
  | succ fuel' =>
    have hNoAct := activeOwnedMust_empty_of_synced hBal hSync (fun v hEq => Option.some.inj hEq ▸ hStored)
    have hRes := resolveDispatched_ok wf hDisp hArt
    obtain ⟨hEnt, _, hSysEntWF, hEntSync, _⟩ :=
      enterCall_fresh_ok wf hDisp hSync.toCallSync argVal.mustIds_nodup hStored
    obtain ⟨liveAfter, hBodyChk, hClosed⟩ := checkSymBody_ok_inv (wf.allPagesTyped entry.codeId art hArt)
    have hEntTab : ({ sys with runtime := _ } : CallSystem).contractTable = sys.contractTable := rfl
    have hArgM : ParamMatches art.contract.paramTy true (some argVal) := ⟨argVal, rfl, hArgTy, hArgValid⟩
    have hOut := evalCall_sound fuel' hSysEntWF (hEntTab.symm ▸ hBodyChk) hArgM hBal hEntSync
    unfold evalSymbol; simp only [bind, Except.bind, hRes, hEnt, mapSwapFault]
    cases hEv : evalCall fuel' _ art.contract.budget art.body (some argVal) ledger with
    | error f =>
      rw [hEv] at hOut; cases f with | outOfFuel => exact .inl rfl | _ => exact False.elim hOut
    | ok bodyRes =>
      rw [hEv] at hOut
      obtain ⟨hBTy, hBVal, hBM, hBBal, hBAud, ⟨hNext, consumed, hSpent⟩, hBWF, hBFr, hBSync⟩ := hOut
      obtain ⟨hRetOk, hZero⟩ := hBM.closed_owns hClosed
      obtain ⟨hFin, hDoneWF, hDoneFr, hDoneSync⟩ :=
        finishCall_entered_ok argVal.mustIds_nodup hBWF hBSync hBFr
      have hBalNone : bodyRes.ledger.Balanced [none] (hold (fun _ => 0) bodyRes.value) := by
        intro id; have h := hBBal id; rw [hZero id] at h; simpa [Store.owns] using h
      have hResSync : LedgerSynced _ bodyRes.ledger :=
        hDoneSync.toLedgerSynced (fun _ hSp => Ledger.spent_lt_of_balanced hBalNone hSp)
          (fun id hAct => False.elim (hNoAct id (by simpa [activeOwnedMust, hDoneFr.activeCalls] using hAct)))
      obtain ⟨hTr, hSink⟩ := auditSafe_trace_and_sinks hBAud
      simp only [hRetOk, hFin]
      refine .inr ⟨_, consumed, rfl, hBTy, hBVal, hTr, hSink, hBalNone, hNext, hSpent, ?_,
        hDoneWF, hDoneFr, hDoneFr.epochPinCount, hResSync⟩
      intro id; simpa [Store.owns] using total_conservation_of_balanced hBal hBalNone hNext hSpent id

end SAL.Calls
