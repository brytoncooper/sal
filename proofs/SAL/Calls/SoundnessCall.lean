import SAL.Calls.SoundnessStep

namespace SAL.Calls

theorem sound_consume {fuel : Nat} {sys : CallSystem} {budget : Budget} {paramTy ty : Ty}
    {paramLive liveAfter : Bool} {target : CallExpr}
    {argVal : Option Value} {ledger : Ledger} {frame : Nat → Nat}
    (hChk : checkCallExpr sys.contractTable budget paramTy paramLive (.consume target) = .ok (ty, liveAfter))
    (ihT : ∀ {t l}, checkCallExpr sys.contractTable budget paramTy paramLive target = .ok (t, l) →
      CallOutcomeOK sys budget paramTy t l frame ledger (evalCall fuel sys budget target argVal ledger)) :
    CallOutcomeOK sys budget paramTy ty liveAfter frame ledger
      (evalCall fuel sys budget (.consume target) argVal ledger) := by
  obtain ⟨_, rfl, hT⟩ := check_consume_inv hChk
  have hOut := ihT hT; rw [evalCall]
  cases hEv : evalCall fuel sys budget target argVal ledger with
  | error f => rw [hEv] at hOut; cases f with | outOfFuel => trivial | _ => exact False.elim hOut
  | ok res =>
    rw [hEv] at hOut; obtain ⟨hV, _, hM', hB', hAud, hExt, hRtWF, hFr, hSync⟩ := hOut
    obtain ⟨tid, hRes⟩ := Value.resource_of_type hV
    obtain ⟨after, hCon, hBA, hAdv⟩ := Ledger.consume_balanced (hRes ▸ hB')
    have hAfterEq : after = { res.ledger with spent := tid :: res.ledger.spent } := by
      unfold Ledger.consume at hCon; split at hCon
      · cases hCon
      · split at hCon
        · cases hCon
        · exact (Except.ok.inj hCon).symm
    obtain ⟨hRtWF2, hFr2, hSync2⟩ := consumeMustInRuntime_preserves (tid := tid) hRtWF hSync
    simp only [bind, Except.bind, hRes, hCon, mapLedgerFault, CallOutcomeOK]
    exact ⟨rfl, .inl rfl, hM', evalCall_copy_balanced hBA rfl, hAud, hExt.trans hAdv,
      hRtWF2, hFr.trans hFr2, hAfterEq ▸ hSync2⟩

theorem sound_emit {fuel : Nat} {sys : CallSystem} {budget : Budget} {paramTy ty : Ty}
    {paramLive liveAfter : Bool} {eff : Effect} {arg : CallExpr}
    {argVal : Option Value} {ledger : Ledger} {frame : Nat → Nat}
    (hChk : checkCallExpr sys.contractTable budget paramTy paramLive (.emit eff arg) = .ok (ty, liveAfter))
    (ih : ∀ {t l}, checkCallExpr sys.contractTable budget paramTy paramLive arg = .ok (t, l) →
      CallOutcomeOK sys budget paramTy t l frame ledger (evalCall fuel sys budget arg argVal ledger)) :
    CallOutcomeOK sys budget paramTy ty liveAfter frame ledger
      (evalCall fuel sys budget (.emit eff arg) argVal ledger) := by
  obtain ⟨argTy, rfl, hMem, hAcc, hCopy, hSink, hIn⟩ := check_emit_inv hChk
  have hOut := ih hIn; rw [evalCall]
  cases hEv : evalCall fuel sys budget arg argVal ledger with
  | error f => rw [hEv] at hOut; cases f with | outOfFuel => trivial | _ => exact False.elim hOut
  | ok res =>
    rw [hEv] at hOut; obtain ⟨hV, _, hM', hB', hAud, hExt, hRtWF, hFr, hSync⟩ := hOut
    have hVC : res.value.type.copyable = true := hV ▸ hCopy
    have hVS : (eff.isSink && res.value.type.secret) = false := hV ▸ hSink
    have hB'' : res.ledger.Balanced [res.argAfter] frame := by rwa [hold_copy hVC] at hB'
    simp only [bind, Except.bind, hMem, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hVS, hVC, CallOutcomeOK]
    exact ⟨rfl, .inl rfl, hM', evalCall_copy_balanced hB'' rfl,
      hAud.append (by simpa [AuditSafe, hV] using And.intro hMem hAcc), hExt, hRtWF, hFr, hSync⟩

theorem sound_callSym {codec : Unified.ContractCodec} {fuel' : Nat} {sys : CallSystem}
    (wf : CallSystemWellFormed codec sys) {budget : Budget} {paramTy ty : Ty}
    {paramLive liveAfter : Bool} {callee : Sace.SymId} {arg : CallExpr}
    {argVal : Option Value} {ledger : Ledger} {frame : Nat → Nat}
    (hChk : checkCallExpr sys.contractTable budget paramTy paramLive (.callSym callee arg) =
      .ok (ty, liveAfter))
    (ihArg : ∀ {t l}, checkCallExpr sys.contractTable budget paramTy paramLive arg = .ok (t, l) →
      CallOutcomeOK sys budget paramTy t l frame ledger
        (evalCall (fuel' + 1) sys budget arg argVal ledger))
    (ihBody : ∀ {s : CallSystem} {b : Budget} {pt t : Ty} {pl la : Bool} {e : CallExpr}
        {av : Option Value} {ld : Ledger} {fr : Nat → Nat},
      CallSystemWellFormed codec s →
      checkCallExpr s.contractTable b pt pl e = .ok (t, la) →
      ParamMatches pt pl av → ld.Balanced [av] fr → CallLedgerSync s.runtime ld →
      CallOutcomeOK s b pt t la fr ld (evalCall fuel' s b e av ld)) :
    CallOutcomeOK sys budget paramTy ty liveAfter frame ledger
      (evalCall (fuel' + 1) sys budget (.callSym callee arg) argVal ledger) := by
  obtain ⟨calleeC, hTab, rfl, hSub, hArgChk⟩ := check_callSym_inv hChk
  obtain ⟨entry, calleeArt, hDisp, hArt, hArtC, _, _⟩ := wf.contractTable_dispatch hTab
  have hOutA := ihArg hArgChk; rw [evalCall]
  cases hEvA : evalCall (fuel' + 1) sys budget arg argVal ledger with
  | error f =>
    rw [hEvA] at hOutA; cases f with | outOfFuel => trivial | _ => exact False.elim hOutA
  | ok argRes =>
    rw [hEvA] at hOutA; obtain ⟨hATy, hAVal, hAM, hABal, hAAud, hAExt, hAWF, hAFr, hASync⟩ := hOutA
    have wfA := wf.withRuntime hAWF hAFr.dispatch hAFr.codePages
    have hDispA : argRes.runtime.dispatch[callee]? = some entry := hAFr.dispatch.symm ▸ hDisp
    have hRes : resolveDispatched sys argRes.runtime callee = .ok (entry, calleeArt) :=
      resolveDispatched_ok wfA hDispA hArt
    have hNodup := callTransferMust_nodup argRes.runtime argRes.ledger argRes.value
    have hSubStore := callTransferMust_subset_mustStore hABal hASync
    obtain ⟨hEnt, _, hSysEntWF, hEntSync, _⟩ := enterCall_fresh_ok wfA hDispA hASync hNodup hSubStore
    obtain ⟨calleeLive, hBodyChk, hBodyClosed⟩ := checkSymBody_ok_inv (wf.allPagesTyped entry.codeId calleeArt hArt)
    have hBodyArgM : ParamMatches calleeArt.contract.paramTy true (some argRes.value) :=
      ⟨argRes.value, rfl, hArtC.symm ▸ hATy, hAVal⟩
    have hOutB := ihBody hSysEntWF (by
        have hEq : ({ sys with runtime := argRes.runtime } : CallSystem).contractTable = sys.contractTable :=
          contractTable_of_frame hAFr
        exact hEq.symm ▸ hBodyChk)
      hBodyArgM (balanced_enter_callee hABal) hEntSync
    simp only [bind, Except.bind, hRes, hEnt, mapSwapFault]
    cases hEvB : evalCall fuel' _ calleeArt.contract.budget calleeArt.body (some argRes.value) argRes.ledger with
    | error f =>
      rw [hEvB] at hOutB; cases f with | outOfFuel => trivial | _ => exact False.elim hOutB
    | ok bodyRes =>
      rw [hEvB] at hOutB; obtain ⟨hBTy, hBVal, hBM, hBBal, hBAud, hBExt, hBWF, hBFr, hBSync⟩ := hOutB
      obtain ⟨hRetOk, hZero⟩ := hBM.closed_owns hBodyClosed
      obtain ⟨hFin, hDoneWF, hDoneFr, hDoneSync⟩ := finishCall_entered_ok hNodup hBWF hBSync hBFr
      simp only [hRetOk, hFin]
      exact ⟨hArtC ▸ hBTy, hBVal, hAM, balanced_leave_callee hBBal hZero,
        hAAud.append (auditSafe_of_subset hSub (hArtC ▸ hBAud)), hAExt.trans hBExt,
        hDoneWF, hAFr.trans hDoneFr, hDoneSync⟩

end SAL.Calls
