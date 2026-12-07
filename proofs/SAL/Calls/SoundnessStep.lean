import SAL.Calls.TypingInv
import SAL.Calls.SoundnessAux

namespace SAL.Calls

theorem sound_add {codec : Unified.ContractCodec} {fuel : Nat} {sys : CallSystem}
    (wf : CallSystemWellFormed codec sys) {budget : Budget} {paramTy ty : Ty}
    {paramLive liveAfter : Bool} {kind : NumberKind} {lhs rhs : CallExpr}
    {argVal : Option Value} {ledger : Ledger} {frame : Nat → Nat}
    (hChk : checkCallExpr sys.contractTable budget paramTy paramLive (.add kind lhs rhs) =
      .ok (ty, liveAfter))
    (ihL : ∀ {t l}, checkCallExpr sys.contractTable budget paramTy paramLive lhs = .ok (t, l) →
      CallOutcomeOK sys budget paramTy t l frame ledger (evalCall fuel sys budget lhs argVal ledger))
    (ihR : ∀ {s : CallSystem} {l1 t l2 av ld},
      CallSystemWellFormed codec s →
      checkCallExpr s.contractTable budget paramTy l1 rhs = .ok (t, l2) →
      ParamMatches paramTy l1 av → ld.Balanced [av] frame → CallLedgerSync s.runtime ld →
      CallOutcomeOK s budget paramTy t l2 frame ld (evalCall fuel s budget rhs av ld)) :
    CallOutcomeOK sys budget paramTy ty liveAfter frame ledger
      (evalCall fuel sys budget (.add kind lhs rhs) argVal ledger) := by
  obtain ⟨live1, rfl, hL, hR⟩ := check_add_inv hChk
  have hOutL := ihL hL; rw [evalCall]
  cases hEvL : evalCall fuel sys budget lhs argVal ledger with
  | error f =>
    rw [hEvL] at hOutL; cases f with | outOfFuel => trivial | _ => exact False.elim hOutL
  | ok r1 =>
    rw [hEvL] at hOutL; obtain ⟨hV1, _, hM1, hB1, hA1, hE1, hWF1, hFr1, hSync1⟩ := hOutL
    obtain ⟨a, hNum1⟩ := Value.number_of_type hV1
    have hB1' : r1.ledger.Balanced [r1.argAfter] frame := by rwa [hold_copy (hV1 ▸ kind.copyable)] at hB1
    have wf1 := wf.withRuntime hWF1 hFr1.dispatch hFr1.codePages
    have hOutR := ihR wf1 (contractTable_of_frame hFr1 ▸ hR) hM1 hB1' hSync1
    simp only [bind, Except.bind, hNum1, readCallNumber, ↓reduceIte]
    cases hEvR : evalCall fuel { sys with runtime := r1.runtime } budget rhs r1.argAfter r1.ledger with
    | error f =>
      rw [hEvR] at hOutR; cases f with | outOfFuel => trivial | _ => exact False.elim hOutR
    | ok r2 =>
      rw [hEvR] at hOutR; obtain ⟨hV2, _, hM2, hB2, hA2, hE2, hWF2, hFr2, hSync2⟩ := hOutR
      obtain ⟨b, hNum2⟩ := Value.number_of_type hV2
      have hB2' : r2.ledger.Balanced [r2.argAfter] frame := by rwa [hold_copy (hV2 ▸ kind.copyable)] at hB2
      simp only [hNum2, ↓reduceIte, CallOutcomeOK, CallResult.prepend]
      exact ⟨rfl, .inl kind.copyable, hM2, evalCall_copy_balanced hB2' kind.copyable,
        hA1.append hA2, hE1.trans hE2, hWF2, hFr1.trans hFr2, hSync2⟩

theorem sound_ite {codec : Unified.ContractCodec} {fuel : Nat} {sys : CallSystem}
    (wf : CallSystemWellFormed codec sys) {budget : Budget} {paramTy ty : Ty}
    {paramLive liveAfter : Bool} {cond yes no : CallExpr}
    {argVal : Option Value} {ledger : Ledger} {frame : Nat → Nat}
    (hChk : checkCallExpr sys.contractTable budget paramTy paramLive (.ite cond yes no) =
      .ok (ty, liveAfter))
    (ihC : ∀ {t l}, checkCallExpr sys.contractTable budget paramTy paramLive cond = .ok (t, l) →
      CallOutcomeOK sys budget paramTy t l frame ledger (evalCall fuel sys budget cond argVal ledger))
    (ihY : ∀ {s : CallSystem} {l1 t l2 av ld},
      CallSystemWellFormed codec s →
      checkCallExpr s.contractTable budget paramTy l1 yes = .ok (t, l2) →
      ParamMatches paramTy l1 av → ld.Balanced [av] frame → CallLedgerSync s.runtime ld →
      CallOutcomeOK s budget paramTy t l2 frame ld (evalCall fuel s budget yes av ld))
    (ihN : ∀ {s : CallSystem} {l1 t l2 av ld},
      CallSystemWellFormed codec s →
      checkCallExpr s.contractTable budget paramTy l1 no = .ok (t, l2) →
      ParamMatches paramTy l1 av → ld.Balanced [av] frame → CallLedgerSync s.runtime ld →
      CallOutcomeOK s budget paramTy t l2 frame ld (evalCall fuel s budget no av ld)) :
    CallOutcomeOK sys budget paramTy ty liveAfter frame ledger
      (evalCall fuel sys budget (.ite cond yes no) argVal ledger) := by
  obtain ⟨live1, hC, hY, hN⟩ := check_ite_inv hChk
  have hOutC := ihC hC; rw [evalCall]
  cases hEvC : evalCall fuel sys budget cond argVal ledger with
  | error f =>
    rw [hEvC] at hOutC; cases f with | outOfFuel => trivial | _ => exact False.elim hOutC
  | ok rC =>
    rw [hEvC] at hOutC; obtain ⟨hVC, _, hMC, hBC, hAC, hEC, hWFC, hFrC, hSyncC⟩ := hOutC
    obtain ⟨bit, hBool⟩ := Value.bool_of_type hVC
    have hBC' : rC.ledger.Balanced [rC.argAfter] frame := by rwa [hold_copy (hVC ▸ rfl)] at hBC
    have wfC := wf.withRuntime hWFC hFrC.dispatch hFrC.codePages
    simp only [bind, Except.bind, hBool]
    cases bit with
    | true =>
      have hOut := ihY wfC (contractTable_of_frame hFrC ▸ hY) hMC hBC' hSyncC
      cases hEv : evalCall fuel { sys with runtime := rC.runtime } budget yes rC.argAfter rC.ledger with
      | error f =>
        rw [hEv] at hOut; cases f with | outOfFuel => trivial | _ => exact False.elim hOut
      | ok r =>
        rw [hEv] at hOut; obtain ⟨hV, hVal, hM, hB, hA, hE, hWF, hFr, hSync⟩ := hOut
        exact ⟨hV, hVal, hM, hB, hAC.append hA, hEC.trans hE, hWF, hFrC.trans hFr, hSync⟩
    | false =>
      have hOut := ihN wfC (contractTable_of_frame hFrC ▸ hN) hMC hBC' hSyncC
      cases hEv : evalCall fuel { sys with runtime := rC.runtime } budget no rC.argAfter rC.ledger with
      | error f =>
        rw [hEv] at hOut; cases f with | outOfFuel => trivial | _ => exact False.elim hOut
      | ok r =>
        rw [hEv] at hOut; obtain ⟨hV, hVal, hM, hB, hA, hE, hWF, hFr, hSync⟩ := hOut
        exact ⟨hV, hVal, hM, hB, hAC.append hA, hEC.trans hE, hWF, hFrC.trans hFr, hSync⟩

theorem sound_secret {fuel : Nat} {sys : CallSystem} {budget : Budget} {paramTy ty : Ty}
    {paramLive liveAfter : Bool} {inner : CallExpr}
    {argVal : Option Value} {ledger : Ledger} {frame : Nat → Nat}
    (hChk : checkCallExpr sys.contractTable budget paramTy paramLive (.secret inner) = .ok (ty, liveAfter))
    (ih : ∀ {t l}, checkCallExpr sys.contractTable budget paramTy paramLive inner = .ok (t, l) →
      CallOutcomeOK sys budget paramTy t l frame ledger (evalCall fuel sys budget inner argVal ledger)) :
    CallOutcomeOK sys budget paramTy ty liveAfter frame ledger
      (evalCall fuel sys budget (.secret inner) argVal ledger) := by
  obtain ⟨innerTy, rfl, hCopy, hIn⟩ := check_secret_inv hChk
  have hOut := ih hIn; rw [evalCall]
  cases hEv : evalCall fuel sys budget inner argVal ledger with
  | error f => rw [hEv] at hOut; cases f with | outOfFuel => trivial | _ => exact False.elim hOut
  | ok res =>
    rw [hEv] at hOut; obtain ⟨hV, _, hM', hB', hAud, hExt, hRtWF, hFr, hSync⟩ := hOut
    have hVC : res.value.type.copyable = true := hV ▸ hCopy
    simp only [bind, Except.bind, hVC, ↓reduceIte, CallOutcomeOK]
    exact ⟨congrArg Ty.secretTy hV, .inl hVC, hM', hB', hAud, hExt, hRtWF, hFr, hSync⟩

end SAL.Calls
