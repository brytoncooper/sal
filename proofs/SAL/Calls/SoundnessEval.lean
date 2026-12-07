import SAL.Calls.SoundnessCall

namespace SAL.Calls

private theorem evalCall_sound_at {codec : Unified.ContractCodec} (fuel : Nat)
    (ihCall : ∀ {fuel' : Nat}, fuel = fuel' + 1 →
      ∀ {s : CallSystem} {b : Budget} {pt t : Ty} {pl la : Bool} {e : CallExpr}
        {av : Option Value} {ld : Ledger} {fr : Nat → Nat},
      CallSystemWellFormed codec s →
      checkCallExpr s.contractTable b pt pl e = .ok (t, la) →
      ParamMatches pt pl av → ld.Balanced [av] fr → CallLedgerSync s.runtime ld →
      CallOutcomeOK s b pt t la fr ld (evalCall fuel' s b e av ld)) :
    ∀ {budget : Budget} {paramTy ty : Ty} {paramLive liveAfter : Bool}
      {expr : CallExpr} {sys : CallSystem} {argVal : Option Value} {ledger : Ledger}
      {frame : Nat → Nat},
    CallSystemWellFormed codec sys →
    checkCallExpr sys.contractTable budget paramTy paramLive expr = .ok (ty, liveAfter) →
    ParamMatches paramTy paramLive argVal →
    ledger.Balanced [argVal] frame →
    CallLedgerSync sys.runtime ledger →
    CallOutcomeOK sys budget paramTy ty liveAfter frame ledger
      (evalCall fuel sys budget expr argVal ledger) := by
  intro budget paramTy ty paramLive liveAfter expr
  induction expr generalizing ty paramLive liveAfter with
  | unit =>
    intro sys av ld fr wf hChk hM hB hSync
    simp only [checkCallExpr, Except.ok.injEq, Prod.mk.injEq] at hChk; rcases hChk with ⟨rfl, rfl⟩
    rw [evalCall]
    exact ⟨rfl, .inl rfl, hM, evalCall_copy_balanced hB rfl, by simp [AuditSafe], .refl ld,
      wf.runtimeWF, RuntimeFrameEq.refl sys.runtime, hSync⟩
  | bool b =>
    intro sys av ld fr wf hChk hM hB hSync
    simp only [checkCallExpr, Except.ok.injEq, Prod.mk.injEq] at hChk; rcases hChk with ⟨rfl, rfl⟩
    rw [evalCall]
    exact ⟨rfl, .inl rfl, hM, evalCall_copy_balanced hB rfl, by simp [AuditSafe], .refl ld,
      wf.runtimeWF, RuntimeFrameEq.refl sys.runtime, hSync⟩
  | number kind val =>
    intro sys av ld fr wf hChk hM hB hSync
    simp only [checkCallExpr, Except.ok.injEq, Prod.mk.injEq] at hChk; rcases hChk with ⟨rfl, rfl⟩
    rw [evalCall]
    exact ⟨rfl, .inl kind.copyable, hM, evalCall_copy_balanced hB kind.copyable,
      by simp [AuditSafe], .refl ld, wf.runtimeWF, RuntimeFrameEq.refl sys.runtime, hSync⟩
  | param =>
    intro sys av ld fr wf hChk hM hB hSync
    cases paramLive with
    | false => simp [checkCallExpr] at hChk
    | true =>
      obtain ⟨v, rfl, hTy, hVal⟩ := hM
      cases hC : paramTy.copyable with
      | true =>
        simp only [checkCallExpr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hC,
          Except.ok.injEq, Prod.mk.injEq] at hChk; rcases hChk with ⟨rfl, rfl⟩
        have hVC : v.type.copyable = true := hTy ▸ hC
        simp only [evalCall, hVC, ↓reduceIte]
        exact ⟨hTy, hVal, ⟨v, rfl, hTy, hVal⟩, evalCall_copy_balanced hB hVC,
          by simp [AuditSafe], .refl ld, wf.runtimeWF, RuntimeFrameEq.refl sys.runtime, hSync⟩
      | false =>
        simp only [checkCallExpr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hC,
          Except.ok.injEq, Prod.mk.injEq] at hChk; rcases hChk with ⟨rfl, rfl⟩
        have hVC : v.type.copyable = false := hTy ▸ hC
        simp only [evalCall, hVC, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hTy, hVal, rfl, evalCall_param_balanced hB, by simp [AuditSafe], .refl ld,
          wf.runtimeWF, RuntimeFrameEq.refl sys.runtime, hSync⟩
  | newMust name =>
    intro sys av ld fr wf hChk hM hB hSync
    simp only [checkCallExpr, Except.ok.injEq, Prod.mk.injEq] at hChk; rcases hChk with ⟨rfl, rfl⟩
    obtain ⟨hWF', hFr', hSync'⟩ := allocMustInRuntime_preserves wf.runtimeWF hB hSync
    rw [evalCall]
    exact ⟨rfl, .inr ⟨name, ld.next, rfl⟩, hM, ld.allocate_balanced hB,
      by simp [AuditSafe], ⟨Nat.le_succ _, [], rfl⟩, hWF', hFr', hSync'⟩
  | consume target ihT =>
    intro sys av ld fr wf hChk hM hB hSync
    exact sound_consume hChk (fun h => ihT wf h hM hB hSync)
  | add kind lhs rhs ihL ihR =>
    intro sys av ld fr wf hChk hM hB hSync
    exact sound_add wf hChk (fun h => ihL wf h hM hB hSync) (fun wf' h m b s => ihR wf' h m b s)
  | ite cond yes no ihC ihY ihN =>
    intro sys av ld fr wf hChk hM hB hSync
    exact sound_ite wf hChk (fun h => ihC wf h hM hB hSync)
      (fun wf' h m b s => ihY wf' h m b s) (fun wf' h m b s => ihN wf' h m b s)
  | secret inner ih =>
    intro sys av ld fr wf hChk hM hB hSync
    exact sound_secret hChk (fun h => ih wf h hM hB hSync)
  | emit eff arg ih =>
    intro sys av ld fr wf hChk hM hB hSync
    exact sound_emit hChk (fun h => ih wf h hM hB hSync)
  | callSym callee arg ihA =>
    intro sys av ld fr wf hChk hM hB hSync
    cases hF : fuel with
    | zero => rw [evalCall]; trivial
    | succ fuel' => exact sound_callSym wf hChk (fun h => hF ▸ ihA wf h hM hB hSync) (ihCall hF)

/-- Core inductive soundness for `evalCall` over arbitrary call depth `fuel`. -/
theorem evalCall_sound {codec : Unified.ContractCodec} :
    (fuel : Nat) →
    ∀ {sys : CallSystem} {budget : Budget} {paramTy ty : Ty} {paramLive liveAfter : Bool}
      {expr : CallExpr} {argVal : Option Value} {ledger : Ledger} {frame : Nat → Nat},
    CallSystemWellFormed codec sys →
    checkCallExpr sys.contractTable budget paramTy paramLive expr = .ok (ty, liveAfter) →
    ParamMatches paramTy paramLive argVal →
    ledger.Balanced [argVal] frame →
    CallLedgerSync sys.runtime ledger →
    CallOutcomeOK sys budget paramTy ty liveAfter frame ledger
      (evalCall fuel sys budget expr argVal ledger)
  | 0 => evalCall_sound_at 0 (fun h => nomatch h)
  | fuel' + 1 => evalCall_sound_at (fuel' + 1) (fun {_} h => by cases h; exact evalCall_sound fuel')

end SAL.Calls
