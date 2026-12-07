import SAL.Calls.Typing

namespace SAL.Calls

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

theorem check_add_inv {env : ContractEnv} {budget : Budget} {paramTy ty : Ty}
    {paramLive liveAfter : Bool} {kind : NumberKind} {lhs rhs : CallExpr}
    (h : checkCallExpr env budget paramTy paramLive (.add kind lhs rhs) = .ok (ty, liveAfter)) :
    ∃ live1, ty = kind.type ∧
      checkCallExpr env budget paramTy paramLive lhs = .ok (kind.type, live1) ∧
      checkCallExpr env budget paramTy live1 rhs = .ok (kind.type, liveAfter) := by
  unfold checkCallExpr at h; obtain ⟨⟨tyL, live1⟩, hL, hRest⟩ := except_bind_ok h
  by_cases hEqL : tyL ≠ kind.type
  · simp [hEqL] at hRest
  · have hTL : tyL = kind.type := Classical.not_not.mp hEqL; subst hTL
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hRest
    obtain ⟨⟨tyR, live2⟩, hR, hEnd⟩ := except_bind_ok hRest
    by_cases hEqR : tyR ≠ kind.type
    · simp [hEqR] at hEnd
    · have hTR : tyR = kind.type := Classical.not_not.mp hEqR; subst hTR
      simp only [not_true_eq_false, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hEnd
      exact ⟨live1, hEnd.1.symm, hL, hEnd.2 ▸ hR⟩

theorem check_ite_inv {env : ContractEnv} {budget : Budget} {paramTy ty : Ty}
    {paramLive liveAfter : Bool} {cond yes no : CallExpr}
    (h : checkCallExpr env budget paramTy paramLive (.ite cond yes no) = .ok (ty, liveAfter)) :
    ∃ live1, checkCallExpr env budget paramTy paramLive cond = .ok (.bool, live1) ∧
      checkCallExpr env budget paramTy live1 yes = .ok (ty, liveAfter) ∧
      checkCallExpr env budget paramTy live1 no = .ok (ty, liveAfter) := by
  unfold checkCallExpr at h; obtain ⟨⟨tyC, live1⟩, hC, hRest⟩ := except_bind_ok h
  by_cases hEqC : tyC ≠ .bool
  · simp [hEqC] at hRest
  · have hTC : tyC = .bool := Classical.not_not.mp hEqC; subst hTC
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hRest
    obtain ⟨⟨tyY, liveY⟩, hY, hRest2⟩ := except_bind_ok hRest
    obtain ⟨⟨tyN, liveN⟩, hN, hEnd⟩ := except_bind_ok hRest2
    by_cases hT : tyY ≠ tyN
    · simp [hT] at hEnd
    · have hTEq : tyY = tyN := Classical.not_not.mp hT; subst hTEq
      simp only [not_true_eq_false, ↓reduceIte] at hEnd
      by_cases hL : liveY ≠ liveN
      · simp [hL] at hEnd
      · have hLEq : liveY = liveN := Classical.not_not.mp hL; subst hLEq
        simp only [not_true_eq_false, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hEnd
        exact ⟨live1, hC, hEnd.1 ▸ hEnd.2 ▸ hY, hEnd.1 ▸ hEnd.2 ▸ hN⟩

theorem check_secret_inv {env : ContractEnv} {budget : Budget} {paramTy ty : Ty}
    {paramLive liveAfter : Bool} {inner : CallExpr}
    (h : checkCallExpr env budget paramTy paramLive (.secret inner) = .ok (ty, liveAfter)) :
    ∃ innerTy, ty = .secretTy innerTy ∧ innerTy.copyable = true ∧
      checkCallExpr env budget paramTy paramLive inner = .ok (innerTy, liveAfter) := by
  unfold checkCallExpr at h; obtain ⟨⟨innerTy, live1⟩, hIn, hRest⟩ := except_bind_ok h
  cases hC : innerTy.copyable with
  | false => simp [hC] at hRest
  | true =>
    simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hRest
    exact ⟨innerTy, hRest.1.symm, hC, hRest.2 ▸ hIn⟩

theorem check_consume_inv {env : ContractEnv} {budget : Budget} {paramTy ty : Ty}
    {paramLive liveAfter : Bool} {target : CallExpr}
    (h : checkCallExpr env budget paramTy paramLive (.consume target) = .ok (ty, liveAfter)) :
    ∃ name, ty = .unit ∧
      checkCallExpr env budget paramTy paramLive target = .ok (.mustTy name, liveAfter) := by
  unfold checkCallExpr at h; obtain ⟨⟨innerTy, live1⟩, hIn, hRest⟩ := except_bind_ok h
  cases innerTy with
  | mustTy name => simp only [Except.ok.injEq, Prod.mk.injEq] at hRest; exact ⟨name, hRest.1.symm, hRest.2 ▸ hIn⟩
  | i64 | bool | unit | unitTy _ _ | secretTy _ => cases hRest

theorem check_emit_inv {env : ContractEnv} {budget : Budget} {paramTy ty : Ty}
    {paramLive liveAfter : Bool} {eff : Effect} {arg : CallExpr}
    (h : checkCallExpr env budget paramTy paramLive (.emit eff arg) = .ok (ty, liveAfter)) :
    ∃ argTy, ty = .unit ∧ eff ∈ budget ∧ eff.accepts argTy = true ∧
      argTy.copyable = true ∧ (eff.isSink && argTy.secret) = false ∧
      checkCallExpr env budget paramTy paramLive arg = .ok (argTy, liveAfter) := by
  unfold checkCallExpr at h; obtain ⟨⟨argTy, live1⟩, hIn, hRest⟩ := except_bind_ok h
  by_cases hMem : eff ∈ budget
  · simp only [hMem, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRest
    cases hSink : (eff.isSink && argTy.secret) with
    | true => simp [hSink] at hRest
    | false =>
      simp only [hSink, Bool.false_eq_true, ↓reduceIte] at hRest
      cases hCopy : argTy.copyable with
      | false => simp [hCopy] at hRest
      | true =>
        simp only [hCopy, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hRest
        exact ⟨argTy, hRest.1.symm, hMem, by simp [Effect.accepts, hCopy, hSink], hCopy, hSink, hRest.2 ▸ hIn⟩
  · simp [hMem] at hRest

theorem check_callSym_inv {env : ContractEnv} {budget : Budget} {paramTy ty : Ty}
    {paramLive liveAfter : Bool} {callee : Sace.SymId} {arg : CallExpr}
    (h : checkCallExpr env budget paramTy paramLive (.callSym callee arg) = .ok (ty, liveAfter)) :
    ∃ calleeC, env callee = some calleeC ∧ ty = calleeC.retTy ∧
      Budget.Within calleeC.budget budget ∧
      checkCallExpr env budget paramTy paramLive arg = .ok (calleeC.paramTy, liveAfter) := by
  unfold checkCallExpr at h
  cases hEnv : env callee with
  | none => simp [hEnv] at h
  | some calleeC =>
    simp only [hEnv] at h; obtain ⟨⟨argTy, live1⟩, hArg, hRest⟩ := except_bind_ok h
    by_cases hEq : argTy ≠ calleeC.paramTy
    · simp [hEq] at hRest
    · have hAT : argTy = calleeC.paramTy := Classical.not_not.mp hEq; subst hAT
      simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hRest
      cases hSub : budgetSubset calleeC.budget budget with
      | false => simp [hSub] at hRest
      | true =>
        simp only [hSub, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hRest
        exact ⟨calleeC, rfl, hRest.1.symm, budgetSubset_within hSub, hRest.2 ▸ hArg⟩
end SAL.Calls
