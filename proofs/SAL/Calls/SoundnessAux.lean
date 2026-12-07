import SAL.Calls.FinishLemmas

namespace SAL.Calls

def ParamMatches (paramTy : Ty) (paramLive : Bool) (argVal : Option Value) : Prop :=
  match paramLive with
  | true => ∃ v, argVal = some v ∧ v.type = paramTy ∧ v.Valid
  | false => argVal = none

theorem ParamMatches.closed_owns {paramTy : Ty} {live : Bool} {argVal : Option Value}
    (hMatch : ParamMatches paramTy live argVal) (hClosed : (!paramTy.copyable && live) = false) :
    checkParamReturned argVal = .ok () ∧ ∀ id, Store.owns id [argVal] = 0 := by
  cases live with
  | false => subst hMatch; exact ⟨rfl, fun _ => rfl⟩
  | true =>
    obtain ⟨v, rfl, hTy, _⟩ := hMatch
    have hCopy : paramTy.copyable = true := by
      cases hC : paramTy.copyable with
      | true => rfl
      | false => simp [hC] at hClosed
    have hVCopy : v.type.copyable = true := hTy ▸ hCopy
    exact ⟨by simp [checkParamReturned, hVCopy], fun id => by simp [Store.owns, v.owns_eq_zero hVCopy]⟩

theorem balanced_enter_callee {ledger : Ledger} {argAfter : Option Value} {argVal : Value}
    {frame : Nat → Nat} (hBal : ledger.Balanced [argAfter] (hold frame argVal)) :
    ledger.Balanced [some argVal] (fun id => frame id + Store.owns id [argAfter]) := by
  intro id; have h := hBal id
  simp only [hold, Store.owns, Option.map_some, Option.getD_some, Nat.add_zero] at h ⊢; omega

theorem balanced_leave_callee {ledger : Ledger} {bodyArgAfter argAfter : Option Value}
    {retVal : Value} {frame : Nat → Nat}
    (hBal : ledger.Balanced [bodyArgAfter] (hold (fun id => frame id + Store.owns id [argAfter]) retVal))
    (hZero : ∀ id, Store.owns id [bodyArgAfter] = 0) :
    ledger.Balanced [argAfter] (hold frame retVal) := by
  intro id; have h := hBal id; have hz := hZero id
  simp only [hold, hz, Nat.zero_add] at h ⊢; omega

theorem checkSymBody_ok_inv {env : ContractEnv} {c : SymContract} {body : CallExpr}
    (hOk : checkSymBody env c body = .ok ()) :
    ∃ liveAfter, checkCallExpr env c.budget c.paramTy true body = .ok (c.retTy, liveAfter) ∧
      (!c.paramTy.copyable && liveAfter) = false := by
  unfold checkSymBody at hOk
  cases hChk : checkCallExpr env c.budget c.paramTy true body with
  | error e => simp [hChk, bind, Except.bind] at hOk
  | ok p =>
    rcases p with ⟨ty, liveAfter⟩; simp only [hChk, bind, Except.bind] at hOk
    by_cases hTy : ty ≠ c.retTy
    · simp [hTy] at hOk
    · have hEq : ty = c.retTy := Classical.not_not.mp hTy; subst hEq
      simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hOk
      cases hLin : (!c.paramTy.copyable && liveAfter) with
      | true => simp [hLin] at hOk
      | false => exact ⟨liveAfter, rfl, hLin⟩

theorem contractTable_of_frame {sys : CallSystem} {rt : HotSwap.RuntimeState}
    (hFrame : RuntimeFrameEq sys.runtime rt) :
    ({ sys with runtime := rt } : CallSystem).contractTable = sys.contractTable := by
  funext id; simp [CallSystem.contractTable, hFrame.dispatch]

/-- Compositional evaluation guarantee: never produces a safety fault; `.ok` preserves every
    typing, budget, `Secret`, linear `must`, `HotSwap.WellFormed`, and `CallLedgerSync` invariant. -/
def CallOutcomeOK (sys : CallSystem) (budget : Budget) (paramTy ty : Ty) (liveAfter : Bool)
    (frame : Nat → Nat) (ledger : Ledger) : Except CallFault CallResult → Prop
  | .error .outOfFuel => True
  | .error _ => False
  | .ok res =>
      res.value.type = ty ∧ res.value.Valid ∧ ParamMatches paramTy liveAfter res.argAfter ∧
      res.ledger.Balanced [res.argAfter] (hold frame res.value) ∧ AuditSafe budget res.audit ∧
      ledger.Extends res.ledger ∧ HotSwap.WellFormed res.runtime ∧
      RuntimeFrameEq sys.runtime res.runtime ∧ CallLedgerSync res.runtime res.ledger

theorem auditSafe_of_subset {sub sup : Budget} {audit : List Observation}
    (hSub : Budget.Within sub sup) (hSafe : AuditSafe sub audit) : AuditSafe sup audit :=
  fun entry hMem => ⟨hSub _ (hSafe entry hMem).1, (hSafe entry hMem).2⟩

theorem auditSafe_trace_and_sinks {budget : Budget} {audit : List Observation}
    (hAud : AuditSafe budget audit) :
    (∀ ev ∈ audit.map Observation.event, ev.effect ∈ budget) ∧
    (∀ e ∈ audit, e.effect.isSink = true → e.argument.type.secret = false) := by
  refine ⟨fun ev hMem => ?_, fun e hIn hSink => ?_⟩
  · obtain ⟨entry, hIn, rfl⟩ := List.mem_map.mp hMem; exact (hAud entry hIn).1
  · have hAcc := (hAud e hIn).2
    cases hSec : e.argument.type.secret with
    | false => rfl
    | true => simp [Effect.accepts, hSink, hSec] at hAcc

theorem evalCall_param_balanced {ledger : Ledger} {v : Value} {frame : Nat → Nat}
    (hBal : ledger.Balanced [some v] frame) : ledger.Balanced [none] (hold frame v) := by
  intro id; have h := hBal id
  simp only [Store.owns, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
    Nat.add_zero, Nat.zero_add, hold] at h ⊢; omega

theorem evalCall_copy_balanced {ledger : Ledger} {argVal : Option Value} {v : Value}
    {frame : Nat → Nat} (hBal : ledger.Balanced [argVal] frame) (hCopy : v.type.copyable = true) :
    ledger.Balanced [argVal] (hold frame v) := by rwa [hold_copy hCopy]

theorem total_conservation_of_balanced {ledger after : Ledger} {argVal argAfter : Option Value}
    {retVal : Value} {consumed : List Nat}
    (hBefore : ledger.Balanced [argVal] (fun _ => 0))
    (hAfter : after.Balanced [argAfter] (hold (fun _ => 0) retVal))
    (hNext : ledger.next ≤ after.next) (hSpent : after.spent = consumed ++ ledger.spent) (id : Nat) :
    consumed.count id + retVal.owns id + Store.owns id [argAfter] =
      if id < ledger.next then Store.owns id [argVal] else if id < after.next then 1 else 0 := by
  have hb := hBefore id; have ha := hAfter id
  simp only [hold, hSpent, List.count_append, Nat.zero_add, Nat.add_zero] at hb ha
  by_cases hOld : id < ledger.next
  · have hNew : id < after.next := Nat.lt_of_lt_of_le hOld hNext
    simp only [hOld, hNew, ↓reduceIte] at hb ha ⊢; omega
  · by_cases hNew : id < after.next
    · simp only [hOld, hNew, ↓reduceIte] at hb ha ⊢; omega
    · simp only [hOld, hNew, ↓reduceIte] at hb ha ⊢; omega

end SAL.Calls
