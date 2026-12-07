import SAL.Check.Algorithm
import SAL.Check.GuardProofs
import SAL.SoundResult

namespace SAL

open Check in
theorem check_sound (accepted : check budget input expr = .ok (ty, output)) :
    HasType budget input expr ty output := by
  induction expr generalizing budget input ty output with
  | number =>
    cases accepted
    exact .number
  | bool =>
    cases accepted
    exact .bool
  | unit =>
    cases accepted
    exact .unit
  | newMust =>
    cases accepted
    exact .newMust
  | read =>
    simp only [check, bind_eq_ok, lookupType_ok, require_ok, exists_const, pure_except,
      Except.ok.injEq, Prod.mk.injEq] at accepted
    obtain ⟨_, found, copy, rfl, rfl⟩ := accepted
    exact .read found copy
  | take =>
    simp only [check, bind_eq_ok, lookupType_ok, requireMust_ok, pure_except,
      Except.ok.injEq, Prod.mk.injEq] at accepted
    obtain ⟨_, found, _, rfl, rfl, rfl⟩ := accepted
    exact .take found
  | consume _ ih =>
    simp only [check, bind_eq_ok, requireMust_ok, pure_except,
      Except.ok.injEq, Prod.mk.injEq] at accepted
    obtain ⟨⟨_, _⟩, checked, _, rfl, rfl, rfl⟩ := accepted
    exact .consume (ih checked)
  | letIn _ _ ihInit ihBody =>
    simp only [check, bind_eq_ok, closeScope_ok, pure_except,
      Except.ok.injEq, Prod.mk.injEq] at accepted
    obtain ⟨⟨_, _⟩, init, ⟨_, _⟩, body, _, ⟨_, rfl, leave⟩, rfl, rfl⟩ := accepted
    exact .letIn (ihInit init) (ihBody body) leave
  | ite _ _ _ ihCondition ihYes ihNo =>
    simp only [check, bind_eq_ok, require_ok, exists_const, pure_except,
      Except.ok.injEq, Prod.mk.injEq] at accepted
    obtain ⟨⟨_, _⟩, condition, rfl, ⟨_, _⟩, yes, ⟨_, _⟩, no, rfl, rfl, rfl, rfl⟩ := accepted
    exact .ite (ihCondition condition) (ihYes yes) (ihNo no)
  | add _ _ _ ihLeft ihRight =>
    simp only [check, bind_eq_ok, require_ok, exists_const, pure_except,
      Except.ok.injEq, Prod.mk.injEq] at accepted
    obtain ⟨⟨_, _⟩, left, rfl, ⟨_, _⟩, right, rfl, rfl, rfl⟩ := accepted
    exact .add (ihLeft left) (ihRight right)
  | secret _ ih =>
    simp only [check, bind_eq_ok, require_ok, exists_const, pure_except,
      Except.ok.injEq, Prod.mk.injEq] at accepted
    obtain ⟨⟨_, _⟩, checked, copy, rfl, rfl⟩ := accepted
    exact .secret (ih checked) copy
  | emit _ _ ih =>
    simp only [check, bind_eq_ok, requireEffect_ok, exists_const, pure_except, Except.ok.injEq,
      Prod.mk.injEq] at accepted
    obtain ⟨⟨_, _⟩, checked, ⟨allowed, safe⟩, rfl, rfl⟩ := accepted
    exact .emit (ih checked) allowed safe
  | budget _ _ ih =>
    simp only [check, require_then_ok, budgetWithin_true] at accepted
    exact .budget (ih accepted.2) accepted.1

end SAL
