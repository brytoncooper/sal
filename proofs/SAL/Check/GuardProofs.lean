import SAL.Check.Guards

namespace SAL.Check

theorem bind_eq_ok {action : Except ε α} {next : α → Except ε β} :
    (action >>= next) = .ok result ↔ ∃ value, action = .ok value ∧ next value = .ok result := by
  cases action <;> simp [Bind.bind, Except.bind]

theorem require_then_ok {condition : Prop} [Decidable condition] {failure : CheckError}
    {next : Unit → Except CheckError α} :
    (require condition failure >>= next) = .ok result ↔ condition ∧ next () = .ok result := by
  by_cases h : condition <;> simp [require, h, Bind.bind, Except.bind]

theorem require_ok {condition : Prop} [Decidable condition] {failure : CheckError} :
    require condition failure = .ok unit ↔ condition := by
  cases unit
  by_cases h : condition <;> simp [require, h]

theorem lookupType_ok :
    lookupType context slot = .ok ty ↔ context[slot]? = some (some ty) := by
  unfold lookupType
  cases context[slot]? with
  | none => simp
  | some entry => cases entry <;> simp

theorem requireMust_ok : requireMust ty = .ok name ↔ ty = .mustTy name := by
  cases ty <;> simp [requireMust]

theorem closeScope_ok :
    closeScope withLocal = .ok output ↔ ∃ slot, withLocal = slot :: output ∧ slot.all Ty.copyable = true := by
  cases withLocal with
  | nil => simp [closeScope]
  | cons head tail =>
    simp only [closeScope, require_then_ok, Pure.pure, Except.pure, Except.ok.injEq,
      List.cons.injEq]
    exact ⟨fun ⟨copy, same⟩ => ⟨head, ⟨rfl, same⟩, copy⟩,
      fun ⟨_, ⟨headEq, tailEq⟩, copy⟩ => ⟨headEq.symm ▸ copy, tailEq⟩⟩

theorem requireEffect_ok :
    requireEffect budget effect ty = .ok unit ↔ effect ∈ budget ∧ effect.accepts ty = true := by
  simp only [requireEffect, require_then_ok, require_ok, Effect.accepts, Bool.and_eq_true,
    Bool.not_eq_true']
  exact and_congr_right fun _ => and_comm

theorem budgetWithin_true :
    budgetWithin requested caller = true ↔ Budget.Within requested caller := by
  simp [budgetWithin, Budget.Within, List.all_eq_true]

end SAL.Check
