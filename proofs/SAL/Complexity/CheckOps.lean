import SAL.Check.Guards

namespace SAL.Complexity

/-- Count one AST node visit on top of a costed checker action. -/
def tick {α : Type} (action : Except CheckError α × Nat) : Except CheckError α × Nat :=
  (action.1, action.2 + 1)

/-- Sequence two costed checker actions, stopping immediately on error without visiting more nodes. -/
def bindCost {α β : Type} (first : Except CheckError α × Nat)
    (next : α → Except CheckError β × Nat) : Except CheckError β × Nat :=
  match first with
  | (.error err, cost) => (.error err, cost)
  | (.ok value, cost) =>
      let second := next value
      (second.1, cost + second.2)

theorem bindCost_fst {α β : Type} (first : Except CheckError α × Nat)
    (next : α → Except CheckError β × Nat) :
    (bindCost first next).1 = (first.1 >>= fun value => (next value).1) := by
  rcases first with ⟨res, cost⟩
  cases res <;> rfl

theorem bindCost_snd_le {α β : Type} {m n : Nat}
    {first : Except CheckError α × Nat} {next : α → Except CheckError β × Nat}
    (hFirst : first.2 ≤ m) (hNext : ∀ value, (next value).2 ≤ n) :
    (bindCost first next).2 ≤ m + n := by
  rcases first with ⟨res, cost⟩
  cases res with
  | error _ => simp only [bindCost] at *; omega
  | ok value => have := hNext value; simp only [bindCost] at *; omega

end SAL.Complexity
