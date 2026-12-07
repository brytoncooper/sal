import SAL.Check.Algorithm
import SAL.Complexity.Size
import SAL.Complexity.CheckOps

namespace SAL.Complexity

open SAL.Check

/-- Cost-instrumented twin of `SAL.check` that counts every AST node visited, even on early exits. -/
def checkCosted (budget : Budget) (input : Context) (expr : Expr) :
    Except CheckError (Ty × Context) × Nat :=
  match expr with
  | .number kind _ => (.ok (kind.type, input), 1)
  | .bool _ => (.ok (.bool, input), 1)
  | .unit => (.ok (.unit, input), 1)
  | .read slot => (do
      let ty ← lookupType input slot
      require (ty.copyable = true) (.notCopyable ty)
      pure (ty, input), 1)
  | .take slot => (do
      let ty ← lookupType input slot
      let name ← requireMust ty
      pure (.mustTy name, input.set slot none), 1)
  | .newMust name => (.ok (.mustTy name, input), 1)
  | .consume resource =>
      tick <| bindCost (checkCosted budget input resource) fun (ty, output) =>
        (do let _ ← requireMust ty; pure (.unit, output), 0)
  | .letIn rhs body =>
      tick <| bindCost (checkCosted budget input rhs) fun (bound, middle) =>
        bindCost (checkCosted budget (some bound :: middle) body) fun (ty, withLocal) =>
          (do let output ← closeScope withLocal; pure (ty, output), 0)
  | .ite condition yes no =>
      tick <| bindCost (checkCosted budget input condition) fun (testTy, middle) =>
        bindCost (require (testTy = .bool) (.typeMismatch .bool testTy), 0) fun () =>
          bindCost (checkCosted budget middle yes) fun (yesTy, yesOutput) =>
            bindCost (checkCosted budget middle no) fun (noTy, noOutput) =>
              (do
                require (yesTy = noTy) (.branchTypeMismatch yesTy noTy)
                require (yesOutput = noOutput) (.branchContextMismatch yesOutput noOutput)
                pure (yesTy, yesOutput), 0)
  | .add kind lhs rhs =>
      tick <| bindCost (checkCosted budget input lhs) fun (leftTy, middle) =>
        bindCost (require (leftTy = kind.type) (numberMismatch kind.type leftTy), 0) fun () =>
          bindCost (checkCosted budget middle rhs) fun (rightTy, output) =>
            (do
              require (rightTy = kind.type) (numberMismatch kind.type rightTy)
              pure (kind.type, output), 0)
  | .secret inner =>
      tick <| bindCost (checkCosted budget input inner) fun (ty, output) =>
        (do require (ty.copyable = true) (.notCopyable ty); pure (.secretTy ty, output), 0)
  | .emit effect argument =>
      tick <| bindCost (checkCosted budget input argument) fun (ty, output) =>
        (do requireEffect budget effect ty; pure (.unit, output), 0)
  | .budget allowed body =>
      tick <| bindCost
        (require (budgetWithin allowed budget = true) (.budgetExceedsCaller allowed budget), 0)
        fun () => checkCosted allowed input body

/-- Behavioral identity: `checkCosted` computes the exact same result as `SAL.check`. -/
theorem checkCosted_eq_check (budget : Budget) (input : Context) (expr : Expr) :
    (checkCosted budget input expr).1 = SAL.check budget input expr := by
  induction expr generalizing budget input with
  | number | bool | unit | read | take | newMust => rfl
  | consume _ ih => simp only [checkCosted, check, tick, bindCost_fst, ih]
  | letIn _ _ ih1 ih2 => simp only [checkCosted, check, tick, bindCost_fst, ih1, ih2]
  | ite _ _ _ ih1 ih2 ih3 => simp only [checkCosted, check, tick, bindCost_fst, ih1, ih2, ih3]
  | add _ _ _ ih1 ih2 => simp only [checkCosted, check, tick, bindCost_fst, ih1, ih2]
  | secret _ ih => simp only [checkCosted, check, tick, bindCost_fst, ih]
  | emit _ _ ih => simp only [checkCosted, check, tick, bindCost_fst, ih]
  | budget _ _ ih => simp only [checkCosted, check, tick, bindCost_fst, ih]

/-- Single-pass linearity: the checker visits every AST node at most once (even on errors). -/
theorem check_steps_linear (budget : Budget) (input : Context) (expr : Expr) :
    (checkCosted budget input expr).2 ≤ expr.size := by
  induction expr generalizing budget input with
  | number | bool | unit | read | take | newMust => simp [checkCosted, Expr.size]
  | consume r ih =>
      simp only [checkCosted, tick, Expr.size]
      refine Nat.le_trans (Nat.add_le_add_right (bindCost_snd_le (ih budget input) (n := 0) fun _ => Nat.le_refl 0) 1) (by omega)
  | letIn rhs body ih1 ih2 =>
      simp only [checkCosted, tick, Expr.size]
      refine Nat.le_trans (Nat.add_le_add_right (bindCost_snd_le (ih1 budget input) (n := body.size + 0)
        fun ⟨b, m⟩ => bindCost_snd_le (ih2 budget (some b :: m)) (n := 0) fun _ => Nat.le_refl 0) 1) (by omega)
  | ite c y n ih1 ih2 ih3 =>
      simp only [checkCosted, tick, Expr.size]
      refine Nat.le_trans (Nat.add_le_add_right (bindCost_snd_le (ih1 budget input) (n := 0 + (y.size + (n.size + 0)))
        fun ⟨_, m⟩ => bindCost_snd_le (m := 0) (Nat.le_refl 0) fun () =>
          bindCost_snd_le (ih2 budget m) (n := n.size + 0) fun _ =>
            bindCost_snd_le (ih3 budget m) (n := 0) fun _ => Nat.le_refl 0) 1) (by omega)
  | add _ l r ih1 ih2 =>
      simp only [checkCosted, tick, Expr.size]
      refine Nat.le_trans (Nat.add_le_add_right (bindCost_snd_le (ih1 budget input) (n := 0 + (r.size + 0))
        fun ⟨_, m⟩ => bindCost_snd_le (m := 0) (Nat.le_refl 0) fun () =>
          bindCost_snd_le (ih2 budget m) (n := 0) fun _ => Nat.le_refl 0) 1) (by omega)
  | secret inner ih =>
      simp only [checkCosted, tick, Expr.size]
      refine Nat.le_trans (Nat.add_le_add_right (bindCost_snd_le (ih budget input) (n := 0) fun _ => Nat.le_refl 0) 1) (by omega)
  | emit _ arg ih =>
      simp only [checkCosted, tick, Expr.size]
      refine Nat.le_trans (Nat.add_le_add_right (bindCost_snd_le (ih budget input) (n := 0) fun _ => Nat.le_refl 0) 1) (by omega)
  | budget allowed body ih =>
      simp only [checkCosted, tick, Expr.size]
      refine Nat.le_trans (Nat.add_le_add_right (bindCost_snd_le (m := 0) (Nat.le_refl 0) (n := body.size)
        fun () => ih allowed input) 1) (by omega)

end SAL.Complexity
