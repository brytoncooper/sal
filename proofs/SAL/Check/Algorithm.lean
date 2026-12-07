import SAL.Check.Guards

namespace SAL

open Check in
/-- Infer the result type and remaining lexical slots, checking both arms of a conditional. -/
def check (budget : Budget) (input : Context) (expr : Expr) :
    Except CheckError (Ty × Context) :=
  match expr with
  | .number kind _ => .ok (kind.type, input)
  | .bool _ => .ok (.bool, input)
  | .unit => .ok (.unit, input)
  | .read slot => do
      let ty ← lookupType input slot
      require (ty.copyable = true) (.notCopyable ty)
      pure (ty, input)
  | .take slot => do
      let ty ← lookupType input slot
      let name ← requireMust ty
      pure (.mustTy name, input.set slot none)
  | .newMust name => .ok (.mustTy name, input)
  | .consume resource => do
      let (ty, output) ← check budget input resource
      let _ ← requireMust ty
      pure (.unit, output)
  | .letIn rhs body => do
      let (bound, middle) ← check budget input rhs
      let (ty, withLocal) ← check budget (some bound :: middle) body
      let output ← closeScope withLocal
      pure (ty, output)
  | .ite condition yes no => do
      let (testTy, middle) ← check budget input condition
      require (testTy = .bool) (.typeMismatch .bool testTy)
      let (yesTy, yesOutput) ← check budget middle yes
      let (noTy, noOutput) ← check budget middle no
      require (yesTy = noTy) (.branchTypeMismatch yesTy noTy)
      require (yesOutput = noOutput) (.branchContextMismatch yesOutput noOutput)
      pure (yesTy, yesOutput)
  | .add kind lhs rhs => do
      let (leftTy, middle) ← check budget input lhs
      require (leftTy = kind.type) (numberMismatch kind.type leftTy)
      let (rightTy, output) ← check budget middle rhs
      require (rightTy = kind.type) (numberMismatch kind.type rightTy)
      pure (kind.type, output)
  | .secret inner => do
      let (ty, output) ← check budget input inner
      require (ty.copyable = true) (.notCopyable ty)
      pure (.secretTy ty, output)
  | .emit effect argument => do
      let (ty, output) ← check budget input argument
      requireEffect budget effect ty
      pure (.unit, output)
  | .budget allowed body => do
      require (budgetWithin allowed budget = true) (.budgetExceedsCaller allowed budget)
      check allowed input body

/-- Erase a source expression only after it passes the checker. -/
def compileChecked (budget : Budget) (input : Context) (expr : Expr) :
    Except CheckError (Ty × Context × ErasedExpr) := do
  let (ty, output) ← check budget input expr
  pure (ty, output, erase expr)

open Check in
/-- Check and erase a closed top-level expression, enforcing that no obligations
    remain in scope or in the returned value. -/
def compileClosed (budget : Budget) (expr : Expr) :
    Except CheckError (Ty × ErasedExpr) := do
  let (ty, output, erased) ← compileChecked budget [] expr
  require (output = []) .unconsumedMust
  require (ty.copyable = true) .unconsumedMust
  pure (ty, erased)

end SAL
