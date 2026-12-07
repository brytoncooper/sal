import SAL.Syntax

namespace SAL

/-- Structural node count of a source AST expression (every constructor counts as 1). -/
def Expr.size : Expr → Nat
  | .number _ _ | .bool _ | .unit | .read _ | .take _ | .newMust _ => 1
  | .consume resource => 1 + resource.size
  | .letIn rhs body => 1 + rhs.size + body.size
  | .ite condition yes no => 1 + condition.size + yes.size + no.size
  | .add _ left right => 1 + left.size + right.size
  | .secret inner => 1 + inner.size
  | .emit _ argument => 1 + argument.size
  | .budget _ body => 1 + body.size

/-- Structural node count of an erased AST expression (every constructor counts as 1). -/
def ErasedExpr.size : ErasedExpr → Nat
  | .number _ | .bool _ | .unit | .read _ => 1
  | .discard inner => 1 + inner.size
  | .letIn rhs body => 1 + rhs.size + body.size
  | .ite condition yes no => 1 + condition.size + yes.size + no.size
  | .add left right => 1 + left.size + right.size
  | .emit _ argument => 1 + argument.size

theorem Expr.size_pos (expr : Expr) : 1 ≤ expr.size := by
  cases expr <;> simp [Expr.size] <;> omega

theorem ErasedExpr.size_pos (erased : ErasedExpr) : 1 ≤ erased.size := by
  cases erased <;> simp [ErasedExpr.size] <;> omega

end SAL
