import SAL.Syntax

namespace SAL

abbrev Context := List (Option Ty)

/-- Input and output share the same lexical slots. Only take can clear a slot.
    Each conditional arm must establish the same output context. -/
inductive HasType : Budget → Context → Expr → Ty → Context → Prop where
  | number : HasType budget context (.number kind value) kind.type context
  | bool : HasType budget context (.bool value) .bool context
  | unit : HasType budget context .unit .unit context
  | read (found : context[slot]? = some (some ty)) (copy : ty.copyable = true) :
      HasType budget context (.read slot) ty context
  | take (found : context[slot]? = some (some (.mustTy name))) :
      HasType budget context (.take slot) (.mustTy name) (context.set slot none)
  | newMust : HasType budget context (.newMust name) (.mustTy name) context
  | consume (resource : HasType budget input expr (.mustTy name) output) :
      HasType budget input (.consume expr) .unit output
  | letIn (rhs : HasType budget input init ty middle)
      (body : HasType budget (some ty :: middle) expr result (slot :: output))
      (leave : slot.all Ty.copyable = true) :
      HasType budget input (.letIn init expr) result output
  | ite (condition : HasType budget input testExpr .bool middle)
      (yes : HasType budget middle left ty output)
      (no : HasType budget middle right ty output) :
      HasType budget input (.ite testExpr left right) ty output
  | add (left : HasType budget input lhs kind.type middle)
      (right : HasType budget middle rhs kind.type output) :
      HasType budget input (.add kind lhs rhs) kind.type output
  | secret (inner : HasType budget input expr ty output) (copy : ty.copyable = true) :
      HasType budget input (.secret expr) (.secretTy ty) output
  | emit (argument : HasType budget input expr ty output)
      (allowed : effect ∈ budget) (safe : effect.accepts ty = true) :
      HasType budget input (.emit effect expr) .unit output
  | budget (body : HasType allowed input expr ty output) (subset : Budget.Within allowed caller) :
      HasType caller input (.budget allowed expr) ty output

end SAL
