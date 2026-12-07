import SAL.Mvs.Eval

namespace SAL.Mvs

abbrev Context := Store Ty
abbrev Post := Bool → Context → Prop

def typeSlot (op : SlotOp) (cell : Option Ty) : Option (Context × Context) :=
  match cell with
  | none => match op with
    | .drop => some ([], [])
    | _ => none
  | some ty => match op with
    | .drop => if ty = .must then none else some ([], [])
    | .take => some ([none], [cell])
    | .copy => if ty = .must then none else some ([cell], [cell])
    | .action .read => some ([cell], [])
    | .action (.edit _) => if ty = .buffer then some ([cell], []) else none
    | .action .take => some ([none], [])

def typeAt (op : SlotOp) (root : Nat) (context : Context) : Option Context := do
  let (before, cell, after) ← splitSlot context root
  let (replacement, pushed) ← typeSlot op cell
  pure (pushed ++ before ++ replacement ++ after)

def typeInit (initial : Init) (context : Context) : Option Context :=
  match initial with
  | .literal value => some (some value.value.type :: context)
  | .copy root => typeAt .copy root context
  | .take root => typeAt .take root context

def typeArgs : List Arg → Context → Option Context
  | [], context => some context
  | arg :: rest, context => do
    let updated ← typeAt (.action arg.action) arg.root context
    typeArgs rest updated

/-- Typing checks both branches and carries a separate postcondition for
    fallthrough and early return. All checks use only types and slot effects. -/
def WellTyped (context : Context) (program : Program) (post : Post) : Prop :=
  match program with
  | .done => post false context
  | .bind initial body =>
    ∃ entered, typeInit initial context = some entered ∧
      WellTyped entered body (fun returned exited =>
        ∃ remaining, typeAt .drop (cleanupRoot returned) exited = some remaining ∧
          post returned remaining)
  | .call args next =>
    exclusive args = true ∧ ∃ updated, typeArgs args context = some updated ∧
      WellTyped updated next post
  | .branch root yes no =>
    context[root]? = some (some .bool) ∧
      WellTyped context yes post ∧ WellTyped context no post
  | .ret root => ∃ updated, typeAt .take root context = some updated ∧ post true updated

/-- An owning result can leave an open scope. A closed scope has transferred
    no heap obligation to its caller. -/
def ClosedPost : Post
  | false, context => context = []
  | true, context => context = [some .int] ∨ context = [some .bool]

end SAL.Mvs
