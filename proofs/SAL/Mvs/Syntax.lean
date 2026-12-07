import Std

namespace SAL.Mvs

abbrev Payload := List Int

inductive Scalar where
  | int (value : Int)
  | bool (value : Bool)
  deriving DecidableEq, Repr

inductive Ty where
  | int | bool | buffer | must
  deriving DecidableEq, Repr

def Scalar.type : Scalar → Ty
  | .int _ => .int
  | .bool _ => .bool

inductive Value where
  | scalar (value : Scalar)
  | buffer (payload : Payload)
  | must (payload : Payload)
  deriving DecidableEq, Repr

def Value.type : Value → Ty
  | .scalar value => value.type
  | .buffer _ => .buffer
  | .must _ => .must

inductive Literal where
  | scalar (value : Scalar)
  | buffer (payload : Payload)
  | must (payload : Payload)
  deriving Repr

def Literal.value : Literal → Value
  | .scalar value => .scalar value
  | .buffer payload => .buffer payload
  | .must payload => .must payload

inductive MvsFault where
  | aliasViolation | useAfterFree | doubleFree | unknownSlot | movedSlot
  | leakedAllocation | unconsumedMust | wrongType
  deriving DecidableEq, Repr

inductive Action where
  | read | edit (payload : Payload) | take
  deriving Repr

structure Arg where
  root : Nat
  action : Action
  deriving Repr

def Action.shared : Action → Bool
  | .read => true
  | _ => false

def Arg.compatible (left right : Arg) : Bool :=
  left.root != right.root || (left.action.shared && right.action.shared)

def exclusive : List Arg → Bool
  | [] => true
  | arg :: rest => rest.all (arg.compatible) && exclusive rest

inductive Init where
  | literal (value : Literal)
  | copy (root : Nat)
  | take (root : Nat)
  deriving Repr

/-- Roots are De Bruijn slots. An intrinsic call reads, edits, or takes its
    arguments. A take argument transfers its value to a consuming callee. -/
inductive Program where
  | done
  | bind (init : Init) (body : Program)
  | call (args : List Arg) (next : Program)
  | branch (condition : Nat) (yes no : Program)
  | ret (root : Nat)
  deriving Repr

abbrev Store (α : Type) := List (Option α)
abbrev Raises := Except MvsFault

/-- Focus on one lexical slot and retain its surrounding frame. -/
def splitSlot (slots : List α) (root : Nat) : Option (List α × α × List α) :=
  match slots, root with
  | [], _ => none
  | head :: tail, 0 => some ([], head, tail)
  | head :: tail, root + 1 =>
    (splitSlot tail root).map fun (before, cell, after) => (head :: before, cell, after)

structure Change (H α : Type) where
  heap : H
  replacement : Store α
  pushed : Store α

def atRoot (heap : H) (slots : Store α) (root : Nat)
    (step : H → Option α → Raises (Change H α)) : Raises (H × Store α) := do
  let some (before, cell, after) := splitSlot slots root | throw .unknownSlot
  let result ← step heap cell
  pure (result.heap, result.pushed ++ before ++ result.replacement ++ after)

inductive SlotOp where
  | copy | take | action (action : Action) | drop
  deriving Repr

end SAL.Mvs
