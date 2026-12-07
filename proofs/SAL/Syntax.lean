import Std

namespace SAL

inductive Ty where
  | i64 | bool | unit
  | unitTy (name : String) (base : Ty)
  | mustTy (name : String)
  | secretTy (inner : Ty)
  deriving DecidableEq, Repr

/-- Only copyable values may be read, wrapped as Secret, or sent to a host. -/
def Ty.copyable : Ty → Bool
  | .mustTy _ => false
  | .secretTy inner | .unitTy _ inner => inner.copyable
  | _ => true

def Ty.secret : Ty → Bool
  | .secretTy _ => true
  | .unitTy _ inner => inner.secret
  | _ => false

inductive Effect where
  | alloc | io | log | net | hw | ffi
  deriving DecidableEq, Repr

def Effect.isSink : Effect → Bool
  | .log | .net | .io | .ffi | .hw => true
  | .alloc => false

def Effect.accepts (effect : Effect) (ty : Ty) : Bool :=
  ty.copyable && !(effect.isSink && ty.secret)

abbrev Budget := List Effect

def Budget.Within (actual declared : Budget) : Prop :=
  ∀ effect ∈ actual, effect ∈ declared

inductive NumberKind where
  | plain
  | nominal (name : String)
  deriving DecidableEq, Repr

def NumberKind.type : NumberKind → Ty
  | .plain => .i64
  | .nominal name => .unitTy name .i64

/-- De Bruijn slots stay at a fixed index after a move. A let introduces slot zero.
    New obligations are logical stack values. Explicit host actions account for heap allocation. -/
inductive Expr where
  | number (kind : NumberKind) (value : Int64)
  | bool (value : Bool)
  | unit
  | read (slot : Nat)
  | take (slot : Nat)
  | newMust (name : String)
  | consume (resource : Expr)
  | letIn (rhs body : Expr)
  | ite (condition yes no : Expr)
  | add (kind : NumberKind) (left right : Expr)
  | secret (inner : Expr)
  | emit (effect : Effect) (argument : Expr)
  | budget (allowed : Budget) (body : Expr)
  deriving Repr

inductive ErasedExpr where
  | number (value : Int64)
  | bool (value : Bool)
  | unit
  | read (slot : Nat)
  | discard (inner : ErasedExpr)
  | letIn (rhs body : ErasedExpr)
  | ite (condition yes no : ErasedExpr)
  | add (left right : ErasedExpr)
  | emit (effect : Effect) (argument : ErasedExpr)
  deriving Repr

def erase : Expr → ErasedExpr
  | .number _ value => .number value
  | .bool value => .bool value
  | .unit | .newMust _ | .take _ => .unit
  | .read slot => .read slot
  | .consume resource => .discard (erase resource)
  | .letIn rhs body => .letIn (erase rhs) (erase body)
  | .ite condition yes no => .ite (erase condition) (erase yes) (erase no)
  | .add _ left right => .add (erase left) (erase right)
  | .secret inner => erase inner
  | .emit effect argument => .emit effect (erase argument)
  | .budget _ body => erase body

end SAL
