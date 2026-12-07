import Std

namespace SAL.Choice

inductive Ty where
  | unit | nat | bool | choice (name : String)
  deriving DecidableEq

structure Variant where
  name : String
  payloadTy : Ty

structure ChoiceDecl where
  variants : List Variant

def ChoiceDecl.tagOf (decl : ChoiceDecl) (name : String) : Option Nat :=
  decl.variants.findIdx? (fun variant => variant.name == name)

abbrev Bindings (α : Type) := List (String × α)
abbrev Decls := Bindings ChoiceDecl

def lookup (bindings : Bindings α) (name : String) : Option α :=
  (bindings.find? (fun binding => binding.1 == name)).map Prod.snd

inductive Val where
  | unit
  | nat (value : Nat)
  | bool (value : Bool)
  | tagged (choice : String) (tag : Nat) (payload : Val)

def variantAt (decls : Decls) (choice : String) (tag : Nat) : Option Variant :=
  (lookup decls choice).bind (fun decl => decl.variants[tag]?)

def Val.typeOf? (decls : Decls) : Val → Option Ty
  | .unit => some .unit
  | .nat _ => some .nat
  | .bool _ => some .bool
  | .tagged choice tag payload => do
      let variant ← variantAt decls choice tag
      if payload.typeOf? decls = some variant.payloadTy then some (.choice choice) else none

mutual
inductive Expr where
  | literal (value : Val)
  | slot (name : String)
  | matchChoice (choice : String) (scrutinee : Expr) (arms : Arms)

inductive Arms where
  | nil
  | cons (tag : Nat) (binder : String) (body : Expr) (rest : Arms)
end

abbrev Arm := Nat × String × Expr

def Arms.toList : Arms → List Arm
  | .nil => []
  | .cons tag binder body rest => (tag, binder, body) :: rest.toList

def selectArm (arms : Arms) (tag : Nat) : Option Arm :=
  arms.toList.find? (fun arm => arm.1 == tag)

def exhaustive (decl : ChoiceDecl) (arms : Arms) : Bool :=
  (List.range decl.variants.length).all (fun tag => (selectArm arms tag).isSome)

inductive MatchFault where
  | unknownSlot | wrongChoice | badVariantTag | payloadTypeMismatch | nonExhaustiveMatch
  deriving DecidableEq

def resolve (decls : Decls) (choice : String) (value : Val) :
    Except MatchFault (Nat × Val × Variant) :=
  match value with
  | .tagged actual tag payload =>
      if actual = choice then
        match variantAt decls choice tag with
        | none => .error .badVariantTag
        | some variant =>
            if payload.typeOf? decls = some variant.payloadTy then .ok (tag, payload, variant)
            else .error .payloadTypeMismatch
      else .error .wrongChoice
  | _ => .error .wrongChoice

mutual
/-- A big-step interpreter over raw expressions and values. -/
def eval (decls : Decls) (env : Bindings Val) (expr : Expr) : Except MatchFault Val :=
  match expr with
  | .literal value => .ok value
  | .slot name =>
      match lookup env name with
      | some value => .ok value
      | none => .error .unknownSlot
  | .matchChoice choice scrutinee arms => do
      let value ← eval decls env scrutinee
      let (tag, payload, _) ← resolve decls choice value
      evalArms decls env tag payload arms
termination_by structural expr

def evalArms (decls : Decls) (env : Bindings Val) (tag : Nat) (payload : Val) (arms : Arms) :
    Except MatchFault Val :=
  match arms with
  | .nil => .error .nonExhaustiveMatch
  | .cons armTag binder body rest =>
      if armTag == tag then eval decls ((binder, payload) :: env) body
      else evalArms decls env tag payload rest
termination_by structural arms
end

end SAL.Choice
