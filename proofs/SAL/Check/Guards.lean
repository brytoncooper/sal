import SAL.Typing

namespace SAL

inductive CheckError where
  | unknownSlot (slot : Nat)
  | movedSlot (slot : Nat)
  | notCopyable (ty : Ty)
  | notMust (ty : Ty)
  | branchTypeMismatch (yes no : Ty)
  | branchContextMismatch (yes no : Context)
  | unconsumedMust
  | typeMismatch (expected actual : Ty)
  | unitMismatch (expected actual : Ty)
  | effectDenied (effect : Effect)
  | secretAtSink (effect : Effect)
  | budgetExceedsCaller (requested caller : Budget)
  deriving DecidableEq, Repr

namespace Check

def require (condition : Prop) [Decidable condition] (failure : CheckError) :
    Except CheckError Unit :=
  if condition then .ok () else .error failure

def lookupType (context : Context) (slot : Nat) : Except CheckError Ty :=
  match context[slot]? with
  | none => .error (.unknownSlot slot)
  | some none => .error (.movedSlot slot)
  | some (some ty) => .ok ty

def requireMust : Ty → Except CheckError String
  | .mustTy name => .ok name
  | ty => .error (.notMust ty)

def closeScope : Context → Except CheckError Context
  | [] => .error .unconsumedMust
  | slot :: rest => do
      require (slot.all Ty.copyable = true) .unconsumedMust
      pure rest

def numberMismatch (expected actual : Ty) : CheckError :=
  match actual with
  | .i64 | .unitTy _ .i64 => .unitMismatch expected actual
  | _ => .typeMismatch expected actual

def requireEffect (budget : Budget) (effect : Effect) (ty : Ty) : Except CheckError Unit := do
  require (effect ∈ budget) (.effectDenied effect)
  require ((effect.isSink && ty.secret) = false) (.secretAtSink effect)
  require (ty.copyable = true) (.notCopyable ty)

def budgetWithin (requested caller : Budget) : Bool :=
  requested.all fun effect => decide (effect ∈ caller)

end Check
end SAL
