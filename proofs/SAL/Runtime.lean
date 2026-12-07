import SAL.Typing

namespace SAL

inductive Value where
  | number (kind : NumberKind) (value : Int64)
  | bool (value : Bool)
  | unit
  | resource (name : String) (id : Nat)
  | secret (inner : Value)
  deriving Repr

def Value.type : Value → Ty
  | .number kind _ => kind.type
  | .bool _ => .bool
  | .unit => .unit
  | .resource name _ => .mustTy name
  | .secret inner => .secretTy inner.type

/-- Counts resource occurrences even in malformed runtime values. -/
def Value.owns (id : Nat) : Value → Nat
  | .resource _ ticket => if id = ticket then 1 else 0
  | .secret inner => inner.owns id
  | _ => 0

inductive MachineValue where
  | number (value : Int64)
  | bool (value : Bool)
  | unit
  deriving Repr

def Value.erase : Value → MachineValue
  | .number _ value => .number value
  | .bool value => .bool value
  | .unit | .resource .. => .unit
  | .secret inner => inner.erase

structure Event where
  effect : Effect
  payload : MachineValue
  deriving Repr

/-- Audit data retains the source label. The observable host trace uses Event. -/
structure Observation where
  effect : Effect
  argument : Value
  deriving Repr

def Observation.event (entry : Observation) : Event :=
  ⟨entry.effect, entry.argument.erase⟩

abbrev Store := List (Option Value)

def Store.context (store : Store) : Context := store.map (Option.map Value.type)

def Store.owns (id : Nat) : Store → Nat
  | [] => 0
  | value :: rest => (value.map (Value.owns id)).getD 0 + Store.owns id rest

def Store.erase (store : Store) : List MachineValue :=
  store.map fun slot => (slot.map Value.erase).getD .unit

structure Ledger where
  next : Nat := 0
  spent : List Nat := []
  deriving Repr

inductive Fault where
  | unknownSlot | movedSlot | wrongType | wrongUnit | secretAtSink
  | unknownResource | doubleConsume | unconsumed | missingScope
  deriving DecidableEq, Repr

structure Result where
  value : Value
  store : Store
  ledger : Ledger
  audit : List Observation := []
  deriving Repr

def Result.trace (result : Result) : List Event := result.audit.map Observation.event

def Result.prepend (prefixAudit : List Observation) (result : Result) : Result :=
  { result with audit := prefixAudit ++ result.audit }

def lookup (store : Store) (slot : Nat) : Except Fault Value :=
  match store[slot]? with
  | none => .error .unknownSlot
  | some none => .error .movedSlot
  | some (some value) => .ok value

def Ledger.consume (ledger : Ledger) (id : Nat) : Except Fault Ledger :=
  if id ≥ ledger.next then .error .unknownResource
  else if id ∈ ledger.spent then .error .doubleConsume
  else .ok { ledger with spent := id :: ledger.spent }

def leaveScope : Store → Except Fault Store
  | [] => .error .missingScope
  | slot :: rest =>
      if slot.all (fun value => value.type.copyable) then .ok rest else .error .unconsumed

def readNumber (kind : NumberKind) : Value → Except Fault Int64
  | .number actual value => if kind = actual then .ok value else .error .wrongUnit
  | _ => .error .wrongType

def observe (effect : Effect) (value : Value) : Except Fault Observation :=
  if effect.isSink && value.type.secret then .error .secretAtSink
  else if value.type.copyable then .ok ⟨effect, value⟩ else .error .wrongType

end SAL
