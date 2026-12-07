import SAL.Runtime

namespace SAL

/-- Host oracle: `step` advances abstract host state on every emitted effect, while
    `read` supplies a statically typed `Int64` value for typed host-read expressions. -/
structure HostEnv where
  step : Effect → MachineValue → Nat → Nat
  read : Effect → Nat → Int64 := fun _ _ => 0

structure HostResult where
  value : Value
  store : Store
  ledger : Ledger
  audit : List Observation := []
  hostState : Nat
  deriving Repr

def HostResult.trace (result : HostResult) : List Event :=
  result.audit.map Observation.event

def HostResult.prepend (prefixAudit : List Observation) (result : HostResult) : HostResult :=
  { result with audit := prefixAudit ++ result.audit }

/-- Host-coupled evaluator for core `Expr`: pure steps never consult `host` and leave
    `hostState` untouched, while `.emit` always returns `.unit` (preserving `HasType`) and
    advances `hostState` via `host.step`. -/
def evalHost (host : HostEnv) (hostState : Nat) (expr : Expr) (store : Store) (ledger : Ledger) :
    Except Fault HostResult :=
  match expr with
  | .number kind value => .ok ⟨.number kind value, store, ledger, [], hostState⟩
  | .bool value => .ok ⟨.bool value, store, ledger, [], hostState⟩
  | .unit => .ok ⟨.unit, store, ledger, [], hostState⟩
  | .read slot => do
      let value ← lookup store slot
      if value.type.copyable then pure ⟨value, store, ledger, [], hostState⟩
      else throw .wrongType
  | .take slot => do
      let value ← lookup store slot
      match value with
      | .resource .. => pure ⟨value, store.set slot none, ledger, [], hostState⟩
      | _ => throw .wrongType
  | .newMust name =>
      .ok ⟨.resource name ledger.next, store, { ledger with next := ledger.next + 1 }, [], hostState⟩
  | .consume resource => do
      let result ← evalHost host hostState resource store ledger
      match result.value with
      | .resource _ id =>
          let ledger ← result.ledger.consume id
          pure { result with value := .unit, ledger }
      | _ => throw .wrongType
  | .letIn rhs body => do
      let first ← evalHost host hostState rhs store ledger
      let second ← evalHost host first.hostState body (some first.value :: first.store) first.ledger
      let rest ← leaveScope second.store
      pure (({ second with store := rest } : HostResult).prepend first.audit)
  | .ite condition yes no => do
      let first ← evalHost host hostState condition store ledger
      match first.value with
      | .bool true =>
          return (← evalHost host first.hostState yes first.store first.ledger).prepend first.audit
      | .bool false =>
          return (← evalHost host first.hostState no first.store first.ledger).prepend first.audit
      | _ => throw .wrongType
  | .add kind left right => do
      let first ← evalHost host hostState left store ledger
      let lhs ← readNumber kind first.value
      let second ← evalHost host first.hostState right first.store first.ledger
      let rhs ← readNumber kind second.value
      pure (({ second with value := .number kind (lhs + rhs) } : HostResult).prepend first.audit)
  | .secret inner => do
      let result ← evalHost host hostState inner store ledger
      if result.value.type.copyable then pure { result with value := .secret result.value }
      else throw .wrongType
  | .emit effect argument => do
      let result ← evalHost host hostState argument store ledger
      let entry ← observe effect result.value
      let payload := result.value.erase
      pure { result with
        value := .unit
        audit := result.audit ++ [entry]
        hostState := host.step effect payload result.hostState }
  | .budget _ body => evalHost host hostState body store ledger

end SAL
