import SAL.HostEval

namespace SAL

/-- Independent of typing derivations. A malformed source expression or state can fail. -/
def eval (expr : Expr) (store : Store) (ledger : Ledger) : Except Fault Result :=
  match expr with
  | .number kind value => .ok ⟨.number kind value, store, ledger, []⟩
  | .bool value => .ok ⟨.bool value, store, ledger, []⟩
  | .unit => .ok ⟨.unit, store, ledger, []⟩
  | .read slot => do
      let value ← lookup store slot
      if value.type.copyable then pure ⟨value, store, ledger, []⟩
      else throw .wrongType
  | .take slot => do
      let value ← lookup store slot
      match value with
      | .resource .. => pure ⟨value, store.set slot none, ledger, []⟩
      | _ => throw .wrongType
  | .newMust name =>
      .ok ⟨.resource name ledger.next, store, { ledger with next := ledger.next + 1 }, []⟩
  | .consume resource => do
      let result ← eval resource store ledger
      match result.value with
      | .resource _ id =>
          let ledger ← result.ledger.consume id
          pure { result with value := .unit, ledger }
      | _ => throw .wrongType
  | .letIn rhs body => do
      let first ← eval rhs store ledger
      let second ← eval body (some first.value :: first.store) first.ledger
      let rest ← leaveScope second.store
      pure (({ second with store := rest } : Result).prepend first.audit)
  | .ite condition yes no => do
      let first ← eval condition store ledger
      match first.value with
      | .bool true => return (← eval yes first.store first.ledger).prepend first.audit
      | .bool false => return (← eval no first.store first.ledger).prepend first.audit
      | _ => throw .wrongType
  | .add kind left right => do
      let first ← eval left store ledger
      let lhs ← readNumber kind first.value
      let second ← eval right first.store first.ledger
      let rhs ← readNumber kind second.value
      pure (({ second with value := .number kind (lhs + rhs) } : Result).prepend first.audit)
  | .secret inner => do
      let result ← eval inner store ledger
      if result.value.type.copyable then pure { result with value := .secret result.value }
      else throw .wrongType
  | .emit effect argument => do
      let result ← eval argument store ledger
      let entry ← observe effect result.value
      pure { result with value := .unit, audit := result.audit ++ [entry] }
  | .budget _ body => eval body store ledger

/-- No source labels, ownership tickets, effect budgets, or linear store to maintain. -/
def evalErased (expr : ErasedExpr) (store : List MachineValue) :
    Except Fault (MachineValue × List Event) :=
  match expr with
  | .number value => .ok (.number value, [])
  | .bool value => .ok (.bool value, [])
  | .unit => .ok (.unit, [])
  | .read slot => match store[slot]? with
      | some value => .ok (value, [])
      | none => .error .unknownSlot
  | .discard inner => do
      let (_, trace) ← evalErased inner store
      pure (.unit, trace)
  | .letIn rhs body => do
      let (value, first) ← evalErased rhs store
      let (result, second) ← evalErased body (value :: store)
      pure (result, first ++ second)
  | .ite condition yes no => do
      let (value, first) ← evalErased condition store
      match value with
      | .bool true =>
          let (result, second) ← evalErased yes store
          pure (result, first ++ second)
      | .bool false =>
          let (result, second) ← evalErased no store
          pure (result, first ++ second)
      | _ => throw .wrongType
  | .add left right => do
      let (lhs, first) ← evalErased left store
      let (rhs, second) ← evalErased right store
      match lhs, rhs with
      | .number a, .number b => pure (.number (a + b), first ++ second)
      | _, _ => throw .wrongType
  | .emit effect argument => do
      let (value, trace) ← evalErased argument store
      pure (.unit, trace ++ [⟨effect, value⟩])

end SAL
