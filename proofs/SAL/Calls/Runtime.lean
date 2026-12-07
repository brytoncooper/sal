import SAL.Calls.RuntimeTypes

namespace SAL.Calls

/-- Fuel-bounded live evaluator dispatching `.callSym` through `HotSwap.RuntimeState.dispatch`,
    pinning the callee's epoch and reconciling `must` ownership with `HotSwap.enterCall` and
    `HotSwap.finishCallReturning`. -/
def evalCall (fuel : Nat) (sys : CallSystem) (budget : Budget) (expr : CallExpr)
    (argVal : Option Value) (ledger : Ledger) : Except CallFault CallResult :=
  match expr with
  | .unit => .ok ⟨.unit, argVal, ledger, [], sys.runtime⟩
  | .bool b => .ok ⟨.bool b, argVal, ledger, [], sys.runtime⟩
  | .number kind v => .ok ⟨.number kind v, argVal, ledger, [], sys.runtime⟩
  | .param =>
    match argVal with
    | none => .error .movedParam
    | some v =>
      if v.type.copyable then .ok ⟨v, some v, ledger, [], sys.runtime⟩
      else .ok ⟨v, none, ledger, [], sys.runtime⟩
  | .newMust name =>
    let tid := ledger.next
    .ok ⟨.resource name tid, argVal, { ledger with next := tid + 1 }, [],
      allocMustInRuntime sys.runtime tid⟩
  | .consume target => do
    let res ← evalCall fuel sys budget target argVal ledger
    match res.value with
    | .resource _ tid =>
      let ledger' ← mapLedgerFault (res.ledger.consume tid)
      let rt' := consumeMustInRuntime res.runtime tid
      .ok { res with value := .unit, ledger := ledger', runtime := rt' }
    | _ => .error .wrongType
  | .add kind lhs rhs => do
    let r1 ← evalCall fuel sys budget lhs argVal ledger
    let a ← readCallNumber kind r1.value
    let r2 ← evalCall fuel { sys with runtime := r1.runtime } budget rhs r1.argAfter r1.ledger
    let b ← readCallNumber kind r2.value
    .ok ({ r2 with value := .number kind (a + b) }.prepend r1.audit)
  | .ite cond yes no => do
    let rC ← evalCall fuel sys budget cond argVal ledger
    match rC.value with
    | .bool true =>
      return (← evalCall fuel { sys with runtime := rC.runtime } budget yes rC.argAfter rC.ledger).prepend rC.audit
    | .bool false =>
      return (← evalCall fuel { sys with runtime := rC.runtime } budget no rC.argAfter rC.ledger).prepend rC.audit
    | _ => .error .wrongType
  | .secret inner => do
    let r ← evalCall fuel sys budget inner argVal ledger
    if r.value.type.copyable then .ok { r with value := .secret r.value }
    else .error .wrongType
  | .emit eff arg => do
    let r ← evalCall fuel sys budget arg argVal ledger
    if !(eff ∈ budget) then .error (.effectDenied eff)
    else if eff.isSink && r.value.type.secret then .error .secretAtSink
    else if !r.value.type.copyable then .error .wrongType
    else .ok { r with value := .unit, audit := r.audit ++ [⟨eff, r.value⟩] }
  | .callSym callee arg =>
    match fuel with
    | 0 => .error .outOfFuel
    | fuel' + 1 => do
      let argRes ← evalCall (fuel' + 1) sys budget arg argVal ledger
      let (_, calleeArt) ← resolveDispatched sys argRes.runtime callee
      let callId := freshCallId argRes.runtime.activeCalls
      let transferred := callTransferMust argRes.runtime argRes.ledger argRes.value
      let rtEntered ← mapSwapFault (HotSwap.enterCall argRes.runtime callee callId transferred)
      let bodyRes ← evalCall fuel' { sys with runtime := rtEntered }
        calleeArt.contract.budget calleeArt.body (some argRes.value) argRes.ledger
      checkParamReturned bodyRes.argAfter
      let consumed := transferred.filter (fun id => bodyRes.ledger.spent.contains id)
      let returned := transferred.filter (fun id => !bodyRes.ledger.spent.contains id)
      let rtDone ← mapSwapFault (HotSwap.finishCallReturning bodyRes.runtime callId consumed returned)
      .ok ⟨bodyRes.value, argRes.argAfter, bodyRes.ledger, argRes.audit ++ bodyRes.audit, rtDone⟩
termination_by (fuel, expr)

/-- Top-level live symbol invocation through `HotSwap.RuntimeState.dispatch`. -/
def evalSymbol (fuel : Nat) (sys : CallSystem) (symId : Sace.SymId)
    (argVal : Value) (ledger : Ledger) : Except CallFault CallResult :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 => do
    let (_, art) ← resolveDispatched sys sys.runtime symId
    let callId := freshCallId sys.runtime.activeCalls
    let transferred := argVal.mustIds
    let rtEntered ← mapSwapFault (HotSwap.enterCall sys.runtime symId callId transferred)
    let bodyRes ← evalCall fuel' { sys with runtime := rtEntered }
      art.contract.budget art.body (some argVal) ledger
    checkParamReturned bodyRes.argAfter
    let consumed := transferred.filter (fun id => bodyRes.ledger.spent.contains id)
    let returned := transferred.filter (fun id => !bodyRes.ledger.spent.contains id)
    let rtDone ← mapSwapFault (HotSwap.finishCallReturning bodyRes.runtime callId consumed returned)
    .ok ⟨bodyRes.value, none, bodyRes.ledger, bodyRes.audit, rtDone⟩

end SAL.Calls
