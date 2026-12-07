import SAL.Oracle.Cases

namespace SAL.Oracle

open SAL.Codegen
open SAL.Codegen.Wasm

private def eqMachineValue : MachineValue → MachineValue → Bool
  | .number a, .number b => a == b
  | .bool a, .bool b => a == b
  | .unit, .unit => true
  | _, _ => false

private def eqEvent (a b : Event) : Bool :=
  decide (a.effect = b.effect) && eqMachineValue a.payload b.payload

private def eqEvents : List Event → List Event → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqEvent x y && eqEvents xs ys
  | _, _ => false

private def eqWasmValue : WasmValue → WasmValue → Bool
  | .i64 a, .i64 b => a == b
  | .i32 a, .i32 b => a == b
  | _, _ => false

private def eqWasmList : List WasmValue → List WasmValue → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqWasmValue x y && eqWasmList xs ys
  | _, _ => false

private def liveCallerPreserved (sp : Nat) (before after : List WasmValue) : Bool :=
  after.length == before.length && eqWasmList (after.drop sp) (before.drop sp)

private def showVal : MachineValue → String
  | .number n => s!"i64({n.toInt})"
  | .bool b => s!"bool({b})"
  | .unit => "unit"

private def checkValid (c : OracleCase) (expTy : Ty) (expVal : MachineValue)
    (expTrace : List Event) : Bool × String :=
  match compileChecked c.budget c.input c.expr with
  | .error err => (false, s!"FAIL {c.name} unexpected_check_error({reprStr err})")
  | .ok (ty, outCtx, erased) =>
      if !(decide (ty = expTy) && decide (outCtx = [])) then
        (false, s!"FAIL {c.name} type_or_ctx_mismatch({reprStr ty}, {reprStr outCtx})")
      else
        match eval c.expr [] {}, evalErased erased [] with
        | .error f, _ => (false, s!"FAIL {c.name} eval_fault({reprStr f})")
        | _, .error f => (false, s!"FAIL {c.name} evalErased_fault({reprStr f})")
        | .ok res, .ok (eVal, eTrace) =>
            let depth := frameDepth erased
            let init : WasmState := {
              memory := List.replicate depth (.i32 0) ++ [.i64 912345]
              sp := depth
            }
            match execWasm (compileWasm erased) init with
            | .error trap => (false, s!"FAIL {c.name} wasm_trap({reprStr trap})")
            | .ok st =>
                let srcVal := res.value.erase
                let okSrc := eqMachineValue srcVal expVal && eqEvents res.trace expTrace
                let okEr := eqMachineValue eVal expVal && eqEvents eTrace expTrace
                let okWasm := eqWasmList st.stack [encodeVal expVal] &&
                  eqEvents st.trace expTrace && st.sp == init.sp &&
                  liveCallerPreserved init.sp init.memory st.memory
                if okSrc && okEr && okWasm then
                  (true, s!"PASS {c.name} VALID {showVal expVal} events={expTrace.length}")
                else
                  (false, s!"FAIL {c.name} backend_divergence")

private def runCase (c : OracleCase) : Bool × String :=
  match c.expected with
  | .valid expTy expVal expTrace => checkValid c expTy expVal expTrace
  | .invalid expErr =>
      match compileChecked c.budget c.input c.expr with
      | .ok (ty, _, _) => (false, s!"FAIL {c.name} unexpectedly_accepted({reprStr ty})")
      | .error err =>
          if decide (err = expErr) then
            (true, s!"PASS {c.name} REJECT {reprStr err}")
          else
            (false, s!"FAIL {c.name} wrong_error(expected={reprStr expErr}, got={reprStr err})")

end SAL.Oracle

def main : IO UInt32 := do
  let mut passed : Nat := 0
  let mut failed : Nat := 0
  for c in SAL.Oracle.cases do
    let (ok, line) := SAL.Oracle.runCase c
    IO.println line
    if ok then passed := passed + 1 else failed := failed + 1
  IO.println s!"SUMMARY passed={passed} failed={failed} total={passed + failed}"
  return if failed == 0 then 0 else 1
