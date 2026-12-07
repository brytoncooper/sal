import SAL.Codegen.Compiler
import SAL.Check.Algorithm

namespace SAL.Codegen

open Wasm

private def runChecked (budget : Budget) (input : Context) (expr : Expr) (state : WasmState) :
    Except CheckError (Except WasmTrap WasmState) := do
  let (_, _, erased) ← compileChecked budget input expr
  pure (execWasm (compileWasm erased) state)

private def caller : WasmState := {
  stack := [.i32 17, .i64 (-3)]
  memory := [.i32 99, .i64 23, .i64 8]
  sp := 2
  trace := [⟨.alloc, .unit⟩]
}

-- Nested frames preserve the caller's live slot (`address ≥ sp = 2`) and sp,
-- while dead scratch cells below `sp` retain their frame writes.
example : runChecked [] [some .i64]
    (.letIn .unit (.letIn (.bool true) (.read 2))) caller =
    .ok (.ok {
      caller with
      stack := .i64 8 :: caller.stack
      memory := [.i32 1, .i32 2, .i64 8]
    }) := rfl

example : runChecked [.io, .log] []
    (.letIn (.emit .io (.bool true)) (.emit .log (.number .plain 12))) caller =
    .ok (.ok {
      caller with
      stack := .i32 2 :: caller.stack
      memory := [.i32 99, .i32 2, .i64 8]
      trace := [⟨.alloc, .unit⟩, ⟨.io, .bool true⟩, ⟨.log, .number 12⟩]
    }) := rfl

example : runChecked [.io, .log] []
    (.ite (.bool false) (.emit .io .unit) (.emit .log .unit)) caller =
    .ok (.ok {
      caller with
      stack := .i32 2 :: caller.stack
      trace := [⟨.alloc, .unit⟩, ⟨.log, .unit⟩]
    }) := rfl

example : runChecked [] [] (.consume (.newMust "Token")) caller =
    .ok (.ok { caller with stack := .i32 2 :: caller.stack }) := rfl

example : runChecked [] [] (.add .plain (.number .plain 9223372036854775807) (.number .plain 1))
    caller = .ok (.ok { caller with stack := .i64 (-9223372036854775808) :: caller.stack }) := rfl

example : execWasm [.i64Const 1, .i64Add] {} = .error .stackUnderflow := rfl

example : execWasm [.i64Const 1, .i32Const 1, .i64Add] {} = .error .typeTrap := rfl

example : execWasm [.i32Const 2, .ifElse [] []] {} = .error .typeTrap := rfl

example : execWasm [.loadAtSp 1] caller = .error .memOutOfBounds := rfl

example : execWasm [.i64Const 1, .pushFrame] {} = .error .spOutOfBounds := rfl

-- A valid store and a successful erased evaluation do not reserve scratch space.
example : runChecked [] [] (.letIn .unit (.read 0)) {} =
    .ok (.error .spOutOfBounds) := rfl

end SAL.Codegen
