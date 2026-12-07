import SAL.Codegen.Execution

namespace SAL.Codegen

open Wasm

def compileWasm : ErasedExpr → List WasmInstr
  | .number value => [.i64Const value]
  | .bool value => [.i32Const (boolWord value)]
  | .unit => [.i32Const unitWord]
  | .read slot => [.loadAtSp slot]
  | .discard inner => compileWasm inner ++ [.drop, .i32Const unitWord]
  | .letIn rhs body => compileWasm rhs ++ .pushFrame :: (compileWasm body ++ [.popFrame])
  | .ite condition yes no => compileWasm condition ++ [.ifElse (compileWasm yes) (compileWasm no)]
  | .add left right => compileWasm left ++ compileWasm right ++ [.i64Add]
  | .emit effect argument => compileWasm argument ++ [.hostCall effect, .i32Const unitWord]

/-- Maximum simultaneously live let slots, including either possible branch. -/
def frameDepth : ErasedExpr → Nat
  | .letIn rhs body => max (frameDepth rhs) (1 + frameDepth body)
  | .ite condition yes no => max (frameDepth condition) (max (frameDepth yes) (frameDepth no))
  | .add left right => max (frameDepth left) (frameDepth right)
  | .discard inner | .emit _ inner => frameDepth inner
  | _ => 0

/-- Store slot zero is at the entry stack pointer. Caller stack, trace,
    and scratch cells below `sp` can have arbitrary contents. -/
def FrameAligned (store : List MachineValue) (state : WasmState) : Prop :=
  state.sp ≤ state.memory.length ∧
    ∀ slot value, store[slot]? = some value → state.memory[state.sp + slot]? = some (encodeVal value)

theorem FrameAligned.of_preserved {store : List MachineValue} {before after : WasmState}
    (aligned : FrameAligned store before) (spEq : after.sp = before.sp)
    (lenEq : after.memory.length = before.memory.length)
    (preserved : ∀ address, before.sp ≤ address → after.memory[address]? = before.memory[address]?) :
    FrameAligned store after := by
  have bound := aligned.1
  refine ⟨by omega, fun slot value found => ?_⟩
  rw [spEq, preserved (before.sp + slot) (Nat.le_add_right ..)]
  exact aligned.2 slot value found

/-- A compiled expression preserves the caller's stack pointer, linear-memory size,
    and live caller frame (`address ≥ state.sp`), while scratch cells below `state.sp`
    may be overwritten by nested frames. -/
def Simulates (expr : ErasedExpr) : Prop :=
  ∀ {store state value events}, evalErased expr store = .ok (value, events) →
    FrameAligned store state → frameDepth expr ≤ state.sp →
    ∃ final, execWasm (compileWasm expr) state = .ok final ∧
      final.stack = encodeVal value :: state.stack ∧
      final.trace = state.trace ++ events ∧
      final.sp = state.sp ∧
      final.memory.length = state.memory.length ∧
      ∀ address, state.sp ≤ address → final.memory[address]? = state.memory[address]?

end SAL.Codegen
