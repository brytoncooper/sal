import SAL.Codegen.Wasm

namespace SAL.Codegen.Wasm

/- Both entry points operate on raw instructions and an arbitrary machine
    state. There is no typing derivation or source evaluation to consult. -/
mutual
  def execWasm : List WasmInstr → WasmState → Except WasmTrap WasmState
    | [], state => .ok state
    | instr :: rest, state => do
        let next ← execInstr instr state
        execWasm rest next
  termination_by structural code => code

  def execInstr : WasmInstr → WasmState → Except WasmTrap WasmState
    | .i64Const value, state => .ok { state with stack := .i64 value :: state.stack }
    | .i32Const value, state => .ok { state with stack := .i32 value :: state.stack }
    | .i64Add, state =>
        match state.stack with
        | .i64 rhs :: .i64 lhs :: rest => .ok { state with stack := .i64 (lhs + rhs) :: rest }
        | [] | [_] => .error .stackUnderflow
        | _ => .error .typeTrap
    | .drop, state =>
        match state.stack with
        | [] => .error .stackUnderflow
        | _ :: rest => .ok { state with stack := rest }
    | .loadAtSp slot, state =>
        match state.memory[state.sp + slot]? with
        | none => .error .memOutOfBounds
        | some value => .ok { state with stack := value :: state.stack }
    | .pushFrame, state => pushFrame state
    | .popFrame, state => popFrame state
    | .ifElse yes no, state =>
        match state.stack with
        | [] => .error .stackUnderflow
        | .i32 word :: rest =>
            if word = boolWord true then execWasm yes { state with stack := rest }
            else if word = boolWord false then execWasm no { state with stack := rest }
            else .error .typeTrap
        | _ => .error .typeTrap
    | .hostCall effect, state =>
        match state.stack with
        | [] => .error .stackUnderflow
        | value :: rest =>
            match decodeVal value with
            | none => .error .typeTrap
            | some payload =>
                .ok { state with stack := rest, trace := state.trace ++ [⟨effect, payload⟩] }
  termination_by structural instr => instr
end

theorem execWasm_append (first second : List WasmInstr) (state : WasmState) :
    execWasm (first ++ second) state =
      (execWasm first state >>= execWasm second) := by
  induction first generalizing state with
  | nil => rfl
  | cons instr rest ih =>
    simp only [List.cons_append, execWasm]
    cases execInstr instr state with
    | error => rfl
    | ok next => exact ih next

end SAL.Codegen.Wasm
