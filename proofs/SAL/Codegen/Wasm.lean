import SAL.Semantics

namespace SAL.Codegen.Wasm

inductive WasmValue where
  | i64 (value : Int64)
  | i32 (value : UInt32)
  deriving Repr

/-- The ideal ABI reserves i32 values 0/1 for Bool and 2 for Unit. -/
def boolWord (value : Bool) : UInt32 := if value then 1 else 0

def unitWord : UInt32 := 2

def encodeVal : MachineValue → WasmValue
  | .number value => .i64 value
  | .bool value => .i32 (boolWord value)
  | .unit => .i32 unitWord

def decodeVal : WasmValue → Option MachineValue
  | .i64 value => some (.number value)
  | .i32 word =>
      if word = boolWord false then some (.bool false)
      else if word = boolWord true then some (.bool true)
      else if word = unitWord then some .unit else none

@[simp] theorem decode_encode (value : MachineValue) :
    decodeVal (encodeVal value) = some value := by
  cases value with
  | number => rfl
  | bool value => cases value <;> rfl
  | unit => rfl

inductive WasmTrap where
  | stackUnderflow
  | typeTrap
  | spOutOfBounds
  | memOutOfBounds
  deriving DecidableEq, Repr

/-- Instructions for the modeled WASM subset. Frame instructions operate directly on
    linear memory and the stack pointer. The conditional checks the ideal ABI's
    canonical Boolean encoding before branching. -/
inductive WasmInstr where
  | i64Const (value : Int64)
  | i32Const (value : UInt32)
  | i64Add
  | drop
  | loadAtSp (slot : Nat)
  | pushFrame
  | popFrame
  | ifElse (yes no : List WasmInstr)
  | hostCall (effect : Effect)

structure WasmState where
  stack : List WasmValue := []
  /-- A fixed-size linear memory, addressed in tagged ABI cells. -/
  memory : List WasmValue := []
  /-- The first live frame cell. Allocation moves toward address zero. -/
  sp : Nat := 0
  trace : List Event := []
  deriving Repr

def enterFrameAt (state : WasmState) (address : Nat) (value : WasmValue) : WasmState :=
  { state with sp := address, memory := state.memory.set address value }

def pushFrame (state : WasmState) : Except WasmTrap WasmState :=
  match state.stack, state.sp with
  | [], _ => .error .stackUnderflow
  | _ :: _, 0 => .error .spOutOfBounds
  | value :: rest, address + 1 =>
      if address < state.memory.length then
        .ok (enterFrameAt { state with stack := rest } address value)
      else .error .memOutOfBounds

def popFrame (state : WasmState) : Except WasmTrap WasmState :=
  if state.sp < state.memory.length then
    .ok { state with sp := state.sp + 1 }
  else .error .memOutOfBounds

end SAL.Codegen.Wasm
