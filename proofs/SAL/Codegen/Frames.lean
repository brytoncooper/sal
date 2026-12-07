import SAL.Codegen.Compiler
import SAL.Check.GuardProofs

namespace SAL.Codegen

open Wasm

private theorem enterFrame_aligned (aligned : FrameAligned store state)
    (entry : state.sp = address + 1) :
    FrameAligned (value :: store) (enterFrameAt state address (encodeVal value)) := by
  have bound := aligned.1
  have inside : address < state.memory.length := by omega
  refine ⟨by simpa [enterFrameAt] using Nat.le_of_lt inside, ?_⟩
  intro slot item found
  cases slot with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found
    subst item
    simpa [enterFrameAt] using (List.getElem?_set_self (a := encodeVal value) inside)
  | succ slot =>
    have addressEq : address + (slot + 1) = state.sp + slot := by omega
    have other : address ≠ address + (slot + 1) := by omega
    change (state.memory.set address (encodeVal value))[address + (slot + 1)]? = _
    rw [List.getElem?_set_ne other, addressEq]
    exact aligned.2 slot item found

theorem simulateLet (first : Simulates rhs) (second : Simulates body) :
    Simulates (.letIn rhs body) := by
  intro store state value events evaluated aligned depth
  simp only [evalErased, Check.bind_eq_ok] at evaluated
  obtain ⟨⟨bound, before⟩, rhsEval, ⟨⟨result, after⟩, bodyEval, returned⟩⟩ := evaluated
  cases returned
  have rhsDepth : frameDepth rhs ≤ state.sp := Nat.le_trans (Nat.le_max_left ..) depth
  have bodyDepth : 1 + frameDepth body ≤ state.sp := Nat.le_trans (Nat.le_max_right ..) depth
  obtain ⟨mid1, rhsCode, mid1Stack, mid1Trace, mid1Sp, mid1Len, mid1Mem⟩ :=
    first rhsEval aligned rhsDepth
  let address := state.sp - 1
  have entry : state.sp = address + 1 := by dsimp [address]; omega
  have mid1Entry : mid1.sp = address + 1 := mid1Sp.trans entry
  have memoryBound := aligned.1
  have inside : address < mid1.memory.length := by omega
  let entered := enterFrameAt { mid1 with stack := state.stack } address (encodeVal bound)
  have pushed : pushFrame mid1 = .ok entered := by
    simp [pushFrame, mid1Stack, mid1Entry, inside, entered]
  have mid1Aligned : FrameAligned store { mid1 with stack := state.stack } :=
    aligned.of_preserved mid1Sp mid1Len mid1Mem
  have extended : FrameAligned (bound :: store) entered :=
    enterFrame_aligned mid1Aligned mid1Entry
  obtain ⟨mid2, bodyCode, mid2Stack, mid2Trace, mid2Sp, mid2Len, mid2Mem⟩ :=
    second bodyEval extended (show frameDepth body ≤ entered.sp by
      change frameDepth body ≤ address; omega)
  have enteredLen : entered.memory.length = mid1.memory.length := by simp [entered, enterFrameAt]
  have popBound : mid2.sp < mid2.memory.length := by
    have : entered.sp = address := rfl
    omega
  have popped : popFrame mid2 = .ok { mid2 with sp := mid2.sp + 1 } := by
    simp [popFrame, popBound]
  refine ⟨{ mid2 with sp := mid2.sp + 1 }, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [compileWasm, execWasm_append, rhsCode, execWasm, execInstr, pushed,
      bodyCode, popped, Bind.bind, Except.bind]
  · simpa [entered, enterFrameAt] using mid2Stack
  · simpa [entered, enterFrameAt, mid1Trace, List.append_assoc] using mid2Trace
  · change mid2.sp + 1 = state.sp
    have : entered.sp = address := rfl
    omega
  · change mid2.memory.length = state.memory.length
    omega
  · intro addr hAddr
    have hLow : entered.sp ≤ addr := by change address ≤ addr; omega
    have hNe : address ≠ addr := by omega
    calc
      mid2.memory[addr]? = entered.memory[addr]? := mid2Mem addr hLow
      _ = (mid1.memory.set address (encodeVal bound))[addr]? := rfl
      _ = mid1.memory[addr]? := List.getElem?_set_ne hNe
      _ = state.memory[addr]? := mid1Mem addr hAddr

theorem simulateAdd (leftCode : Simulates left) (rightCode : Simulates right) :
    Simulates (.add left right) := by
  intro store state value events evaluated aligned depth
  simp only [evalErased, Check.bind_eq_ok] at evaluated
  obtain ⟨⟨lhs, before⟩, leftEval, ⟨⟨rhs, after⟩, rightEval, returned⟩⟩ := evaluated
  cases lhs <;> cases rhs <;> try contradiction
  rename_i a b
  cases returned
  obtain ⟨mid1, leftRuns, m1Stack, m1Trace, m1Sp, m1Len, m1Mem⟩ :=
    leftCode leftEval aligned (Nat.le_trans (Nat.le_max_left ..) depth)
  obtain ⟨mid2, rightRuns, m2Stack, m2Trace, m2Sp, m2Len, m2Mem⟩ :=
    rightCode rightEval (aligned.of_preserved m1Sp m1Len m1Mem)
      (m1Sp ▸ Nat.le_trans (Nat.le_max_right ..) depth)
  refine ⟨{ mid2 with stack := .i64 (a + b) :: state.stack }, ?_, rfl, ?_,
    m2Sp.trans m1Sp, m2Len.trans m1Len,
    fun addr hAddr => (m2Mem addr (m1Sp ▸ hAddr)).trans (m1Mem addr hAddr)⟩
  · simp [compileWasm, execWasm_append, leftRuns, rightRuns, execWasm, execInstr,
      m2Stack, m1Stack, encodeVal, Bind.bind, Except.bind]
  · simpa [m1Trace, List.append_assoc] using m2Trace

end SAL.Codegen
