import SAL.Codegen.Frames

namespace SAL.Codegen

open Wasm

private theorem simulateIte (test : Simulates condition) (yesBranch : Simulates yes)
    (noBranch : Simulates no) : Simulates (.ite condition yes no) := by
  intro store state value events evaluated aligned depth
  simp only [evalErased, Check.bind_eq_ok] at evaluated
  obtain ⟨⟨flag, before⟩, condEval, branch⟩ := evaluated
  cases flag with
  | number | unit => contradiction
  | bool flag =>
    have condDepth : frameDepth condition ≤ state.sp := Nat.le_trans (Nat.le_max_left ..) depth
    have branchesDepth : max (frameDepth yes) (frameDepth no) ≤ state.sp :=
      Nat.le_trans (Nat.le_max_right ..) depth
    obtain ⟨mid, condCode, midStack, midTrace, midSp, midLen, midMem⟩ :=
      test condEval aligned condDepth
    let continued := { mid with stack := state.stack }
    have continuedAligned : FrameAligned store continued :=
      aligned.of_preserved midSp midLen midMem
    have continuedSp : continued.sp = state.sp := midSp
    cases flag with
    | false =>
      obtain ⟨⟨result, after⟩, branchEval, returned⟩ := Check.bind_eq_ok.mp branch
      cases returned
      obtain ⟨final, branchCode, fStack, fTrace, fSp, fLen, fMem⟩ :=
        noBranch branchEval continuedAligned
          (continuedSp ▸ Nat.le_trans (Nat.le_max_right ..) branchesDepth)
      have different : boolWord false ≠ boolWord true := by decide
      refine ⟨final, ?_, fStack, ?_, fSp.trans midSp, fLen.trans midLen, fun addr hAddr => ?_⟩
      · simp [compileWasm, execWasm_append, execWasm, execInstr, condCode, midStack,
          encodeVal, different, branchCode, continued, Bind.bind, Except.bind]
      · simpa [continued, midTrace, List.append_assoc] using fTrace
      · exact (fMem addr (continuedSp ▸ hAddr)).trans (midMem addr hAddr)
    | true =>
      obtain ⟨⟨result, after⟩, branchEval, returned⟩ := Check.bind_eq_ok.mp branch
      cases returned
      obtain ⟨final, branchCode, fStack, fTrace, fSp, fLen, fMem⟩ :=
        yesBranch branchEval continuedAligned
          (continuedSp ▸ Nat.le_trans (Nat.le_max_left ..) branchesDepth)
      refine ⟨final, ?_, fStack, ?_, fSp.trans midSp, fLen.trans midLen, fun addr hAddr => ?_⟩
      · simp [compileWasm, execWasm_append, execWasm, execInstr, condCode, midStack,
          encodeVal, branchCode, continued, Bind.bind, Except.bind]
      · simpa [continued, midTrace, List.append_assoc] using fTrace
      · exact (fMem addr (continuedSp ▸ hAddr)).trans (midMem addr hAddr)

/-- The proof follows successful source evaluation, while the interpreter
    independently checks each operand and memory access. -/
theorem compileWasm_simulates (expr : ErasedExpr) : Simulates expr := by
  induction expr with
  | number | bool | unit =>
    intro store state value events evaluated _ _
    cases evaluated
    exact ⟨{ state with stack := encodeVal _ :: state.stack },
      by simp [compileWasm, encodeVal, execWasm, execInstr, Bind.bind, Except.bind],
      rfl, by simp, rfl, rfl, fun _ _ => rfl⟩
  | read slot =>
    intro store state value events evaluated aligned _
    cases found : store[slot]? with
    | none => simp [evalErased, found] at evaluated
    | some readValue =>
      simp [evalErased, found] at evaluated
      obtain ⟨rfl, rfl⟩ := evaluated
      exact ⟨{ state with stack := encodeVal readValue :: state.stack },
        by simp [compileWasm, execWasm, execInstr, aligned.2 slot readValue found,
          Bind.bind, Except.bind],
        rfl, by simp, rfl, rfl, fun _ _ => rfl⟩
  | discard inner ih =>
    intro store state value events evaluated aligned depth
    simp only [evalErased, Check.bind_eq_ok] at evaluated
    obtain ⟨⟨_, _⟩, innerEval, returned⟩ := evaluated
    cases returned
    obtain ⟨mid, innerRuns, mStack, mTrace, mSp, mLen, mMem⟩ := ih innerEval aligned depth
    exact ⟨{ mid with stack := .i32 unitWord :: state.stack },
      by simp [compileWasm, execWasm_append, innerRuns, mStack, execWasm, execInstr,
        Bind.bind, Except.bind],
      rfl, mTrace, mSp, mLen, mMem⟩
  | letIn _ _ first second => exact simulateLet first second
  | ite _ _ _ cond yes no => exact simulateIte cond yes no
  | add _ _ left right => exact simulateAdd left right
  | emit effect inner ih =>
    intro store state value events evaluated aligned depth
    simp only [evalErased, Check.bind_eq_ok] at evaluated
    obtain ⟨⟨payload, _⟩, argEval, returned⟩ := evaluated
    cases returned
    obtain ⟨mid, argRuns, mStack, mTrace, mSp, mLen, mMem⟩ := ih argEval aligned depth
    exact ⟨{ mid with stack := .i32 unitWord :: state.stack, trace := mid.trace ++ [⟨effect, payload⟩] },
      by simp [compileWasm, execWasm_append, argRuns, mStack, execWasm, execInstr,
        Bind.bind, Except.bind],
      rfl, by simp [mTrace, List.append_assoc], mSp, mLen, mMem⟩

end SAL.Codegen
