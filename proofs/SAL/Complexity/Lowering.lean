import SAL.Codegen.Compiler
import SAL.Complexity.Size

namespace SAL.Complexity

open SAL.Codegen
open SAL.Codegen.Wasm

/- Total emitted WASM instruction count, recursively counting instructions inside `ifElse` arms. -/
mutual
  def wasmProgramSize : List WasmInstr → Nat
    | [] => 0
    | instr :: rest => wasmInstrSize instr + wasmProgramSize rest
  termination_by structural code => code

  def wasmInstrSize : WasmInstr → Nat
    | .ifElse yes no => 1 + wasmProgramSize yes + wasmProgramSize no
    | _ => 1
  termination_by structural instr => instr
end

theorem wasmProgramSize_append (first second : List WasmInstr) :
    wasmProgramSize (first ++ second) = wasmProgramSize first + wasmProgramSize second := by
  induction first with
  | nil => simp [wasmProgramSize]
  | cons instr rest ih =>
      simp only [List.cons_append, wasmProgramSize, ih]
      omega

theorem wasmInstrSize_pos (instr : WasmInstr) : 1 ≤ wasmInstrSize instr := by
  cases instr <;> simp [wasmInstrSize] <;> omega

theorem length_le_wasmProgramSize (code : List WasmInstr) :
    code.length ≤ wasmProgramSize code := by
  induction code with
  | nil => simp [wasmProgramSize]
  | cons instr rest ih =>
      have hPos := wasmInstrSize_pos instr
      simp only [List.length_cons, wasmProgramSize]
      omega

/-- Type/obligation/effect erasure never enlarges the AST. -/
theorem erase_size_linear (expr : Expr) : (SAL.erase expr).size ≤ expr.size := by
  induction expr <;> simp [SAL.erase, Expr.size, ErasedExpr.size] <;> omega

/-- Single-pass WASM lowering emits at most 3 instructions per erased AST node,
    even counting nested instructions inside every `ifElse` branch. -/
theorem wasm_tree_size_linear (erased : ErasedExpr) :
    wasmProgramSize (compileWasm erased) ≤ 3 * erased.size := by
  induction erased <;>
    simp [compileWasm, wasmProgramSize, wasmInstrSize, wasmProgramSize_append,
      ErasedExpr.size] <;> omega

/-- Top-level emitted WASM instruction list length is strictly linear in erased AST size. -/
theorem wasm_code_size_linear (erased : ErasedExpr) :
    (compileWasm erased).length ≤ 3 * erased.size :=
  Nat.le_trans (length_le_wasmProgramSize _) (wasm_tree_size_linear erased)

/-- Peak linear-memory frame depth is strictly linear in erased AST size. -/
theorem frame_depth_linear (erased : ErasedExpr) :
    frameDepth erased ≤ erased.size := by
  induction erased <;> simp [frameDepth, ErasedExpr.size] <;> omega

end SAL.Complexity
