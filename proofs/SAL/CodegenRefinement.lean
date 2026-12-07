import SAL.Check
import SAL.Codegen.Simulation
import SAL.Codegen.Examples

namespace SAL.Codegen

open Wasm

/-- The ideal ABI requires enough free scratch cells below `sp` for the expression's
    peak frame depth. On return, `sp`, linear-memory size, and every live caller-frame
    cell (`state.sp ≤ address`) are preserved. -/
theorem wasm_refines_evalErased
    (evaluated : evalErased expr store = .ok (value, events))
    (aligned : FrameAligned store state) (space : frameDepth expr ≤ state.sp) :
    ∃ final, execWasm (compileWasm expr) state = .ok final ∧
      final.stack = encodeVal value :: state.stack ∧ final.trace = state.trace ++ events ∧
      final.sp = state.sp ∧ final.memory.length = state.memory.length ∧
      ∀ address, state.sp ≤ address → final.memory[address]? = state.memory[address]? :=
  compileWasm_simulates expr evaluated aligned space

/-- Live caller-frame preservation: `sp`, total memory length, and all cells at
    addresses `≥ state.sp` are untouched across expression execution. -/
theorem wasm_sp_conservation
    (evaluated : evalErased expr store = .ok (value, events))
    (aligned : FrameAligned store state) (space : frameDepth expr ≤ state.sp) :
    ∃ final, execWasm (compileWasm expr) state = .ok final ∧ final.sp = state.sp ∧
      final.memory.length = state.memory.length ∧
      ∀ address, state.sp ≤ address → final.memory[address]? = state.memory[address]? := by
  obtain ⟨final, runs, _, _, restored, len, preserved⟩ :=
    wasm_refines_evalErased evaluated aligned space
  exact ⟨final, runs, restored, len, preserved⟩

theorem wasm_stack_discipline (vs : List WasmValue)
    (evaluated : evalErased expr store = .ok (value, events))
    (aligned : FrameAligned store state) (space : frameDepth expr ≤ state.sp) :
    ∃ final, execWasm (compileWasm expr) { state with stack := vs } = .ok final ∧
      final.stack = encodeVal value :: vs := by
  have startsAligned : FrameAligned store { state with stack := vs } := aligned
  obtain ⟨final, runs, stack, _, _, _, _⟩ := wasm_refines_evalErased evaluated startsAligned space
  exact ⟨final, runs, stack⟩

/-- The target trace suffix corresponds to the same source run as its
    value, sink audit, live caller-frame preservation, and consumption journal. -/
theorem checked_source_to_wasm_sound
    (compiled : compileChecked budget input expr = .ok (ty, output, erased))
    (typed : StateTyped store ledger input) (aligned : FrameAligned store.erase state)
    (space : frameDepth erased ≤ state.sp) :
    ∃ result final, eval expr store ledger = .ok result ∧
      execWasm (compileWasm erased) state = .ok final ∧
      final.stack = encodeVal result.value.erase :: state.stack ∧
      final.trace = state.trace ++ result.trace ∧ final.sp = state.sp ∧
      final.memory.length = state.memory.length ∧
      (∀ address, state.sp ≤ address → final.memory[address]? = state.memory[address]?) ∧
      (∀ event ∈ final.trace.drop state.trace.length, event.effect ∈ budget) ∧
      (∀ entry ∈ result.audit, entry.effect.isSink = true → entry.argument.type.secret = false) ∧
      (output.NoLiveMust → ty.copyable = true →
        ∃ consumed, ledger.next ≤ result.ledger.next ∧
          result.ledger.spent = consumed ++ ledger.spent ∧
          ∀ id, consumed.count id =
            if id < ledger.next then Store.owns id store
            else if id < result.ledger.next then 1 else 0) := by
  obtain ⟨result, runs, erasedRuns, permits, safe, conserved⟩ := compile_checked_sound compiled typed
  obtain ⟨final, wasmRuns, stack, trace, sp, len, preserved⟩ :=
    wasm_refines_evalErased erasedRuns aligned space
  refine ⟨result, final, runs, wasmRuns, stack, trace, sp, len, preserved, ?_, safe, conserved⟩
  simpa [trace] using permits

end SAL.Codegen
