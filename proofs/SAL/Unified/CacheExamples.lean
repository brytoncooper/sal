import SAL.Unified.LifecycleExamples

namespace SAL.Unified.Examples

/-- Cache-hit witness: re-applying `sym0BodyV1` against the warmed `initialCache` performs `0`
    fresh compiles (`compileAt.2 = 0`, `cachedWorkSetPipelineWork = 0`) while still installing
    `art0V1` cleanly and preserving `UnifiedWellFormed`. -/
theorem unified_cache_hit_witness :
    let revRepo := initialRepo.applyEdit 0 (some sym0V1)
    let symOf : Sace.Symbol → Budget × Context × Expr :=
      fun sym => let (b, e) := sampleExprOf sym.body; (b, [], e)
    Sace.compileAt (emitCompiled sampleCodec sampleExprOf) initialCache revRepo 0 =
      (some (some art0V1), 0) ∧
    Complexity.cachedWorkSetPipelineWork (emitCompiled sampleCodec sampleExprOf)
      initialCache symOf initialRepo revRepo [0] = 0 ∧
    ∃ nextSys,
      applyBodyEditSwap sampleCodec sampleExprOf initialUnified 0 sym0V1 20 true = .ok nextSys ∧
      UnifiedWellFormed sampleCodec sampleExprOf nextSys ∧
      nextSys.codeStore[20]? = some art0V1 := by
  obtain ⟨_, _, _, _, _, _, _, hPipe, _, _, _, hNextWF, _, _, _, _, _, _, _, _, hStore, _, _, _⟩ :=
    unified_body_edit_hotswap_sound (codec := sampleCodec) (exprOf := sampleExprOf)
      (sys := initialUnified) (id := 0) (entry := entry0) (before := sym0V1) (body := sym0BodyV1)
      (budget := []) (expr := expr0V1) (ty := .unitTy "Psi" .i64) (erased := SAL.erase expr0V1)
      (candidateCode := 20) initialUnified_wellFormed rfl rfl rfl rfl expr0V1_compiled
      ⟨rfl, rfl⟩ rfl (by simp [initialUnified, initialRuntime])
  have hHit : Sace.compileAt (emitCompiled sampleCodec sampleExprOf) initialCache
      (initialRepo.applyEdit 0 (some sym0V1)) 0 = (some (some art0V1), 0) := rfl
  have hZeroWork := (Complexity.cache_hit_zero_compile_work
    (emitCompiled sampleCodec sampleExprOf) initialCache
    (fun sym => let (b, e) := sampleExprOf sym.body; (b, [], e))
    (id := 0) (before := sym0V1) (body := sym0BodyV1)
    initialRepo_sound (Sace.fromSymbols_indexExact (by simp [sym0V1, sym1])) rfl rfl
    (compileClosed_to_checked expr0V1_compiled).1).1 (congrArg Prod.snd hHit)
  exact ⟨hHit, hZeroWork, ⟨_, hPipe, hNextWF, hStore⟩⟩

example : (Sace.workSet initialRepo (initialRepo.applyEdit 0 (some sym0V2)) [0]).toList = [0] := rfl
example : (Sace.workSet initialRepo (initialRepo.applyEdit 0 (some sym0Breaking)) [0]).toList = [0, 1] := rfl
example : Codegen.Wasm.execWasm art0V2.wasm { memory := [.i32 0, .i64 99], sp := 1 } =
    .ok { stack := [.i64 42], memory := [.i64 20, .i64 99], sp := 1, trace := [] } := rfl
example : Codegen.Wasm.execWasm art1.wasm { memory := [.i32 0, .i32 0, .i64 77], sp := 2 } =
    .ok { stack := [.i32 2], memory := [.i32 2, .i32 2, .i64 77], sp := 2, trace := [⟨.log, .number 7⟩] } := by
  simp [art1, expr1, SAL.erase, Codegen.compileWasm, Codegen.Wasm.execWasm,
    Codegen.Wasm.execInstr, Codegen.Wasm.pushFrame, Codegen.Wasm.popFrame,
    Codegen.Wasm.enterFrameAt, Codegen.Wasm.decodeVal, Codegen.Wasm.unitWord,
    Bind.bind, Except.bind]

end SAL.Unified.Examples
