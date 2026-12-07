import SAL.Unified.ExampleWF

namespace SAL.Unified.Examples

/-- Concrete instantiation of Theorem 1 (`unified_body_edit_hotswap_sound`) on a body edit
    of symbol 0 (`sym0BodyV1` to `sym0BodyV2`) installed onto fresh code page 20. -/
theorem unified_body_edit_witness :
    let newRepo := initialRepo.applyEdit 0 (some sym0V2)
    let nextRt := HotSwap.applySwapState initialRuntime 0 20 (runtimeContract sym0V2.contract) true
    let nextSys : UnifiedSystem :=
      ⟨newRepo, initialCache.insert (Sace.contentKey newRepo.contracts sym0V2) (some (some art0V2)),
        nextRt, initialCodeStore.insert 20 art0V2⟩
    (Sace.workSet initialRepo newRepo [0]).toList = [0] ∧
    (Sace.compileWorkSet (emitCompiled sampleCodec sampleExprOf) initialCache
      initialRepo newRepo [0]).length = 1 ∧
    Sace.RepoSound newRepo ∧ newRepo.IndexExact ∧
    Complexity.workSetPipelineWork (fun sym => let (b, e) := sampleExprOf sym.body; (b, [], e))
      initialRepo newRepo [0] ≤ 5 * expr0V2.size ∧
    art0V2.peakDepth ≤ expr0V2.size ∧
    applyBodyEditSwap sampleCodec sampleExprOf initialUnified 0 sym0V2 20 true = .ok nextSys ∧
    UnifiedWellFormed sampleCodec sampleExprOf nextSys ∧
    (∃ retired, HotSwap.retireCode nextSys.runtime 10 = .ok retired ∧
      UnifiedWellFormed sampleCodec sampleExprOf
        { nextSys with runtime := retired, codeStore := nextSys.codeStore.erase 10 } ∧
      (nextSys.codeStore.erase 10)[10]? = none) ∧
    nextSys.runtime.dispatch[0]? = some ⟨runtimeContract sym0V2.contract, 20, 2⟩ ∧
    nextSys.codeStore[20]? = some art0V2 ∧
    ArtifactConforms sampleCodec sym0V2.contract art0V2 ∧
    ArtifactExecSound art0V2 := by
  obtain ⟨hWork, hLen, _, hRepoSound, hExact, hLin, hDepth, hPipe, _, _, _, hNextWF,
    _, _, _, _, _, hReclaim, _, hDisp, hStore, _, hConf, hExec⟩ :=
    unified_body_edit_hotswap_sound (codec := sampleCodec) (exprOf := sampleExprOf)
      (sys := initialUnified) (id := 0) (entry := entry0) (before := sym0V1) (body := sym0BodyV2)
      (budget := []) (expr := expr0V2) (ty := .unitTy "Psi" .i64) (erased := SAL.erase expr0V2)
      (candidateCode := 20) initialUnified_wellFormed rfl rfl rfl rfl expr0V2_compiled
      ⟨rfl, rfl⟩ rfl (by simp [initialUnified, initialRuntime])
  obtain ⟨retired, hRet, hRetWF, _, hErased, _⟩ := hReclaim rfl
  exact ⟨hWork, hLen, hRepoSound, hExact, hLin, hDepth, hPipe, hNextWF,
    ⟨retired, hRet, hRetWF, hErased⟩, hDisp, hStore, hConf, hExec⟩

/-- Negative regressions: injective `ContractCodec` forbids aliasing distinct types/effects, and
    `evilBody` is rejected by both `applyBodyEditSwap` and `attemptContractEditSwap` (with rollback). -/
theorem unified_evil_body_rejected :
    (∀ c : ContractCodec, c.tyId (.unitTy "Other" .i64) ≠ c.tyId (.unitTy "Psi" .i64) ∧
      c.effId .net ≠ c.effId .log) ∧
    Sace.checkSymbol initialRepo.contracts evilSym = true ∧
    emitCompiled sampleCodec sampleExprOf (Sace.contentKey initialRepo.contracts evilSym) = none ∧
    applyBodyEditSwap sampleCodec sampleExprOf initialUnified 0 evilSym 20 true =
      .error .compileRejected ∧
    let evilOut := attemptContractEditSwap sampleCodec sampleExprOf initialUnified 0 evilSym 20 true
    evilOut.fault = some .compileRejected ∧ UnifiedWellFormed sampleCodec sampleExprOf evilOut.system ∧
    evilOut.system.runtime.codePages[20]? = none ∧ evilOut.system.codeStore[20]? = none :=
  ⟨fun c => ⟨fun h => absurd (c.tyId_inj h) (by decide), fun h => absurd (c.effId_inj h) (by decide)⟩, rfl, rfl, rfl,
    rfl, attemptContractEditSwap_preserves_unifiedWF initialUnified_wellFormed 0 evilSym 20 true,
    rfl, rfl⟩

/-- Concrete instantiation of Theorem 2 (`unified_contract_edit_rollback_and_impact`) on a
    contract-breaking edit (`sym0Breaking`), misaligned-ID rejection, and matching-contract edit
    (`sym0V2`) proving `attemptContractEditSwap` always preserves `UnifiedWellFormed` & `codeStore`. -/
theorem unified_contract_edit_witness :
    let candContract := runtimeContract sym0Breaking.contract
    let newRepo := initialRepo.applyEdit 0 (some sym0Breaking)
    let outcome := attemptContractEditSwap sampleCodec sampleExprOf initialUnified 0 sym0Breaking 20 true
    let okOut := attemptContractEditSwap sampleCodec sampleExprOf initialUnified 0 sym0V2 20 true
    HotSwap.applySwap initialRuntime 0 20 candContract true = .error .abiMismatch ∧
    (∃ staged,
      HotSwap.stageSwap initialRuntime 0 20 candContract true = .ok staged ∧
      HotSwap.tryCommitStagedSwap staged = .error .abiMismatch ∧
      outcome = ⟨some (.swapFault .abiMismatch), { initialUnified with runtime := HotSwap.rollbackSwap staged }⟩ ∧
      UnifiedWellFormed sampleCodec sampleExprOf outcome.system) ∧
    newRepo.contracts 0 = some sym0BreakingContract ∧
    newRepo.IndexExact ∧
    (Sace.workSet initialRepo newRepo [0]).size ≤
      (Std.TreeSet.ofList [0]).size + (Sace.directReverseDeps initialRepo newRepo [0]).size ∧
    attemptContractEditSwap sampleCodec sampleExprOf initialUnified 0 sym0Misaligned 20 true =
      ⟨some (.swapFault .unknownSymbol), initialUnified⟩ ∧
    okOut.fault = none ∧ UnifiedWellFormed sampleCodec sampleExprOf okOut.system ∧
    okOut.system.codeStore[20]? = some art0V2 ∧
    okOut.system.runtime.dispatch[0]? = some ⟨runtimeContract sym0V2.contract, 20, 2⟩ := by
  obtain ⟨_, hDirect, ⟨staged, hStage, hCommit, hOut, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRollWF⟩,
    hNewC, _, hIndex, hSize, _, _⟩ :=
    unified_contract_edit_rollback_and_impact (codec := sampleCodec) (exprOf := sampleExprOf)
      (sys := initialUnified) (id := 0) (entry := entry0) (before := sym0V1) (updated := sym0Breaking)
      (candidateCode := 20) initialUnified_wellFormed rfl rfl rfl (by intro h; cases h) rfl
      (by simp [initialUnified, initialRuntime])
  exact ⟨hDirect, ⟨staged, hStage, hCommit, hOut, hRollWF⟩, hNewC, hIndex, hSize, rfl,
    rfl, attemptContractEditSwap_preserves_unifiedWF initialUnified_wellFormed 0 sym0V2 20 true,
    rfl, rfl⟩

/-- Concrete instantiation of Theorem 3 (`unified_execute_and_retire_sound`) on `initialUnified`. -/
theorem unified_execute_and_retire_witness :
    HotSwap.executeCode initialRuntime 10 = .ok (entry0.page 0) ∧
    ArtifactConforms sampleCodec sym0Contract art0V1 ∧ ArtifactExecSound art0V1 ∧
    HotSwap.executeCode initialRuntime 11 = .ok (entry1.page 1) ∧
    ArtifactConforms sampleCodec sym1Contract art1 ∧ ArtifactExecSound art1 := by
  obtain ⟨hDisp, _, _, _⟩ := unified_execute_and_retire_sound initialUnified_wellFormed
  obtain ⟨hE0, s0, a0, hL0, hS0, _, _, hC0, hX0⟩ := hDisp 0 entry0 rfl
  obtain ⟨hE1, s1, a1, hL1, hS1, _, _, hC1, hX1⟩ := hDisp 1 entry1 rfl
  have hs0 : s0 = sym0V1 := Option.some.inj hL0.symm; subst hs0
  have hs1 : s1 = sym1 := Option.some.inj hL1.symm; subst hs1
  have ha0 : a0 = art0V1 := Option.some.inj hS0.symm; subst ha0
  have ha1 : a1 = art1 := Option.some.inj hS1.symm; subst ha1
  exact ⟨hE0, hC0, hX0, hE1, hC1, hX1⟩

end SAL.Unified.Examples
