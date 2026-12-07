import SAL.Unified.BodyEditWF

namespace SAL.Unified

/-- Result of attempting a two-phase staged hot-swap for a proposed symbol edit. -/
structure ContractSwapOutcome where
  fault : Option UnifiedFault
  system : UnifiedSystem

/-- Stage `runtimeContract updated.contract` for `id`, validate key alignment (`updated.id = id`)
    and `tryCommitStagedSwap`, and on contract match run `applyBodyEditSwap`; on any failure
    atomically roll back so `UnifiedWellFormed` is unconditionally preserved. -/
def attemptContractEditSwap (codec : ContractCodec) (exprOf : Sace.Body → Budget × Expr)
    (sys : UnifiedSystem) (id : Sace.SymId) (updated : Sace.Symbol)
    (candidateCode : HotSwap.CodeId) (allocOk : Bool) : ContractSwapOutcome :=
  if updated.id ≠ id then ⟨some (.swapFault .unknownSymbol), sys⟩
  else match HotSwap.stageSwap sys.runtime id candidateCode
      (runtimeContract updated.contract) allocOk with
    | .error fault => ⟨some (.swapFault fault), sys⟩
    | .ok staged =>
        match HotSwap.tryCommitStagedSwap staged with
        | .error fault => ⟨some (.swapFault fault), { sys with runtime := HotSwap.rollbackSwap staged }⟩
        | .ok _ =>
            match applyBodyEditSwap codec exprOf sys id updated candidateCode allocOk with
            | .ok nextSys => ⟨none, nextSys⟩
            | .error fault => ⟨some fault, { sys with runtime := HotSwap.rollbackSwap staged }⟩

private theorem rollback_preserves_unifiedWF {codec : ContractCodec}
    {exprOf : Sace.Body → Budget × Expr} {sys : UnifiedSystem} {id : Sace.SymId}
    {candidateCode : HotSwap.CodeId} {candContract : HotSwap.Contract} {allocOk : Bool}
    {staged : HotSwap.StagedSwap} (wf : UnifiedWellFormed codec exprOf sys)
    (hStageOk : HotSwap.stageSwap sys.runtime id candidateCode candContract allocOk = .ok staged) :
    UnifiedWellFormed codec exprOf { sys with runtime := HotSwap.rollbackSwap staged } := by
  obtain ⟨hPages, hDisp, _, _, _, _, _, _, _, hRollRtWF⟩ := HotSwap.hotswap_atomic_rollback hStageOk
  refine ⟨wf.repoSound, wf.indexExact, wf.cacheSound, hRollRtWF wf.runtimeWF, ?_, ?_, ?_, ?_⟩
  · intro other e hD; rw [hDisp] at hD; exact wf.dispatchAligned other e hD
  · intro cid; rw [hPages cid]; exact wf.codeStoreExact cid
  · intro cid page hL; rw [hPages cid] at hL; exact wf.codeStoreLive cid page hL
  · intro other e hD; rw [hDisp] at hD; exact wf.dispatchArtifact other e hD

/-- Unconditional preservation: `attemptContractEditSwap` ALWAYS returns a `UnifiedWellFormed` system. -/
theorem attemptContractEditSwap_preserves_unifiedWF {codec : ContractCodec}
    {exprOf : Sace.Body → Budget × Expr} {sys : UnifiedSystem}
    (wf : UnifiedWellFormed codec exprOf sys) (id : Sace.SymId) (updated : Sace.Symbol)
    (candidateCode : HotSwap.CodeId) (allocOk : Bool) :
    UnifiedWellFormed codec exprOf
      (attemptContractEditSwap codec exprOf sys id updated candidateCode allocOk).system := by
  unfold attemptContractEditSwap
  by_cases hNe : updated.id ≠ id
  · simp [hNe, wf]
  · simp only [hNe, ↓reduceIte]
    cases hStage : HotSwap.stageSwap sys.runtime id candidateCode
        (runtimeContract updated.contract) allocOk with
    | error _ => exact wf
    | ok staged =>
      dsimp only; cases hCommit : HotSwap.tryCommitStagedSwap staged with
      | error _ => exact rollback_preserves_unifiedWF wf hStage
      | ok _ =>
        dsimp only; cases hBody : applyBodyEditSwap codec exprOf sys id updated candidateCode allocOk with
        | ok nextSys => exact applyBodyEditSwap_preserves_unifiedWF wf hBody
        | error _ => exact rollback_preserves_unifiedWF wf hStage

theorem attemptContractEditSwap_misaligned (codec : ContractCodec)
    (exprOf : Sace.Body → Budget × Expr) (sys : UnifiedSystem) (id : Sace.SymId)
    (updated : Sace.Symbol) (candidateCode : HotSwap.CodeId) (allocOk : Bool) (hNe : updated.id ≠ id) :
    attemptContractEditSwap codec exprOf sys id updated candidateCode allocOk =
      ⟨some (.swapFault .unknownSymbol), sys⟩ := by simp [attemptContractEditSwap, hNe]

theorem contractEdit_rollback_sound {codec : ContractCodec} {exprOf : Sace.Body → Budget × Expr}
    {sys : UnifiedSystem} {id : Sace.SymId} {entry : HotSwap.Entry} {updated : Sace.Symbol}
    {candidateCode : HotSwap.CodeId} (wf : UnifiedWellFormed codec exprOf sys)
    (dispatched : sys.runtime.dispatch[id]? = some entry)
    (updatedId : updated.id = id)
    (hMismatch : runtimeContract updated.contract ≠ entry.contract)
    (unusedCode : sys.runtime.codePages[candidateCode]? = none)
    (notFreed : candidateCode ∉ sys.runtime.freedCodes) :
    let candContract := runtimeContract updated.contract
    let outcome := attemptContractEditSwap codec exprOf sys id updated candidateCode true
    ∃ staged,
      HotSwap.stageSwap sys.runtime id candidateCode candContract true = .ok staged ∧
      HotSwap.tryCommitStagedSwap staged = .error .abiMismatch ∧
      outcome = ⟨some (.swapFault .abiMismatch), { sys with runtime := HotSwap.rollbackSwap staged }⟩ ∧
      outcome.system.repo = sys.repo ∧ outcome.system.cache = sys.cache ∧
      outcome.system.codeStore = sys.codeStore ∧
      let rolled := outcome.system.runtime
      (∀ cid : HotSwap.CodeId, rolled.codePages[cid]? = sys.runtime.codePages[cid]?) ∧
      rolled.codePages[candidateCode]? = none ∧ rolled.dispatch = sys.runtime.dispatch ∧
      rolled.activeCalls = sys.runtime.activeCalls ∧ rolled.epochPinCount = sys.runtime.epochPinCount ∧
      rolled.freedCodes = sys.runtime.freedCodes ∧ rolled.nextEpoch = sys.runtime.nextEpoch ∧
      rolled.mustStore = sys.runtime.mustStore ∧ rolled.consumedMust = sys.runtime.consumedMust ∧
      rolled.swapWork = sys.runtime.swapWork ∧
      HotSwap.mustLedger rolled = HotSwap.mustLedger sys.runtime ∧
      UnifiedWellFormed codec exprOf outcome.system := by
  let candContract := runtimeContract updated.contract
  obtain ⟨staged, hStageOk⟩ := HotSwap.stageSwap_exists_ok (state := sys.runtime) (symId := id)
    (codeId := candidateCode) (contract := candContract) rfl unusedCode notFreed
  have hCommitErr : HotSwap.tryCommitStagedSwap staged = .error .abiMismatch :=
    HotSwap.tryCommitStagedSwap_abiMismatch hStageOk dispatched hMismatch
  have hOutcome : attemptContractEditSwap codec exprOf sys id updated candidateCode true =
      ⟨some (.swapFault .abiMismatch), { sys with runtime := HotSwap.rollbackSwap staged }⟩ := by
    simp [attemptContractEditSwap, updatedId, candContract, hStageOk, hCommitErr]
  obtain ⟨hPages, hDisp, hAct, hPin, hFreed, hEpoch, hMust, hCons, hWork, _⟩ :=
    HotSwap.hotswap_atomic_rollback hStageOk
  have hRollWF := rollback_preserves_unifiedWF wf hStageOk
  refine ⟨staged, hStageOk, hCommitErr, hOutcome, by rw [hOutcome], by rw [hOutcome], by rw [hOutcome],
    by simpa [hOutcome] using hPages, by simpa [hOutcome] using (hPages candidateCode).trans unusedCode,
    by simpa [hOutcome] using hDisp, by simpa [hOutcome] using hAct, by simpa [hOutcome] using hPin,
    by simpa [hOutcome] using hFreed, by simpa [hOutcome] using hEpoch, by simpa [hOutcome] using hMust,
    by simpa [hOutcome] using hCons, by simpa [hOutcome] using hWork,
    by simp [hOutcome, HotSwap.mustLedger, hMust, hAct, hCons], by simpa [hOutcome] using hRollWF⟩

end SAL.Unified
