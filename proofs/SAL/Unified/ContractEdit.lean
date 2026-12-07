import SAL.Unified.ContractEditAux

namespace SAL.Unified

/-- Theorem 2: Contract-Breaking Edit Atomic Rollback + Key-Aligned Exact Impact.
    For a key-aligned edit (`updated.id = id`, `updated.contract ≠ before.contract`),
    `attemptContractEditSwap` rejects `.abiMismatch` and atomically rolls back the entire
    `UnifiedSystem`, while `newRepo := sys.repo.applyEdit id (some updated)` records
    `newRepo.contracts id = some updated.contract` and keeps every symbol outside `workSet`
    sound with unchanged cached artifacts. -/
theorem unified_contract_edit_rollback_and_impact {codec : ContractCodec}
    {exprOf : Sace.Body → Budget × Expr} {sys : UnifiedSystem} {id : Sace.SymId}
    {entry : HotSwap.Entry} {before updated : Sace.Symbol} {candidateCode : HotSwap.CodeId}
    (wf : UnifiedWellFormed codec exprOf sys)
    (dispatched : sys.runtime.dispatch[id]? = some entry)
    (oldLookup : sys.repo.lookup id = some before)
    (updatedId : updated.id = id)
    (contractChanged : updated.contract ≠ before.contract)
    (unusedCode : sys.runtime.codePages[candidateCode]? = none)
    (notFreed : candidateCode ∉ sys.runtime.freedCodes) :
    let candContract := runtimeContract updated.contract
    let newRepo : Sace.Repo := sys.repo.applyEdit id (some updated)
    let outcome := attemptContractEditSwap codec exprOf sys id updated candidateCode true
    candContract ≠ entry.contract ∧
    HotSwap.applySwap sys.runtime id candidateCode candContract true = .error .abiMismatch ∧
    (∃ staged,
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
      UnifiedWellFormed codec exprOf outcome.system) ∧
    newRepo.contracts id = some updated.contract ∧
    newRepo.contracts id ≠ sys.repo.contracts id ∧
    newRepo.IndexExact ∧
    (Sace.workSet sys.repo newRepo [id]).size ≤
      (Std.TreeSet.ofList [id]).size + (Sace.directReverseDeps sys.repo newRepo [id]).size ∧
    Sace.incrementalArtifacts (emitCompiled codec exprOf) sys.cache
      (Sace.fullArtifacts (emitCompiled codec exprOf) sys.repo) sys.repo newRepo [id] =
      Sace.fullArtifacts (emitCompiled codec exprOf) newRepo ∧
    (∀ other, other ∉ Sace.workSet sys.repo newRepo [id] →
      newRepo.checkAt other = true ∧ newRepo.lookup other = sys.repo.lookup other ∧
      (∀ sym, newRepo.lookup other = some sym →
        Sace.checkSymbol newRepo.contracts sym = Sace.checkSymbol sys.repo.contracts sym) ∧
      Sace.fullArtifacts (emitCompiled codec exprOf) newRepo other =
        Sace.fullArtifacts (emitCompiled codec exprOf) sys.repo other) := by
  obtain ⟨sym0, hSym0, hSymId, hContractEq⟩ := wf.dispatchAligned id entry dispatched
  have hBeforeEq : sym0 = before := Option.some.inj (hSym0.symm.trans oldLookup); subst hBeforeEq
  let candContract := runtimeContract updated.contract
  let newRepo : Sace.Repo := sys.repo.applyEdit id (some updated)
  have hMismatch : candContract ≠ entry.contract := by
    rw [hContractEq]; exact runtimeContract_ne_of_ne contractChanged
  have hDirectErr := HotSwap.applySwap_abiMismatch (candidateCode := candidateCode)
    (allocOk := true) dispatched hMismatch
  have hRollback := contractEdit_rollback_sound wf dispatched updatedId hMismatch unusedCode notFreed
  have hNewContract : newRepo.contracts id = some updated.contract := by
    simp [newRepo, Sace.Repo.contracts, Sace.applyEdit_lookup_self, updatedId]
  have hContractNe : newRepo.contracts id ≠ sys.repo.contracts id := by
    have hOldC : sys.repo.contracts id = some sym0.contract := by
      simp [Sace.Repo.contracts, oldLookup, hSymId]
    rw [hNewContract, hOldC]; intro h; exact contractChanged (Option.some.inj h)
  have hCovered := Sace.applyEdit_covered sys.repo id (some updated)
  have hIndex := Sace.applyEdit_preserves_indexExact wf.indexExact id (some updated)
  obtain ⟨hSize, hOutside⟩ := Sace.contract_edit_exact_impact wf.repoSound hCovered hIndex
  have hIncEq := Sace.incremental_artifacts_eq_full wf.cacheSound hCovered hIndex
  refine ⟨hMismatch, hDirectErr, hRollback, hNewContract, hContractNe, hIndex, hSize, hIncEq, ?_⟩
  intro other hOut
  obtain ⟨hChk, hSymChk⟩ := hOutside other hOut
  have hLookup := (Sace.inputs_outside hCovered hIndex hOut).1
  have hArt : Sace.fullArtifacts (emitCompiled codec exprOf) newRepo other =
      Sace.fullArtifacts (emitCompiled codec exprOf) sys.repo other := by
    simpa [Sace.incrementalArtifacts, hOut] using (congrFun hIncEq other).symm
  exact ⟨hChk, hLookup, hSymChk, hArt⟩

end SAL.Unified
