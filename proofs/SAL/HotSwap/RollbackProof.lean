import SAL.HotSwap.SwapProof

namespace SAL.HotSwap

theorem applySwap_unknownSymbol (missing : state.dispatch[symId]? = none) :
    applySwap state symId candidateCode candidateContract allocOk = .error .unknownSymbol := by
  simp [applySwap, missing]

theorem applySwap_abiMismatch (present : state.dispatch[symId]? = some existing)
    (mismatch : candidateContract ≠ existing.contract) :
    applySwap state symId candidateCode candidateContract allocOk = .error .abiMismatch := by
  simp [applySwap, present, mismatch]

theorem applySwap_oom (present : state.dispatch[symId]? = some existing)
    (sameContract : candidateContract = existing.contract) (noMem : allocOk = false) :
    applySwap state symId candidateCode candidateContract allocOk = .error .oomCodeAlloc := by
  simp [applySwap, present, sameContract, noMem]

theorem applySwap_codeIdInUse (present : state.dispatch[symId]? = some existing)
    (sameContract : candidateContract = existing.contract) (canAlloc : allocOk = true)
    (inUse : candidateCode ∈ state.codePages ∨ candidateCode ∈ state.freedCodes) :
    applySwap state symId candidateCode candidateContract allocOk = .error .codeIdInUse := by
  simp [applySwap, present, sameContract, canAlloc]
  intro notLive; exact inUse.resolve_left notLive

theorem applySwapState_error
    (failure : applySwap state symId codeId contract allocOk = .error fault) :
    applySwapState state symId codeId contract allocOk = state := by
  simp [applySwapState, failure]

theorem stageSwap_ok (stagedOk : stageSwap state symId codeId contract allocOk = .ok staged) :
    allocOk = true ∧ state.codePages[codeId]? = none ∧ codeId ∉ state.freedCodes ∧
    staged.symId = symId ∧ staged.codeId = codeId ∧ staged.contract = contract ∧
    staged.epoch = state.nextEpoch ∧
    staged.stagedState = { state with
      codePages := state.codePages.insert codeId ⟨state.nextEpoch, symId, contract⟩
      nextEpoch := state.nextEpoch + 1
      swapWork := { state.swapWork with pageAllocations := state.swapWork.pageAllocations + 1 } } := by
  unfold stageSwap at stagedOk
  split at stagedOk; · contradiction
  next okAlloc =>
    split at stagedOk; · contradiction
    next unused =>
      have free : ¬codeId ∈ state.codePages ∧ codeId ∉ state.freedCodes := by simpa using unused
      have noneLive : state.codePages[codeId]? = none := by
        cases live : state.codePages[codeId]? with
        | none => rfl
        | some _ => exact False.elim (free.1 (Std.TreeMap.getElem?_eq_some_iff.mp live).1)
      cases stagedOk
      exact ⟨by simpa using okAlloc, noneLive, free.2, rfl, rfl, rfl, rfl, rfl⟩

theorem stageSwap_exists_ok (canAlloc : allocOk = true)
    (unused : state.codePages[codeId]? = none) (notFreed : codeId ∉ state.freedCodes) :
    ∃ staged, stageSwap state symId codeId contract allocOk = .ok staged := by
  cases h : stageSwap state symId codeId contract allocOk with
  | ok staged => exact ⟨staged, rfl⟩
  | error _ => simp [stageSwap, canAlloc, unused, notFreed] at h

theorem tryCommitStagedSwap_unknownCode
    (missing : staged.stagedState.codePages[staged.codeId]? ≠
      some ⟨staged.epoch, staged.symId, staged.contract⟩) :
    tryCommitStagedSwap staged = .error .unknownCode := by
  simp [tryCommitStagedSwap, bne_iff_ne, missing]

theorem tryCommitStagedSwap_ok
    (stagedOk : stageSwap state symId codeId contract allocOk = .ok staged)
    (present : state.dispatch[symId]? = some existing) (sameContract : contract = existing.contract) :
    tryCommitStagedSwap staged = .ok (applySwapState state symId codeId contract allocOk) := by
  obtain ⟨canAlloc, unused, notFreed, _⟩ := stageSwap_ok stagedOk
  rw [tryCommitStagedSwap_eq_applySwap stagedOk]
  exact applySwap_ok_of_guards present sameContract canAlloc unused notFreed

theorem tryCommitStagedSwap_unknownSymbol
    (stagedOk : stageSwap state symId codeId contract allocOk = .ok staged)
    (missing : state.dispatch[symId]? = none) :
    tryCommitStagedSwap staged = .error .unknownSymbol := by
  rw [tryCommitStagedSwap_eq_applySwap stagedOk]; exact applySwap_unknownSymbol missing

theorem tryCommitStagedSwap_abiMismatch
    (stagedOk : stageSwap state symId codeId contract allocOk = .ok staged)
    (present : state.dispatch[symId]? = some existing) (mismatch : contract ≠ existing.contract) :
    tryCommitStagedSwap staged = .error .abiMismatch := by
  rw [tryCommitStagedSwap_eq_applySwap stagedOk]; exact applySwap_abiMismatch present mismatch

/-- Rolling back a Phase-1 staged swap undoes all tentative mutations and restores well-formedness. -/
theorem hotswap_atomic_rollback
    (stagedOk : stageSwap state symId codeId contract allocOk = .ok staged) :
    let rolled := rollbackSwap staged
    (∀ id : CodeId, rolled.codePages[id]? = state.codePages[id]?) ∧
    rolled.dispatch = state.dispatch ∧ rolled.activeCalls = state.activeCalls ∧
    rolled.epochPinCount = state.epochPinCount ∧ rolled.freedCodes = state.freedCodes ∧
    rolled.nextEpoch = state.nextEpoch ∧ rolled.mustStore = state.mustStore ∧
    rolled.consumedMust = state.consumedMust ∧ rolled.swapWork = state.swapWork ∧
    (WellFormed state → WellFormed rolled) := by
  obtain ⟨_, unused, _, _, hCode, _, _, hSt⟩ := stageSwap_ok stagedOk
  have pagesEq : ∀ id : CodeId, (rollbackSwap staged).codePages[id]? = state.codePages[id]? := by
    intro id; by_cases same : codeId = id
    · subst id; simp [rollbackSwap, hSt, hCode, unused]
    · simp [rollbackSwap, hSt, hCode, Std.TreeMap.getElem?_erase, Std.TreeMap.getElem?_insert, same]
  have workEq : (rollbackSwap staged).swapWork = state.swapWork := by
    cases hW : state.swapWork; simp [rollbackSwap, hSt, hW]
  refine ⟨pagesEq, by simp [rollbackSwap, hSt], by simp [rollbackSwap, hSt],
    by simp [rollbackSwap, hSt], by simp [rollbackSwap, hSt],
    by simp [rollbackSwap, hSt],
    by simp [rollbackSwap, hSt], by simp [rollbackSwap, hSt], workEq, ?_⟩
  intro wf
  refine ⟨⟨?_, ?_, ?_⟩, by simpa [rollbackSwap, hSt] using wf.pinsExact, ?_,
    by simpa [rollbackSwap, hSt, mustLedger] using wf.mustUnique,
    by simpa [rollbackSwap, hSt] using wf.callIdsUnique⟩
  · intro s entry lookup; rw [pagesEq entry.codeId]; exact wf.codeSafe.dispatchLive s entry (by simpa [rollbackSwap, hSt] using lookup)
  · intro call member; rw [pagesEq call.codeId]; exact wf.codeSafe.callsLive call (by simpa [rollbackSwap, hSt] using member)
  · intro id page live; rw [pagesEq id] at live; simpa [rollbackSwap, hSt] using wf.codeSafe.liveDisjointFreed id page live
  · intro id page live; rw [pagesEq id] at live; simpa [rollbackSwap, hSt] using wf.freshEpoch id page live

end SAL.HotSwap
