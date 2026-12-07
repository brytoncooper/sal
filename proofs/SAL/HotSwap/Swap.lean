import SAL.HotSwap.State

namespace SAL.HotSwap

/-- Phase-1 staged swap holding only the post-allocation state (no saved pre-state). -/
structure StagedSwap where
  private mk ::
  symId : SymId
  codeId : CodeId
  contract : Contract
  epoch : Epoch
  stagedState : RuntimeState

/-- Phase 1: tentatively install the candidate code page and advance epoch and work counters. -/
def stageSwap (state : RuntimeState) (symId : SymId) (candidateCode : CodeId)
    (candidateContract : Contract) (allocOk : Bool) : Except SwapFault StagedSwap :=
  if !allocOk then .error .oomCodeAlloc
  else if state.codePages[candidateCode]?.isSome || state.freedCodes.contains candidateCode then
    .error .codeIdInUse
  else
    let epoch := state.nextEpoch
    .ok ⟨symId, candidateCode, candidateContract, epoch, { state with
      codePages := state.codePages.insert candidateCode ⟨epoch, symId, candidateContract⟩
      nextEpoch := epoch + 1
      swapWork := { state.swapWork with pageAllocations := state.swapWork.pageAllocations + 1 } }⟩

/-- Phase 2 (commit): internal helper; external callers must go through `tryCommitStagedSwap`. -/
private def commitStagedSwap (staged : StagedSwap) : RuntimeState :=
  { staged.stagedState with
    dispatch := staged.stagedState.dispatch.insert staged.symId ⟨staged.contract, staged.codeId, staged.epoch⟩
    swapWork := { staged.stagedState.swapWork with dispatchWrites := staged.stagedState.swapWork.dispatchWrites + 1 } }

/-- Phase 2 (rollback): undo the tentative code page insertion, epoch bump, and work counter. -/
def rollbackSwap (staged : StagedSwap) : RuntimeState :=
  { staged.stagedState with
    codePages := staged.stagedState.codePages.erase staged.codeId
    nextEpoch := staged.stagedState.nextEpoch - 1
    swapWork := { staged.stagedState.swapWork with pageAllocations := staged.stagedState.swapWork.pageAllocations - 1 } }

/-- Validate symbol presence and ABI contract on a staged swap before committing. -/
def tryCommitStagedSwap (staged : StagedSwap) : Except SwapFault RuntimeState :=
  if staged.stagedState.codePages[staged.codeId]? !=
      some ⟨staged.epoch, staged.symId, staged.contract⟩ then .error .unknownCode
  else match staged.stagedState.dispatch[staged.symId]? with
  | none => .error .unknownSymbol
  | some existing =>
    if staged.contract ≠ existing.contract then .error .abiMismatch
    else .ok (commitStagedSwap staged)

/-- Internal installer; callers must go through guarded `applySwap` or `tryCommitStagedSwap`. -/
private def installSwap (state : RuntimeState) (symId : SymId) (codeId : CodeId)
    (contract : Contract) : RuntimeState :=
  { state with
    dispatch := state.dispatch.insert symId ⟨contract, codeId, state.nextEpoch⟩
    codePages := state.codePages.insert codeId ⟨state.nextEpoch, symId, contract⟩
    nextEpoch := state.nextEpoch + 1
    swapWork := ⟨state.swapWork.pageAllocations + 1, state.swapWork.dispatchWrites + 1⟩ }

def applySwap (state : RuntimeState) (symId : SymId) (candidateCode : CodeId)
    (candidateContract : Contract) (allocOk : Bool) : Except SwapFault RuntimeState :=
  match state.dispatch[symId]? with
  | none => .error .unknownSymbol
  | some existing =>
    if candidateContract ≠ existing.contract then .error .abiMismatch
    else if !allocOk then .error .oomCodeAlloc
    else if state.codePages[candidateCode]?.isSome || state.freedCodes.contains candidateCode then
      .error .codeIdInUse
    else .ok (installSwap state symId candidateCode candidateContract)

def applySwapState (state : RuntimeState) (symId : SymId) (candidateCode : CodeId)
    (candidateContract : Contract) (allocOk : Bool) : RuntimeState :=
  match applySwap state symId candidateCode candidateContract allocOk with | .ok next => next | .error _ => state

def retireCode (state : RuntimeState) (codeId : CodeId) : Except SwapFault RuntimeState :=
  if codeId ∈ state.freedCodes then .error .doubleFreeCode
  else match state.codePages[codeId]? with
    | none => .error .unknownCode
    | some page =>
      if state.dispatch[page.symId]?.map Entry.codeId == some codeId || state.epochPinCount page.epoch != 0 then
        .error .prematureRetire
      else .ok { state with codePages := state.codePages.erase codeId, freedCodes := state.freedCodes.insert codeId }

theorem applySwap_ok_iff :
    applySwap state symId codeId contract allocOk = .ok next ↔
    (∃ prev : Entry, state.dispatch[symId]? = some prev ∧ prev.contract = contract) ∧
    allocOk = true ∧ state.codePages[codeId]? = none ∧ codeId ∉ state.freedCodes ∧
    next = { state with
      dispatch := state.dispatch.insert symId ⟨contract, codeId, state.nextEpoch⟩
      codePages := state.codePages.insert codeId ⟨state.nextEpoch, symId, contract⟩
      nextEpoch := state.nextEpoch + 1
      swapWork := ⟨state.swapWork.pageAllocations + 1, state.swapWork.dispatchWrites + 1⟩ } := by
  unfold applySwap installSwap
  cases hD : state.dispatch[symId]? with
  | none => simp
  | some prev =>
    by_cases hC : contract = prev.contract
    · subst hC; cases allocOk with
      | false => simp
      | true => cases hP : state.codePages[codeId]? <;> by_cases hF : codeId ∈ state.freedCodes <;> simp [hF]; exact eq_comm
    · simp [hC, Ne.symm hC]

theorem tryCommitStagedSwap_eq_applySwap
    (h : stageSwap state symId codeId contract allocOk = .ok staged) :
    tryCommitStagedSwap staged = applySwap state symId codeId contract allocOk := by
  unfold stageSwap at h; cases allocOk with
  | false => simp at h
  | true =>
    cases hP : state.codePages[codeId]? <;> by_cases hF : codeId ∈ state.freedCodes
    all_goals simp [hP, hF] at h
    cases h; simp only [tryCommitStagedSwap, applySwap, commitStagedSwap, installSwap, hP,
      Std.TreeMap.getElem?_insert_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Bool.false_or]
    cases state.dispatch[symId]? with | none => rfl | some e => by_cases hC : contract = e.contract <;> simp [hC, hF]

end SAL.HotSwap
