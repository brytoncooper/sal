import SAL.HotSwap.Swap

namespace SAL.HotSwap

theorem applySwap_success
    (success : applySwap state symId codeId contract allocOk = .ok next) :
    (∃ previous : Entry, state.dispatch[symId]? = some previous ∧ previous.contract = contract) ∧
    allocOk = true ∧ state.codePages[codeId]? = none ∧ codeId ∉ state.freedCodes ∧
    next = { state with
      dispatch := state.dispatch.insert symId ⟨contract, codeId, state.nextEpoch⟩
      codePages := state.codePages.insert codeId ⟨state.nextEpoch, symId, contract⟩
      nextEpoch := state.nextEpoch + 1
      swapWork := ⟨state.swapWork.pageAllocations + 1, state.swapWork.dispatchWrites + 1⟩ } :=
  applySwap_ok_iff.mp success

theorem applySwap_ok_of_guards
    (present : state.dispatch[symId]? = some existing)
    (sameContract : contract = existing.contract) (canAlloc : allocOk = true)
    (unused : state.codePages[codeId]? = none) (notFreed : codeId ∉ state.freedCodes) :
    applySwap state symId codeId contract allocOk =
      .ok (applySwapState state symId codeId contract allocOk) := by
  have hOk := applySwap_ok_iff.mpr
    ⟨⟨existing, present, sameContract.symm⟩, canAlloc, unused, notFreed, rfl⟩
  simp [applySwapState, hOk]

private theorem insertPage_keeps_live {state : RuntimeState} {codeId other : CodeId}
    {page newPage : CodePage} (unused : state.codePages[codeId]? = none)
    (live : state.codePages[other]? = some page) :
    (state.codePages.insert codeId newPage)[other]? = some page := by
  have different : codeId ≠ other := by
    rintro rfl; rw [unused] at live; contradiction
  simpa [Std.TreeMap.getElem?_insert, Nat.compare_eq_eq, different] using live

theorem applySwap_preserves (wellFormed : WellFormed state)
    (success : applySwap state symId codeId contract allocOk = .ok next) :
    WellFormed next ∧ mustLedger next = mustLedger state ∧ next.freedCodes = state.freedCodes := by
  obtain ⟨_, _, unused, notFreed, rfl⟩ := applySwap_success success
  have previous := wellFormed.codeSafe
  refine ⟨⟨⟨?_, ?_, ?_⟩, wellFormed.pinsExact, ?_, wellFormed.mustUnique, wellFormed.callIdsUnique⟩,
    rfl, rfl⟩
  · intro other entry lookup
    by_cases same : symId = other
    · subst other
      have entryEq : entry = ⟨contract, codeId, state.nextEpoch⟩ := by simpa using lookup.symm
      subst entry; simp [Entry.page]
    · have oldLookup : state.dispatch[other]? = some entry := by
        simpa [Std.TreeMap.getElem?_insert, Nat.compare_eq_eq, same] using lookup
      exact insertPage_keeps_live unused (previous.dispatchLive other entry oldLookup)
  · intro call member
    exact insertPage_keeps_live unused (previous.callsLive call member)
  · intro id page live
    by_cases same : codeId = id
    · subst id; exact notFreed
    · have oldLive : state.codePages[id]? = some page := by
        simpa [Std.TreeMap.getElem?_insert, Nat.compare_eq_eq, same] using live
      exact previous.liveDisjointFreed id page oldLive
  · intro id page live
    by_cases same : codeId = id
    · subst id
      have pageEq : page = ⟨state.nextEpoch, symId, contract⟩ := by simpa using live.symm
      subst page; exact Nat.lt_succ_self _
    · have oldLive : state.codePages[id]? = some page := by
        simpa [Std.TreeMap.getElem?_insert, Nat.compare_eq_eq, same] using live
      exact Nat.lt_succ_of_lt (wellFormed.freshEpoch id page oldLive)

theorem hotswap_o1_contract_preserving (wellFormed : WellFormed state)
    (success : applySwap state symId codeId contract allocOk = .ok next) :
    (∃ previous : Entry, state.dispatch[symId]? = some previous ∧ previous.contract = contract) ∧
    next.dispatch[symId]? = some ⟨contract, codeId, state.nextEpoch⟩ ∧
    (∀ other, other ≠ symId → next.dispatch[other]? = state.dispatch[other]?) ∧
    next.codePages[codeId]? = some ⟨state.nextEpoch, symId, contract⟩ ∧
    (∀ other, other ≠ codeId → next.codePages[other]? = state.codePages[other]?) ∧
    next.activeCalls = state.activeCalls ∧ WellFormed next ∧
    next.swapWork.pageAllocations = state.swapWork.pageAllocations + 1 ∧
    next.swapWork.dispatchWrites = state.swapWork.dispatchWrites + 1 := by
  have hWF := (applySwap_preserves wellFormed success).1
  obtain ⟨previous, _, _, _, rfl⟩ := applySwap_success success
  refine ⟨previous, by simp, ?_, by simp, ?_, rfl, hWF, rfl, rfl⟩
  · intro other different
    simp [Std.TreeMap.getElem?_insert, Ne.symm different]
  · intro other different
    simp [Std.TreeMap.getElem?_insert, Ne.symm different]

end SAL.HotSwap
