import SAL.HotSwap.Calls
import SAL.HotSwap.Swap

namespace SAL.HotSwap

theorem retireCode_preserves (wellFormed : WellFormed state)
    (success : retireCode state codeId = .ok next) :
    WellFormed next ∧ (mustLedger state).Perm (mustLedger next) ∧
    (∀ id ∈ state.freedCodes, id ∈ next.freedCodes) := by
  unfold retireCode at success
  split at success
  · contradiction
  next =>
    split at success
    · contradiction
    next page pageLookup =>
      split at success
      · contradiction
      next unreferenced =>
        have guard :
            state.dispatch[page.symId]?.map Entry.codeId ≠ some codeId ∧
            state.epochPinCount page.epoch = 0 := by
          simpa only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, Decidable.not_not] using
            unreferenced
        cases success
        have kept {other : CodeId} {otherPage : CodePage} (different : codeId ≠ other)
            (live : state.codePages[other]? = some otherPage) :
            (state.codePages.erase codeId)[other]? = some otherPage := by
          simpa [Std.TreeMap.getElem?_erase, Nat.compare_eq_eq, different] using live
        have previouslyLive {other : CodeId} {otherPage : CodePage}
            (live : (state.codePages.erase codeId)[other]? = some otherPage) :
            codeId ≠ other ∧ state.codePages[other]? = some otherPage := by
          by_cases same : codeId = other
          · subst other
            simp at live
          · exact ⟨same, by simpa [Std.TreeMap.getElem?_erase, Nat.compare_eq_eq, same] using live⟩
        refine ⟨⟨⟨?_, ?_, ?_⟩, wellFormed.pinsExact, ?_, wellFormed.mustUnique,
            wellFormed.callIdsUnique⟩,
          List.Perm.refl _, ?_⟩
        · intro symId entry lookup
          have different : codeId ≠ entry.codeId := by
            intro same
            have entryLive := wellFormed.codeSafe.dispatchLive symId entry lookup
            rw [← same, pageLookup] at entryLive
            have pageEq : page = entry.page symId := Option.some.inj entryLive
            have symEq : page.symId = symId := by
              simpa [Entry.page] using congrArg CodePage.symId pageEq
            rw [← symEq] at lookup
            exact guard.1 (by simp [lookup, same])
          exact kept different (wellFormed.codeSafe.dispatchLive symId entry lookup)
        · intro call member
          have different : codeId ≠ call.codeId := by
            intro same
            have callLive := wellFormed.codeSafe.callsLive call member
            rw [← same, pageLookup] at callLive
            have pageEq : page = call.page := Option.some.inj callLive
            have epochEq : call.epoch = page.epoch := by
              simpa [ActiveCall.page] using (congrArg CodePage.epoch pageEq).symm
            have zeroPins : (state.activeCalls.map ActiveCall.epoch).count page.epoch = 0 := by
              rw [← wellFormed.pinsExact page.epoch, guard.2]
            have absent := List.count_eq_zero.mp zeroPins
            exact absent (List.mem_map.mpr ⟨call, member, epochEq⟩)
          exact kept different (wellFormed.codeSafe.callsLive call member)
        · intro other otherPage live
          obtain ⟨different, before⟩ := previouslyLive live
          simpa [Std.TreeSet.mem_insert, Nat.compare_eq_eq, different] using
            wellFormed.codeSafe.liveDisjointFreed other otherPage before
        · intro other otherPage live
          exact wellFormed.freshEpoch other otherPage (previouslyLive live).2
        · intro id freed
          exact Std.TreeSet.mem_insert.mpr (Or.inr freed)

theorem retireCode_premature_of_dispatched (notFreed : codeId ∉ state.freedCodes)
    (live : state.codePages[codeId]? = some page)
    (dispatched : state.dispatch[page.symId]?.map Entry.codeId = some codeId) :
    retireCode state codeId = .error .prematureRetire := by
  simp [retireCode, notFreed, live, dispatched]

theorem retireCode_premature_of_pinned (notFreed : codeId ∉ state.freedCodes)
    (live : state.codePages[codeId]? = some page)
    (pinned : state.epochPinCount page.epoch ≠ 0) :
    retireCode state codeId = .error .prematureRetire := by
  simp [retireCode, notFreed, live, pinned]

theorem retireCode_doubleFree (freed : codeId ∈ state.freedCodes) :
    retireCode state codeId = .error .doubleFreeCode := by
  simp [retireCode, freed]

theorem executeCode_freed (freed : codeId ∈ state.freedCodes) :
    executeCode state codeId = .error .codeUseAfterFree := by
  simp [executeCode, freed]

end SAL.HotSwap
