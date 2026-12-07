import SAL.HotSwap.Calls

namespace SAL.HotSwap

theorem enterCall_preserves (wellFormed : WellFormed state)
    (success : enterCall state symId callId mustIds = .ok next) :
    WellFormed next ∧ (mustLedger state).Perm (mustLedger next) ∧
    next.freedCodes = state.freedCodes := by
  unfold enterCall at success
  split at success
  · contradiction
  next entry lookup =>
    split at success
    · contradiction
    split at success
    · contradiction
    rename_i unusedCallId
    split at success
    · contradiction
    · dsimp only at success
      split at success
      next transferred =>
        cases success
        refine (fun ledger => And.intro ?_ (And.intro ledger rfl)) ?_
        · refine ⟨⟨wellFormed.codeSafe.dispatchLive, ?_, wellFormed.codeSafe.liveDisjointFreed⟩,
            ?_, wellFormed.freshEpoch, ledger.nodup wellFormed.mustUnique, ?_⟩
          · intro call member
            simp only [List.mem_cons] at member
            rcases member with rfl | existing
            · exact wellFormed.codeSafe.dispatchLive symId entry lookup
            · exact wellFormed.codeSafe.callsLive call existing
          · intro epoch
            simp [List.count_cons, wellFormed.pinsExact]
          · refine List.nodup_cons.mpr ⟨?_, wellFormed.callIdsUnique⟩
            intro member
            obtain ⟨call, present, equal⟩ := List.mem_map.mp member
            exact unusedCallId (List.any_eq_true.mpr ⟨call, present, by simp [equal]⟩)
        · apply List.perm_iff_count.mpr
          intro id
          have counts := (List.isPerm_iff.mp transferred).count_eq id
          simp only [List.count_append] at counts
          simp only [mustLedger, List.flatMap_cons, List.count_append]
          omega
      · contradiction

theorem finishCall_preserves (wellFormed : WellFormed state)
    (success : finishCallReturning state callId consumed returned = .ok next) :
    WellFormed next ∧ (mustLedger state).Perm (mustLedger next) ∧
    next.freedCodes = state.freedCodes := by
  unfold finishCallReturning at success
  split at success
  · contradiction
  next call lookup =>
    dsimp only at success
    split at success
    · contradiction
    ·
      split at success
      next accounted =>
        cases success
        have member : call ∈ state.activeCalls := List.mem_of_find?_eq_some lookup
        have calls := List.perm_cons_erase member
        refine (fun ledger => And.intro ?_ (And.intro ledger rfl)) ?_
        · refine ⟨⟨wellFormed.codeSafe.dispatchLive, ?_, wellFormed.codeSafe.liveDisjointFreed⟩,
            ?_, wellFormed.freshEpoch, ledger.nodup wellFormed.mustUnique,
            (List.erase_sublist.map ActiveCall.callId).nodup wellFormed.callIdsUnique⟩
          · intro other remaining
            exact wellFormed.codeSafe.callsLive other (List.mem_of_mem_erase remaining)
          · intro epoch
            have counts := (calls.map ActiveCall.epoch).count_eq epoch
            simp only [List.map_cons, List.count_cons, beq_iff_eq] at counts
            change state.epochPinCount epoch - (if call.epoch = epoch then 1 else 0) = _
            rw [wellFormed.pinsExact, counts]
            exact Nat.add_sub_cancel _ _
        · apply List.perm_iff_count.mpr
          intro id
          have moved := (List.isPerm_iff.mp accounted).count_eq id
          have owners := (calls.flatMap_right ActiveCall.ownedMust).count_eq id
          simp only [List.flatMap_cons, List.count_append] at moved owners
          simp only [mustLedger, List.count_append]
          omega
      · contradiction

end SAL.HotSwap
