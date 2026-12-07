import SAL.Calls.ExampleFixture

namespace SAL.Calls.Examples

theorem initialCallRepo_lookup_other {id : Sace.SymId}
    (h0 : id ≠ 0) (h1 : id ≠ 1) (h2 : id ≠ 2) (h3 : id ≠ 3) :
    initialCallRepo.lookup id = none := by
  change (((((∅ : Std.TreeMap Sace.SymId Sace.Symbol).insert 0 sym0V1).insert 1 sym1).insert
    2 sym2).insert 3 sym3)[id]? = none
  simp [Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3]

theorem initialCallRepo_sound : Sace.RepoSound initialCallRepo := by
  intro id
  by_cases h0 : id = 0
  · subst h0; rfl
  · by_cases h1 : id = 1
    · subst h1; rfl
    · by_cases h2 : id = 2
      · subst h2; rfl
      · by_cases h3 : id = 3
        · subst h3; rfl
        · simp [Sace.Repo.checkAt, initialCallRepo_lookup_other h0 h1 h2 h3]

theorem initialCallRuntime_wellFormed : HotSwap.WellFormed initialCallRuntime := by
  refine ⟨⟨?_, (fun _ h => nomatch h), (fun _ _ _ h => by simp [initialCallRuntime] at h)⟩,
    (fun _ => rfl), ?_, List.nodup_nil, List.nodup_nil⟩
  · intro symId entry hDisp
    by_cases h3 : symId = 3
    · subst h3; have hE : entry = entry3 := Option.some.inj hDisp.symm; subst hE; rfl
    · by_cases h2 : symId = 2
      · subst h2; have hE : entry = entry2 := Option.some.inj hDisp.symm; subst hE; rfl
      · by_cases h1 : symId = 1
        · subst h1; have hE : entry = entry1 := Option.some.inj hDisp.symm; subst hE; rfl
        · by_cases h0 : symId = 0
          · subst h0; have hE : entry = entry0 := Option.some.inj hDisp.symm; subst hE; rfl
          · simp [initialCallRuntime, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3] at hDisp
  · intro cid page hLive
    by_cases h13 : cid = 13
    · subst h13; have hP : page = entry3.page 3 := Option.some.inj hLive.symm; subst hP; decide
    · by_cases h12 : cid = 12
      · subst h12; have hP : page = entry2.page 2 := Option.some.inj hLive.symm; subst hP; decide
      · by_cases h11 : cid = 11
        · subst h11; have hP : page = entry1.page 1 := Option.some.inj hLive.symm; subst hP; decide
        · by_cases h10 : cid = 10
          · subst h10; have hP : page = entry0.page 0 := Option.some.inj hLive.symm; subst hP; decide
          · simp [initialCallRuntime, Ne.symm h10, Ne.symm h11, Ne.symm h12, Ne.symm h13] at hLive

/-- Non-vacuity witness: the concrete 4-symbol `initialCallSys` satisfies every invariant
    of `CallSystemWellFormed Unified.canonicalCodec` via pure kernel proof. -/
theorem callFixture_wellFormed : CallSystemWellFormed Unified.canonicalCodec initialCallSys := by
  refine ⟨initialCallRepo_sound, Sace.fromSymbols_indexExact (by simp [sym0V1, sym1, sym2, sym3]),
    initialCallRuntime_wellFormed, ?_, ?_, ?_⟩
  · intro cid
    by_cases h13 : cid = 13
    · subst h13; rfl
    · by_cases h12 : cid = 12
      · subst h12; rfl
      · by_cases h11 : cid = 11
        · subst h11; rfl
        · by_cases h10 : cid = 10
          · subst h10; rfl
          · simp [initialCallSys, initialCallCodeStore, initialCallRuntime,
              Ne.symm h10, Ne.symm h11, Ne.symm h12, Ne.symm h13]
  · intro id entry hDisp
    by_cases h3 : id = 3
    · subst h3; have hE : entry = entry3 := Option.some.inj hDisp.symm; subst hE
      exact ⟨sym3, art3, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
    · by_cases h2 : id = 2
      · subst h2; have hE : entry = entry2 := Option.some.inj hDisp.symm; subst hE
        exact ⟨sym2, art2, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
      · by_cases h1 : id = 1
        · subst h1; have hE : entry = entry1 := Option.some.inj hDisp.symm; subst hE
          exact ⟨sym1, art1, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
        · by_cases h0 : id = 0
          · subst h0; have hE : entry = entry0 := Option.some.inj hDisp.symm; subst hE
            exact ⟨sym0V1, art0V1, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
          · simp [initialCallSys, initialCallRuntime,
              Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3] at hDisp
  · intro cid art hArt
    by_cases h13 : cid = 13
    · subst h13; have hA : art = art3 := Option.some.inj hArt.symm; subst hA; rfl
    · by_cases h12 : cid = 12
      · subst h12; have hA : art = art2 := Option.some.inj hArt.symm; subst hA; rfl
      · by_cases h11 : cid = 11
        · subst h11; have hA : art = art1 := Option.some.inj hArt.symm; subst hA; rfl
        · by_cases h10 : cid = 10
          · subst h10; have hA : art = art0V1 := Option.some.inj hArt.symm; subst hA; rfl
          · simp [initialCallSys, initialCallCodeStore,
              Ne.symm h10, Ne.symm h11, Ne.symm h12, Ne.symm h13] at hArt

theorem ticketCallSys_wellFormed : CallSystemWellFormed Unified.canonicalCodec ticketCallSys := by
  have hWF := initialCallRuntime_wellFormed
  have hTicketWF : HotSwap.WellFormed ticketCallRuntime :=
    ⟨⟨hWF.codeSafe.dispatchLive, hWF.codeSafe.callsLive, hWF.codeSafe.liveDisjointFreed⟩,
     hWF.pinsExact, hWF.freshEpoch, by simp [HotSwap.mustLedger, ticketCallRuntime, initialCallRuntime],
     hWF.callIdsUnique⟩
  exact callFixture_wellFormed.withRuntime hTicketWF rfl rfl

theorem ticketCallRuntime_synced : LedgerSynced ticketCallRuntime ⟨1, []⟩ := by
  refine ⟨fun id => ?_, fun _ => by simp [ticketCallRuntime, initialCallRuntime]⟩
  cases id with
  | zero => rfl
  | succ _ => simp [HotSwap.mustLedger, ticketCallRuntime, initialCallRuntime]

theorem consumedTicketRuntime_synced : LedgerSynced consumedTicketRuntime ⟨1, [0]⟩ := by
  refine ⟨fun id => ?_, fun _ => by simp [consumedTicketRuntime, initialCallRuntime]⟩
  cases id with
  | zero => rfl
  | succ _ => simp [HotSwap.mustLedger, consumedTicketRuntime, initialCallRuntime]

end SAL.Calls.Examples
