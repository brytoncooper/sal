import SAL.Unified.ExampleFixture

namespace SAL.Unified.Examples

theorem initialRepo_lookup_other {id : Sace.SymId} (h0 : id ≠ 0) (h1 : id ≠ 1) :
    initialRepo.lookup id = none := by
  change (((∅ : Std.TreeMap Sace.SymId Sace.Symbol).insert 0 sym0V1).insert 1 sym1)[id]? = none
  simp [Ne.symm h0, Ne.symm h1]

theorem initialRepo_sound : Sace.RepoSound initialRepo := by
  intro id
  by_cases h0 : id = 0
  · subst h0; rfl
  · by_cases h1 : id = 1
    · subst h1; rfl
    · simp [Sace.Repo.checkAt, initialRepo_lookup_other h0 h1]

theorem initialRuntime_wellFormed : HotSwap.WellFormed initialRuntime := by
  refine ⟨⟨?_, (fun _ h => nomatch h), (fun _ _ _ h => by simp [initialRuntime] at h)⟩,
    (fun _ => rfl), ?_, (by show ([100, 101] : List Nat).Nodup; simp), List.nodup_nil⟩
  · intro symId entry hDisp
    by_cases h1 : symId = 1
    · subst h1; have hE : entry = entry1 := Option.some.inj hDisp.symm; subst hE; rfl
    · by_cases h0 : symId = 0
      · subst h0; have hE : entry = entry0 := Option.some.inj hDisp.symm; subst hE; rfl
      · simp [initialRuntime, Ne.symm h0, Ne.symm h1] at hDisp
  · intro cid page hLive
    by_cases h11 : cid = 11
    · subst h11; have hP : page = entry1.page 1 := Option.some.inj hLive.symm; subst hP
      exact Nat.one_lt_two
    · by_cases h10 : cid = 10
      · subst h10; have hP : page = entry0.page 0 := Option.some.inj hLive.symm; subst hP
        exact Nat.zero_lt_two
      · simp [initialRuntime, Ne.symm h10, Ne.symm h11] at hLive

/-- Non-vacuity witness: the concrete 2-symbol `initialUnified` system satisfies every
    cross-layer invariant of `UnifiedWellFormed` (including `codeStoreExact` and `ArtifactConforms`). -/
theorem initialUnified_wellFormed : UnifiedWellFormed sampleCodec sampleExprOf initialUnified := by
  refine ⟨initialRepo_sound, Sace.fromSymbols_indexExact (by simp [sym0V1, sym1]),
    Sace.Cache.sound_insert (fun _ _ h => by cases h) rfl, initialRuntime_wellFormed, ?_, ?_, ?_, ?_⟩
  · intro id entry hDisp
    by_cases h1 : id = 1
    · subst h1; have hE : entry = entry1 := Option.some.inj hDisp.symm
      subst hE; exact ⟨sym1, rfl, rfl, rfl⟩
    · by_cases h0 : id = 0
      · subst h0; have hE : entry = entry0 := Option.some.inj hDisp.symm
        subst hE; exact ⟨sym0V1, rfl, rfl, rfl⟩
      · simp [initialUnified, initialRuntime, Ne.symm h0, Ne.symm h1] at hDisp
  · intro cid
    by_cases h11 : cid = 11
    · subst h11; rfl
    · by_cases h10 : cid = 10
      · subst h10; rfl
      · simp [initialUnified, initialCodeStore, initialRuntime, Ne.symm h10, Ne.symm h11]
  · intro cid page hLive
    by_cases h11 : cid = 11
    · subst h11; have hP : page = entry1.page 1 := Option.some.inj hLive.symm; subst hP
      exact ⟨art1, rfl, ⟨expr1_compiled, rfl, rfl⟩, ⟨sym1Contract, rfl, ⟨rfl, rfl⟩⟩⟩
    · by_cases h10 : cid = 10
      · subst h10; have hP : page = entry0.page 0 := Option.some.inj hLive.symm; subst hP
        exact ⟨art0V1, rfl, ⟨expr0V1_compiled, rfl, rfl⟩, ⟨sym0Contract, rfl, ⟨rfl, rfl⟩⟩⟩
      · simp [initialUnified, initialRuntime, Ne.symm h10, Ne.symm h11] at hLive
  · intro id entry hDisp
    by_cases h1 : id = 1
    · subst h1; have hE : entry = entry1 := Option.some.inj hDisp.symm
      subst hE; exact ⟨art1, rfl, rfl⟩
    · by_cases h0 : id = 0
      · subst h0; have hE : entry = entry0 := Option.some.inj hDisp.symm
        subst hE; exact ⟨art0V1, rfl, rfl⟩
      · simp [initialUnified, initialRuntime, Ne.symm h0, Ne.symm h1] at hDisp

end SAL.Unified.Examples
