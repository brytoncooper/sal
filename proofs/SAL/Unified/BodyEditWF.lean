import SAL.Unified.BodyEditStep

namespace SAL.Unified

/-- Any successful `applyBodyEditSwap` preserves all cross-layer invariants of `UnifiedWellFormed`. -/
theorem applyBodyEditSwap_preserves_unifiedWF {codec : ContractCodec}
    {exprOf : Sace.Body → Budget × Expr} {sys nextSys : UnifiedSystem} {id : Sace.SymId}
    {updated : Sace.Symbol} {candidateCode : HotSwap.CodeId} {allocOk : Bool}
    (wf : UnifiedWellFormed codec exprOf sys)
    (hOk : applyBodyEditSwap codec exprOf sys id updated candidateCode allocOk = .ok nextSys) :
    UnifiedWellFormed codec exprOf nextSys := by
  let newRepo := sys.repo.applyEdit id (some updated)
  have hCovered := Sace.applyEdit_covered sys.repo id (some updated)
  have hIndex := Sace.applyEdit_preserves_indexExact wf.indexExact id (some updated)
  unfold applyBodyEditSwap at hOk; dsimp only at hOk
  cases hCW : Sace.compileWorkSet (emitCompiled codec exprOf) sys.cache sys.repo newRepo [id] with
  | nil => simp [newRepo, hCW] at hOk
  | cons p rest =>
    rcases rest with _ | ⟨_, _⟩
    · rcases p with ⟨wid, res, cnt⟩
      rcases res with _ | optA; · simp [newRepo, hCW] at hOk
      rcases optA with _ | art; · simp [newRepo, hCW] at hOk
      simp only [newRepo, hCW] at hOk
      cases hSwap : HotSwap.applySwap sys.runtime id candidateCode
          (runtimeContract updated.contract) allocOk with
      | error _ => simp [hSwap] at hOk
      | ok nextRt =>
        simp only [hSwap, Except.ok.injEq] at hOk; subst hOk
        have hWork : (Sace.workSet sys.repo newRepo [id]).toList = [id] := by
          have hMem : id ∈ (Sace.workSet sys.repo newRepo [id]).toList :=
            Std.TreeSet.mem_toList.mpr ((Sace.mem_workSet hIndex).2 (Or.inl List.mem_cons_self))
          cases hL : (Sace.workSet sys.repo newRepo [id]).toList with
          | nil => simp [hL] at hMem
          | cons x xs =>
            simp only [Sace.compileWorkSet, hL, List.map_cons, List.cons.injEq] at hCW
            have hXs : xs = [] := List.map_eq_nil_iff.mp hCW.2
            subst hXs; rw [hL] at hMem; simp only [List.mem_singleton] at hMem
            exact congrArg (· :: []) hMem.symm
        have hAt : (Sace.compileAt (emitCompiled codec exprOf) sys.cache newRepo id).1 =
            some (some art) := by
          simp only [Sace.compileWorkSet, hWork, List.map_cons, List.map_nil, List.cons.injEq,
            Prod.mk.injEq] at hCW
          exact congrArg Prod.fst hCW.1.2
        have hLookupId : newRepo.lookup id = some updated := Sace.applyEdit_lookup_self ..
        have hUpdId : updated.id = id := by
          by_cases h : updated.id = id; · exact h
          · simp [Sace.compileAt, hLookupId, h] at hAt
        have hFresh : Sace.compileFresh (emitCompiled codec exprOf) newRepo updated =
            some (some art) := by
          have hC := (Sace.cache_reuse_preserves_semantics wf.cacheSound newRepo updated).1
          simpa [Sace.compileAt, hLookupId, hUpdId, hC] using hAt
        have hRefs : updated.refs = updated.body.refs := by
          by_cases h : updated.refs = updated.body.refs; · exact h
          · simp [Sace.compileFresh, h] at hFresh
        have hInput : Sace.compileInput (emitCompiled codec exprOf)
            (Sace.contentKey newRepo.contracts updated) = some (some art) := by
          simpa [Sace.compileFresh, hRefs] using hFresh
        have hCheckIn : Sace.checkInput (Sace.contentKey newRepo.contracts updated) = true := by
          cases h : Sace.checkInput (Sace.contentKey newRepo.contracts updated)
          · simp [Sace.compileInput, h] at hInput
          · rfl
        have hEmit : emitCompiled codec exprOf
            (Sace.contentKey newRepo.contracts updated) = some art := by
          simpa [Sace.compileInput, hCheckIn] using hInput
        obtain ⟨⟨entry, hDisp, hEntC⟩, _, hUnused, _, _⟩ := HotSwap.applySwap_success hSwap
        obtain ⟨_, hDispSelf, hDispOther, hPageSelf, hPageOther, _, hNextRtWF, _, _⟩ :=
          HotSwap.hotswap_o1_contract_preserving wf.runtimeWF hSwap
        obtain ⟨sym0, hSym0, hSym0Id, hSym0C⟩ := wf.dispatchAligned id entry hDisp
        have hCEq : updated.contract = sym0.contract :=
          runtimeContract_injective (hEntC.symm.trans hSym0C)
        have hContracts : newRepo.contracts = sys.repo.contracts := by
          funext t; by_cases ht : t = id
          · subst ht; simp [Sace.Repo.contracts, hLookupId, hSym0, hUpdId, hSym0Id, hCEq]
          · have hCov := hCovered t (by simpa using ht); simp [Sace.Repo.contracts, newRepo, hCov]
        have hRepoSound : Sace.RepoSound newRepo := by
          intro k; by_cases hk : k = id
          · subst hk; simp [Sace.Repo.checkAt, hLookupId, hUpdId, Sace.checkSymbol, hRefs, hCheckIn]
          · have hLook := hCovered k (by simpa using hk)
            simpa [Sace.Repo.checkAt, newRepo, hLook, hContracts] using wf.repoSound k
        have hIncEq := Sace.incremental_artifacts_eq_full wf.cacheSound hCovered hIndex
        refine ⟨hRepoSound, hIndex, Sace.Cache.sound_insert wf.cacheSound hInput.symm,
          hNextRtWF, ?_, ?_, ?_, ?_⟩
        · intro other e hD; by_cases hEq : other = id
          · subst hEq; have hE := Option.some.inj (hD.symm.trans hDispSelf); subst hE
            exact ⟨updated, hLookupId, hUpdId, rfl⟩
          · rw [hDispOther other hEq] at hD
            obtain ⟨s, hS, hSId, hSC⟩ := wf.dispatchAligned other e hD
            exact ⟨s, (hCovered other (by simpa using hEq)).trans hS, hSId, hSC⟩
        · intro cid; by_cases hEq : cid = candidateCode
          · subst hEq; simp [hPageSelf]
          · rw [hPageOther cid hEq]; simpa [Std.TreeMap.getElem?_insert, Ne.symm hEq] using wf.codeStoreExact cid
        · intro cid page hL; by_cases hEq : cid = candidateCode
          · subst hEq; have hP := Option.some.inj (hL.symm.trans hPageSelf); subst hP
            exact ⟨art, by simp, emitCompiled_sound hEmit, ⟨updated.contract, rfl, emitCompiled_conforms hEmit⟩⟩
          · rw [hPageOther cid hEq] at hL; obtain ⟨a, hA, hAS, hAC⟩ := wf.codeStoreLive cid page hL
            exact ⟨a, by simpa [Std.TreeMap.getElem?_insert, Ne.symm hEq] using hA, hAS, hAC⟩
        · intro other e hD; by_cases hEq : other = id
          · subst hEq; have hE := Option.some.inj (hD.symm.trans hDispSelf); subst hE
            refine ⟨art, by simp, ?_⟩
            change Sace.fullArtifacts (emitCompiled codec exprOf) newRepo other = some (some art)
            simp only [Sace.fullArtifacts, hLookupId, hUpdId, ↓reduceIte]; exact hFresh
          · rw [hDispOther other hEq] at hD; obtain ⟨a, hA, hFullOld⟩ := wf.dispatchArtifact other e hD
            have hLiveOld := wf.runtimeWF.codeSafe.dispatchLive other e hD
            have hCodeNe : candidateCode ≠ e.codeId := by rintro rfl; rw [hUnused] at hLiveOld; cases hLiveOld
            have hNotIn : other ∉ Sace.workSet sys.repo newRepo [id] := fun hM => by
              have hL := Std.TreeSet.mem_toList.mpr hM; rw [hWork] at hL; simp [hEq] at hL
            have hFullNew : Sace.fullArtifacts (emitCompiled codec exprOf) newRepo other =
                Sace.fullArtifacts (emitCompiled codec exprOf) sys.repo other := by
              simpa [Sace.incrementalArtifacts, hNotIn, newRepo] using (congrFun hIncEq other).symm
            exact ⟨a, by simpa [Std.TreeMap.getElem?_insert, hCodeNe] using hA, hFullNew.trans hFullOld⟩
    · simp [newRepo, hCW] at hOk

end SAL.Unified
