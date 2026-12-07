import SAL.Unified.ExecSound

namespace SAL.Unified

private theorem retireCode_struct {state next : HotSwap.RuntimeState} {codeId : HotSwap.CodeId}
    (hRet : HotSwap.retireCode state codeId = .ok next) :
    next = { state with
      codePages := state.codePages.erase codeId
      freedCodes := state.freedCodes.insert codeId } := by
  unfold HotSwap.retireCode at hRet
  split at hRet; · contradiction
  split at hRet; · contradiction
  split at hRet; · contradiction
  exact (Except.ok.inj hRet).symm

theorem retireCode_preserves_unifiedWF {codec : ContractCodec}
    {exprOf : Sace.Body → Budget × Expr} {sys : UnifiedSystem}
    (wf : UnifiedWellFormed codec exprOf sys) {codeId : HotSwap.CodeId}
    {nextRuntime : HotSwap.RuntimeState}
    (hRet : HotSwap.retireCode sys.runtime codeId = .ok nextRuntime) :
    let retiredSys : UnifiedSystem :=
      { sys with runtime := nextRuntime, codeStore := sys.codeStore.erase codeId }
    UnifiedWellFormed codec exprOf retiredSys ∧
    (∀ other, other ≠ codeId → retiredSys.codeStore[other]? = sys.codeStore[other]?) ∧
    (∀ call ∈ sys.runtime.activeCalls,
      retiredSys.codeStore[call.codeId]? = sys.codeStore[call.codeId]?) ∧
    nextRuntime.codePages[codeId]? = none ∧
    retiredSys.codeStore[codeId]? = none ∧ codeId ∈ nextRuntime.freedCodes := by
  obtain ⟨hNextWF, _, _⟩ := HotSwap.retireCode_preserves wf.runtimeWF hRet
  have hEq := retireCode_struct hRet
  have hEraseCode : ∀ other, other ≠ codeId →
      (sys.codeStore.erase codeId)[other]? = sys.codeStore[other]? := by
    intro other hne; simp [Std.TreeMap.getElem?_erase, Ne.symm hne]
  have hPrevPage : ∀ (other : HotSwap.CodeId) (page : HotSwap.CodePage),
      nextRuntime.codePages[other]? = some page →
      other ≠ codeId ∧ sys.runtime.codePages[other]? = some page := by
    intro other page hLive; rw [hEq] at hLive
    by_cases hSame : codeId = other
    · subst hSame; simp at hLive
    · exact ⟨Ne.symm hSame, by simpa [Std.TreeMap.getElem?_erase, hSame] using hLive⟩
  have hDispEq : nextRuntime.dispatch = sys.runtime.dispatch := by rw [hEq]
  have hActiveEq : nextRuntime.activeCalls = sys.runtime.activeCalls := by rw [hEq]
  have hCallsKeep : ∀ call ∈ sys.runtime.activeCalls,
      (sys.codeStore.erase codeId)[call.codeId]? = sys.codeStore[call.codeId]? := by
    intro call hMem
    exact hEraseCode call.codeId
      (hPrevPage call.codeId call.page (hNextWF.codeSafe.callsLive call (hActiveEq.symm ▸ hMem))).1
  refine ⟨⟨wf.repoSound, wf.indexExact, wf.cacheSound, hNextWF, ?_, ?_, ?_, ?_⟩,
    hEraseCode, hCallsKeep, by rw [hEq]; simp, by simp, by rw [hEq]; simp⟩
  · intro id entry hDisp; rw [hDispEq] at hDisp; exact wf.dispatchAligned id entry hDisp
  · intro cid
    by_cases hSame : cid = codeId
    · subst hSame; rw [hEq]; simp
    · rw [hEraseCode cid hSame, hEq]
      simpa [Std.TreeMap.getElem?_erase, Ne.symm hSame] using wf.codeStoreExact cid
  · intro cid page hLive
    obtain ⟨hne, hOld⟩ := hPrevPage cid page hLive
    rw [hEraseCode cid hne]; exact wf.codeStoreLive cid page hOld
  · intro id entry hDisp
    have hNe := (hPrevPage entry.codeId (entry.page id)
      (hNextWF.codeSafe.dispatchLive id entry hDisp)).1
    rw [hEraseCode entry.codeId hNe]; rw [hDispEq] at hDisp
    exact wf.dispatchArtifact id entry hDisp

/-- Theorem 3: Live Execution & Safe Retirement Soundness.
    Every dispatched symbol and active call executes its contract-conforming live WASM page,
    freed pages reject execution/double-free, and `retireUnified` erases retired artifacts from
    `codeStore` while preserving `UnifiedWellFormed` and every pinned active call's artifact. -/
theorem unified_execute_and_retire_sound {codec : ContractCodec}
    {exprOf : Sace.Body → Budget × Expr} {sys : UnifiedSystem}
    (wf : UnifiedWellFormed codec exprOf sys) :
    (∀ id entry, sys.runtime.dispatch[id]? = some entry →
      HotSwap.executeCode sys.runtime entry.codeId = .ok (entry.page id) ∧
      ∃ sym artifact, sys.repo.lookup id = some sym ∧
        sys.codeStore[entry.codeId]? = some artifact ∧
        Sace.fullArtifacts (emitCompiled codec exprOf) sys.repo id = some (some artifact) ∧
        ArtifactSound artifact ∧ ArtifactConforms codec sym.contract artifact ∧
        ArtifactExecSound artifact) ∧
    (∀ call ∈ sys.runtime.activeCalls,
      HotSwap.executeCode sys.runtime call.codeId = .ok call.page ∧
      ∃ artifact, sys.codeStore[call.codeId]? = some artifact ∧
        ArtifactSound artifact ∧
        (∃ c : Sace.Contract, runtimeContract c = call.contract ∧ ArtifactConforms codec c artifact) ∧
        ArtifactExecSound artifact) ∧
    (∀ codeId ∈ sys.runtime.freedCodes,
      HotSwap.executeCode sys.runtime codeId = .error .codeUseAfterFree ∧
      HotSwap.retireCode sys.runtime codeId = .error .doubleFreeCode) ∧
    (∀ codeId nextRuntime, HotSwap.retireCode sys.runtime codeId = .ok nextRuntime →
      let retiredSys : UnifiedSystem :=
        { sys with runtime := nextRuntime, codeStore := sys.codeStore.erase codeId }
      retireUnified sys codeId = .ok retiredSys ∧ UnifiedWellFormed codec exprOf retiredSys ∧
      (HotSwap.mustLedger sys.runtime).Perm (HotSwap.mustLedger nextRuntime) ∧
      (∀ cid ∈ sys.runtime.freedCodes, cid ∈ nextRuntime.freedCodes) ∧
      retiredSys.codeStore[codeId]? = none ∧
      (∀ other, other ≠ codeId → retiredSys.codeStore[other]? = sys.codeStore[other]?) ∧
      (∀ call ∈ sys.runtime.activeCalls,
        retiredSys.codeStore[call.codeId]? = sys.codeStore[call.codeId]?) ∧
      (∀ call ∈ nextRuntime.activeCalls,
        HotSwap.executeCode nextRuntime call.codeId = .ok call.page ∧
        ∃ artifact, retiredSys.codeStore[call.codeId]? = some artifact ∧
          ArtifactExecSound artifact)) := by
  refine ⟨fun id entry h => unified_execute_dispatched wf h,
    fun call h => unified_execute_active_call wf h,
    fun cid h => ⟨HotSwap.executeCode_freed h, HotSwap.retireCode_doubleFree h⟩, ?_⟩
  intro codeId nextRuntime hRet
  obtain ⟨hWF1, hStoreEq, hCallsKeep, _, hErased, _⟩ := retireCode_preserves_unifiedWF wf hRet
  obtain ⟨_, hPerm, hMono⟩ := HotSwap.retireCode_preserves wf.runtimeWF hRet
  refine ⟨by simp [retireUnified, hRet], hWF1, hPerm, hMono, hErased, hStoreEq, hCallsKeep, ?_⟩
  intro call hCall
  obtain ⟨hExec, a, hStore, _, _, hExecSound⟩ := unified_execute_active_call hWF1 hCall
  exact ⟨hExec, a, hStore, hExecSound⟩

end SAL.Unified
