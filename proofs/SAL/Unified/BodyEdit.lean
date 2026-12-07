import SAL.Unified.BodyEditWF

namespace SAL.Unified

/-- Theorem 1: End-to-End Live Body Edit + Hot-Swap Soundness.
    Connects SACE O(1) body-edit locality, content-addressed cache equivalence, contract-conforming
    compilation, linear compiler pipeline complexity, O(1) live hot-swap, active-call artifact
    immutability, epoch-safe retirement, and CoreSoundness + CodegenRefinement WASM execution. -/
theorem unified_body_edit_hotswap_sound {codec : ContractCodec}
    {exprOf : Sace.Body → Budget × Expr} {sys : UnifiedSystem} {id : Sace.SymId}
    {entry : HotSwap.Entry} {before : Sace.Symbol} {body : Sace.Body} {budget : Budget}
    {expr : Expr} {ty : Ty} {erased : ErasedExpr} {candidateCode : HotSwap.CodeId}
    (wf : UnifiedWellFormed codec exprOf sys)
    (dispatched : sys.runtime.dispatch[id]? = some entry)
    (oldLookup : sys.repo.lookup id = some before)
    (checks : Sace.checkSymbol sys.repo.contracts { before with body, refs := body.refs } = true)
    (hExpr : exprOf body = (budget, expr))
    (compiled : SAL.compileClosed budget expr = .ok (ty, erased))
    (conforms : codec.tyId ty = before.contract.result ∧
      budget.all (fun e => decide (codec.effId e ∈ before.contract.effects)) = true)
    (unusedCode : sys.runtime.codePages[candidateCode]? = none)
    (notFreed : candidateCode ∉ sys.runtime.freedCodes) :
    let updated : Sace.Symbol := { before with body, refs := body.refs }
    let newRepo : Sace.Repo := sys.repo.applyEdit id (some updated)
    let key := Sace.contentKey newRepo.contracts updated
    let newArt : CompiledArtifact :=
      ⟨budget, expr, ty, erased, Codegen.compileWasm erased, Codegen.frameDepth erased⟩
    let nextRt := HotSwap.applySwapState sys.runtime id candidateCode (runtimeContract updated.contract) true
    let nextSys : UnifiedSystem :=
      ⟨newRepo, sys.cache.insert key (some (some newArt)), nextRt,
        sys.codeStore.insert candidateCode newArt⟩
    (Sace.workSet sys.repo newRepo [id]).toList = [id] ∧
    (Sace.compileWorkSet (emitCompiled codec exprOf) sys.cache sys.repo newRepo [id]).length = 1 ∧
    Sace.incrementalArtifacts (emitCompiled codec exprOf) sys.cache
      (Sace.fullArtifacts (emitCompiled codec exprOf) sys.repo) sys.repo newRepo [id] =
      Sace.fullArtifacts (emitCompiled codec exprOf) newRepo ∧
    Sace.RepoSound newRepo ∧ newRepo.IndexExact ∧
    Complexity.workSetPipelineWork (fun sym => let (b, e) := exprOf sym.body; (b, [], e))
      sys.repo newRepo [id] ≤ 5 * expr.size ∧
    newArt.peakDepth ≤ expr.size ∧
    applyBodyEditSwap codec exprOf sys id updated candidateCode true = .ok nextSys ∧
    HotSwap.applySwap sys.runtime id candidateCode (runtimeContract updated.contract) true =
      .ok nextSys.runtime ∧
    nextSys.runtime.swapWork.pageAllocations = sys.runtime.swapWork.pageAllocations + 1 ∧
    nextSys.runtime.swapWork.dispatchWrites = sys.runtime.swapWork.dispatchWrites + 1 ∧
    UnifiedWellFormed codec exprOf nextSys ∧
    nextSys.runtime.activeCalls = sys.runtime.activeCalls ∧
    (∀ call ∈ sys.runtime.activeCalls, nextSys.codeStore[call.codeId]? = sys.codeStore[call.codeId]?) ∧
    HotSwap.mustLedger nextSys.runtime = HotSwap.mustLedger sys.runtime ∧
    (HotSwap.mustLedger nextSys.runtime).Nodup ∧
    (∀ call ∈ nextSys.runtime.activeCalls,
      HotSwap.executeCode nextSys.runtime call.codeId = .ok call.page ∧
      ∃ a, nextSys.codeStore[call.codeId]? = some a ∧
        (∃ c : Sace.Contract, runtimeContract c = call.contract ∧ ArtifactConforms codec c a) ∧
        ArtifactExecSound a) ∧
    (nextSys.runtime.epochPinCount entry.epoch = 0 →
      ∃ retired, HotSwap.retireCode nextSys.runtime entry.codeId = .ok retired ∧
        UnifiedWellFormed codec exprOf
          { nextSys with runtime := retired, codeStore := nextSys.codeStore.erase entry.codeId } ∧
        retired.codePages[entry.codeId]? = none ∧
        (nextSys.codeStore.erase entry.codeId)[entry.codeId]? = none ∧
        entry.codeId ∈ retired.freedCodes) ∧
    (nextSys.runtime.epochPinCount entry.epoch ≠ 0 →
      HotSwap.retireCode nextSys.runtime entry.codeId = .error .prematureRetire) ∧
    nextSys.runtime.dispatch[id]? =
      some ⟨runtimeContract updated.contract, candidateCode, sys.runtime.nextEpoch⟩ ∧
    nextSys.codeStore[candidateCode]? = some newArt ∧
    ArtifactSound newArt ∧ ArtifactConforms codec updated.contract newArt ∧
    ArtifactExecSound newArt := by
  obtain ⟨sym0, hSym0, hSymId, hContractEq⟩ := wf.dispatchAligned id entry dispatched
  have hBeforeEq : sym0 = before := Option.some.inj (hSym0.symm.trans oldLookup); subst hBeforeEq
  let updated : Sace.Symbol := { sym0 with body, refs := body.refs }
  let newRepo : Sace.Repo := sys.repo.applyEdit id (some updated)
  let key := Sace.contentKey newRepo.contracts updated
  let newArt : CompiledArtifact :=
    ⟨budget, expr, ty, erased, Codegen.compileWasm erased, Codegen.frameDepth erased⟩
  let nextRt := HotSwap.applySwapState sys.runtime id candidateCode (runtimeContract updated.contract) true
  let nextSys : UnifiedSystem :=
    ⟨newRepo, sys.cache.insert key (some (some newArt)), nextRt,
      sys.codeStore.insert candidateCode newArt⟩
  let symOf : Sace.Symbol → Budget × Context × Expr :=
    fun sym => let (b, e) := exprOf sym.body; (b, [], e)
  have hCheckedSym : let (b, inp, e) := symOf updated; SAL.compileChecked b inp e = .ok (ty, [], erased) := by
    simpa [symOf, updated, hExpr] using (compileClosed_to_checked compiled).1
  obtain ⟨hWork, hLen, hRepoSound, hIndexExact, hLinear, _, hDepth⟩ :=
    Complexity.body_edit_single_symbol_linear (emitCompiled codec exprOf) sys.cache symOf
      wf.repoSound wf.indexExact oldLookup checks hCheckedSym
  have hIncEq := Sace.incremental_artifacts_eq_full wf.cacheSound
    (Sace.applyEdit_covered sys.repo id (some updated)) hIndexExact
  obtain ⟨hSwapOk, hPipeline⟩ := bodyEdit_applyBodyEditSwap_ok wf dispatched oldLookup hSymId
    hContractEq checks hExpr compiled conforms unusedCode notFreed hWork
  have hNextWF : UnifiedWellFormed codec exprOf nextSys :=
    applyBodyEditSwap_preserves_unifiedWF wf hPipeline
  obtain ⟨_, hDispSelf, _, _, _, hActive, hRtWF, hAlloc, hWrite⟩ :=
    HotSwap.hotswap_o1_contract_preserving wf.runtimeWF hSwapOk
  have hMustEq := (HotSwap.applySwap_preserves wf.runtimeWF hSwapOk).2.1
  obtain ⟨hReclaimZero, hReclaimPin⟩ := bodyEdit_old_page_reclaim wf hNextWF dispatched
    unusedCode (by simpa [nextSys, nextRt, updated, hContractEq] using hSwapOk)
  have hCallsImmutable : ∀ call ∈ sys.runtime.activeCalls,
      nextSys.codeStore[call.codeId]? = sys.codeStore[call.codeId]? := by
    intro call hCall
    have hLive := wf.runtimeWF.codeSafe.callsLive call hCall
    have hNe : candidateCode ≠ call.codeId := by rintro rfl; rw [unusedCode] at hLive; cases hLive
    simp [nextSys, Std.TreeMap.getElem?_insert, hNe]
  have hArtSound : ArtifactSound newArt := ⟨compiled, rfl, rfl⟩
  refine ⟨hWork, hLen, hIncEq, hRepoSound, hIndexExact,
    by simpa [symOf, updated, hExpr] using hLinear, by simpa [symOf, updated, hExpr, newArt] using hDepth,
    hPipeline, hSwapOk, hAlloc, hWrite, hNextWF, hActive, hCallsImmutable,
    hMustEq, hRtWF.mustUnique, ?_,
    hReclaimZero, hReclaimPin, hDispSelf, by simp, hArtSound, conforms, artifact_exec_sound hArtSound⟩
  intro call hCall
  obtain ⟨hExec, a, hStore, _, hConf, hExecSound⟩ := unified_execute_active_call hNextWF hCall
  exact ⟨hExec, a, hStore, hConf, hExecSound⟩

end SAL.Unified
