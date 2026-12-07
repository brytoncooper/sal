import SAL.Unified.BodyEditAux

namespace SAL.Unified

theorem bodyEdit_applyBodyEditSwap_ok {codec : ContractCodec} {exprOf : Sace.Body → Budget × Expr}
    {sys : UnifiedSystem} (wf : UnifiedWellFormed codec exprOf sys) {id : Sace.SymId}
    {entry : HotSwap.Entry} {before : Sace.Symbol} {body : Sace.Body} {budget : Budget}
    {expr : Expr} {ty : Ty} {erased : ErasedExpr} {candidateCode : HotSwap.CodeId}
    (dispatched : sys.runtime.dispatch[id]? = some entry)
    (oldLookup : sys.repo.lookup id = some before) (hBeforeId : before.id = id)
    (hContractEq : entry.contract = runtimeContract before.contract)
    (checks : Sace.checkSymbol sys.repo.contracts { before with body, refs := body.refs } = true)
    (hExpr : exprOf body = (budget, expr)) (compiled : SAL.compileClosed budget expr = .ok (ty, erased))
    (conforms : codec.tyId ty = before.contract.result ∧
      budget.all (fun e => decide (codec.effId e ∈ before.contract.effects)) = true)
    (unusedCode : sys.runtime.codePages[candidateCode]? = none)
    (notFreed : candidateCode ∉ sys.runtime.freedCodes)
    (hWork : (Sace.workSet sys.repo (sys.repo.applyEdit id
      (some { before with body, refs := body.refs })) [id]).toList = [id]) :
    let updated : Sace.Symbol := { before with body, refs := body.refs }
    let newRepo := sys.repo.applyEdit id (some updated)
    let key := Sace.contentKey newRepo.contracts updated
    let newArt : CompiledArtifact :=
      ⟨budget, expr, ty, erased, Codegen.compileWasm erased, Codegen.frameDepth erased⟩
    let nextRt := HotSwap.applySwapState sys.runtime id candidateCode (runtimeContract updated.contract) true
    HotSwap.applySwap sys.runtime id candidateCode (runtimeContract updated.contract) true = .ok nextRt ∧
    applyBodyEditSwap codec exprOf sys id updated candidateCode true =
      .ok ⟨newRepo, sys.cache.insert key (some (some newArt)), nextRt,
        sys.codeStore.insert candidateCode newArt⟩ := by
  let updated : Sace.Symbol := { before with body, refs := body.refs }
  let newRepo := sys.repo.applyEdit id (some updated)
  let newArt : CompiledArtifact :=
    ⟨budget, expr, ty, erased, Codegen.compileWasm erased, Codegen.frameDepth erased⟩
  obtain ⟨_, _, hCompAt⟩ := bodyEdit_emit_eq wf oldLookup hBeforeId checks hExpr compiled conforms
  have hSwapOk : HotSwap.applySwap sys.runtime id candidateCode
      (runtimeContract updated.contract) true =
      .ok (HotSwap.applySwapState sys.runtime id candidateCode (runtimeContract updated.contract) true) := by
    change HotSwap.applySwap sys.runtime id candidateCode (runtimeContract before.contract) true = _
    rw [← hContractEq]; exact bodyEdit_applySwap_ok dispatched unusedCode notFreed
  refine ⟨hSwapOk, ?_⟩
  have hCompList : Sace.compileWorkSet (emitCompiled codec exprOf) sys.cache sys.repo newRepo [id] =
      [(id, Sace.compileAt (emitCompiled codec exprOf) sys.cache newRepo id)] := by
    simp [Sace.compileWorkSet, hWork, newRepo, updated]
  rcases hAt : Sace.compileAt (emitCompiled codec exprOf) sys.cache newRepo id with ⟨res, count⟩
  have hRes : res = some (some newArt) := by simpa [hAt, newRepo, updated, newArt] using hCompAt
  subst hRes; dsimp only [applyBodyEditSwap]; rw [hCompList, hAt, hSwapOk]

theorem bodyEdit_old_page_reclaim {codec : ContractCodec} {exprOf : Sace.Body → Budget × Expr}
    {sys nextSys : UnifiedSystem} {id : Sace.SymId} {entry : HotSwap.Entry}
    {candidateCode : HotSwap.CodeId}
    (wf : UnifiedWellFormed codec exprOf sys) (nextWF : UnifiedWellFormed codec exprOf nextSys)
    (dispatched : sys.runtime.dispatch[id]? = some entry)
    (unusedCode : sys.runtime.codePages[candidateCode]? = none)
    (hSwapOk : HotSwap.applySwap sys.runtime id candidateCode entry.contract true = .ok nextSys.runtime) :
    (nextSys.runtime.epochPinCount entry.epoch = 0 →
      ∃ retired, HotSwap.retireCode nextSys.runtime entry.codeId = .ok retired ∧
        UnifiedWellFormed codec exprOf
          { nextSys with runtime := retired, codeStore := nextSys.codeStore.erase entry.codeId } ∧
        retired.codePages[entry.codeId]? = none ∧
        (nextSys.codeStore.erase entry.codeId)[entry.codeId]? = none ∧
        entry.codeId ∈ retired.freedCodes) ∧
    (nextSys.runtime.epochPinCount entry.epoch ≠ 0 →
      HotSwap.retireCode nextSys.runtime entry.codeId = .error .prematureRetire) := by
  have hOldLive := wf.runtimeWF.codeSafe.dispatchLive id entry dispatched
  have hOldNotFreed := wf.runtimeWF.codeSafe.liveDisjointFreed entry.codeId (entry.page id) hOldLive
  have hCodeNe : candidateCode ≠ entry.codeId := by
    rintro rfl; rw [unusedCode] at hOldLive; cases hOldLive
  obtain ⟨_, hDispSelf, _, _, hPageOther, _, _, _, _⟩ :=
    HotSwap.hotswap_o1_contract_preserving wf.runtimeWF hSwapOk
  have hFreedEq := (HotSwap.applySwap_preserves wf.runtimeWF hSwapOk).2.2
  have hNextLive : nextSys.runtime.codePages[entry.codeId]? = some (entry.page id) :=
    (hPageOther entry.codeId hCodeNe.symm).trans hOldLive
  have hNextNotFreed : entry.codeId ∉ nextSys.runtime.freedCodes := by rw [hFreedEq]; exact hOldNotFreed
  have hNextDisp : nextSys.runtime.dispatch[id]?.map HotSwap.Entry.codeId = some candidateCode := by
    simp [hDispSelf]
  constructor
  · intro hZero
    have hRet : HotSwap.retireCode nextSys.runtime entry.codeId =
        .ok { nextSys.runtime with
          codePages := nextSys.runtime.codePages.erase entry.codeId
          freedCodes := nextSys.runtime.freedCodes.insert entry.codeId } := by
      simp [HotSwap.retireCode, hNextNotFreed, hNextLive, HotSwap.Entry.page, hNextDisp, hCodeNe, hZero]
    obtain ⟨hRetWF, _, _, hNone, hErased, hFreed⟩ := retireCode_preserves_unifiedWF nextWF hRet
    exact ⟨_, hRet, hRetWF, hNone, hErased, hFreed⟩
  · intro hPin; exact HotSwap.retireCode_premature_of_pinned hNextNotFreed hNextLive hPin

end SAL.Unified
