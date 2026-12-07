import SAL.Unified.Model

namespace SAL.Unified

theorem enterCall_preserves_unifiedWF {codec : ContractCodec}
    {exprOf : Sace.Body → Budget × Expr} {sys : UnifiedSystem}
    (wf : UnifiedWellFormed codec exprOf sys)
    (hEnter : HotSwap.enterCall sys.runtime symId callId mustIds = .ok nextRuntime) :
    UnifiedWellFormed codec exprOf { sys with runtime := nextRuntime } := by
  obtain ⟨hNextWF, _, _⟩ := HotSwap.enterCall_preserves wf.runtimeWF hEnter
  unfold HotSwap.enterCall at hEnter
  split at hEnter; · contradiction
  split at hEnter; · contradiction
  split at hEnter; · contradiction
  split at hEnter; · contradiction
  dsimp only at hEnter
  split at hEnter
  · cases hEnter
    exact ⟨wf.repoSound, wf.indexExact, wf.cacheSound, hNextWF,
      wf.dispatchAligned, wf.codeStoreExact, wf.codeStoreLive, wf.dispatchArtifact⟩
  · contradiction

theorem finishCall_preserves_unifiedWF {codec : ContractCodec}
    {exprOf : Sace.Body → Budget × Expr} {sys : UnifiedSystem}
    (wf : UnifiedWellFormed codec exprOf sys)
    (hFinish : HotSwap.finishCallReturning sys.runtime callId consumed returned = .ok nextRuntime) :
    UnifiedWellFormed codec exprOf { sys with runtime := nextRuntime } := by
  obtain ⟨hNextWF, _, _⟩ := HotSwap.finishCall_preserves wf.runtimeWF hFinish
  unfold HotSwap.finishCallReturning at hFinish
  split at hFinish; · contradiction
  dsimp only at hFinish
  split at hFinish; · contradiction
  split at hFinish
  · cases hFinish
    exact ⟨wf.repoSound, wf.indexExact, wf.cacheSound, hNextWF,
      wf.dispatchAligned, wf.codeStoreExact, wf.codeStoreLive, wf.dispatchArtifact⟩
  · contradiction

end SAL.Unified
