import SAL.Calls.Typing
import SAL.HotSwap.Safety

namespace SAL.Calls

/-- Compiled/verified symbol artifact pairing its typed contract with its executable body. -/
structure CallArtifact where
  contract : SymContract
  body : CallExpr
  deriving DecidableEq, Repr

/-- Live multi-symbol system coupling SACE's symbol repo, HotSwap's runtime, and artifact store. -/
structure CallSystem where
  repo : Sace.Repo
  runtime : HotSwap.RuntimeState
  codeStore : Std.TreeMap HotSwap.CodeId CallArtifact

/-- Executable contract table derived from live dispatched symbols and their artifacts. -/
def CallSystem.contractTable (sys : CallSystem) (id : Sace.SymId) : Option SymContract :=
  match sys.runtime.dispatch[id]? with
  | none => none
  | some entry => (sys.codeStore[entry.codeId]?).map CallArtifact.contract

/-- Cross-layer invariant tying SACE static call graph, HotSwap dispatch, and typed `CallArtifact`s. -/
structure CallSystemWellFormed (codec : Unified.ContractCodec) (sys : CallSystem) : Prop where
  repoSound : Sace.RepoSound sys.repo
  indexExact : sys.repo.IndexExact
  runtimeWF : HotSwap.WellFormed sys.runtime
  codeStoreExact : ∀ (cid : HotSwap.CodeId),
    (sys.codeStore[cid]?).isSome ↔ (sys.runtime.codePages[cid]?).isSome
  dispatchAligned : ∀ (id : Sace.SymId) (entry : HotSwap.Entry),
    sys.runtime.dispatch[id]? = some entry →
      ∃ sym art, sys.repo.lookup id = some sym ∧ sym.id = id ∧
        sys.codeStore[entry.codeId]? = some art ∧
        sym.contract = art.contract.toSace codec ∧
        entry.contract = Unified.runtimeContract sym.contract ∧
        (∀ target ∈ art.body.refs, target ∈ sym.refs)
  allPagesTyped : ∀ (cid : HotSwap.CodeId) (art : CallArtifact),
    sys.codeStore[cid]? = some art →
      checkSymBody sys.contractTable art.contract art.body = .ok ()

theorem CallSystemWellFormed.contractTable_dispatch {codec : Unified.ContractCodec}
    {sys : CallSystem} (wf : CallSystemWellFormed codec sys) {id : Sace.SymId} {c : SymContract}
    (hTab : sys.contractTable id = some c) :
    ∃ entry art, sys.runtime.dispatch[id]? = some entry ∧
      sys.codeStore[entry.codeId]? = some art ∧ art.contract = c ∧
      sys.runtime.codePages[entry.codeId]? = some (entry.page id) ∧
      entry.codeId ∉ sys.runtime.freedCodes := by
  unfold CallSystem.contractTable at hTab
  cases hDisp : sys.runtime.dispatch[id]? with
  | none => simp [hDisp] at hTab
  | some entry =>
    simp only [hDisp] at hTab
    cases hArt : sys.codeStore[entry.codeId]? with
    | none => simp [hArt] at hTab
    | some art =>
      simp only [hArt, Option.map_some, Option.some.injEq] at hTab
      have hLive := wf.runtimeWF.codeSafe.dispatchLive id entry hDisp
      have hNotFreed := wf.runtimeWF.codeSafe.liveDisjointFreed entry.codeId (entry.page id) hLive
      exact ⟨entry, art, rfl, hArt, hTab, hLive, hNotFreed⟩

theorem CallSystemWellFormed.contractTable_agrees_repo {codec : Unified.ContractCodec}
    {sys : CallSystem} (wf : CallSystemWellFormed codec sys) {id : Sace.SymId} {c : SymContract}
    (hTab : sys.contractTable id = some c) :
    sys.repo.contracts id = some (c.toSace codec) := by
  obtain ⟨entry, art, hDisp, hArt, hEq, _, _⟩ := wf.contractTable_dispatch hTab
  obtain ⟨sym, art', hLook, hId, hArt', hSymC, _, _⟩ := wf.dispatchAligned id entry hDisp
  have hSame : art' = art := Option.some.inj (hArt'.symm.trans hArt)
  subst hSame; subst hEq
  simp [Sace.Repo.contracts, hLook, hId, hSymC]

theorem CallSystemWellFormed.dispatch_executeCode {codec : Unified.ContractCodec}
    {sys : CallSystem} (wf : CallSystemWellFormed codec sys) {id : Sace.SymId}
    {entry : HotSwap.Entry} (hDisp : sys.runtime.dispatch[id]? = some entry) :
    HotSwap.executeCode sys.runtime entry.codeId = .ok (entry.page id) := by
  have hLive := wf.runtimeWF.codeSafe.dispatchLive id entry hDisp
  have hNotFreed := wf.runtimeWF.codeSafe.liveDisjointFreed entry.codeId (entry.page id) hLive
  simp [HotSwap.executeCode, hNotFreed, hLive]

theorem CallSystemWellFormed.withRuntime {codec : Unified.ContractCodec} {sys : CallSystem}
    (wf : CallSystemWellFormed codec sys) {nextRt : HotSwap.RuntimeState}
    (hRtWF : HotSwap.WellFormed nextRt)
    (hDisp : nextRt.dispatch = sys.runtime.dispatch)
    (hPages : nextRt.codePages = sys.runtime.codePages) :
    CallSystemWellFormed codec { sys with runtime := nextRt } := by
  have hTab : ({ sys with runtime := nextRt } : CallSystem).contractTable = sys.contractTable := by
    funext id; simp [CallSystem.contractTable, hDisp]
  refine ⟨wf.repoSound, wf.indexExact, hRtWF, ?_, ?_, ?_⟩
  · intro cid; simpa [hPages] using wf.codeStoreExact cid
  · intro id entry hD; exact wf.dispatchAligned id entry (by simpa [hDisp] using hD)
  · intro cid art hA; rw [hTab]; exact wf.allPagesTyped cid art hA

end SAL.Calls
