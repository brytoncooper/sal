import SAL.Calls.Soundness
import SAL.Sace.Locality

namespace SAL.Calls

/-- Theorem 2: Contract-preserving O(1) body hot-swap on `callee` requires ZERO caller
    recompilation (`workSet = [callee]`), preserves `CallSystemWellFormed` and `contractTable`
    for ALL unmodified callers, and immediately routes unmodified callers through `newArt` with
    full type/effect/Secret/must/epoch-pin soundness. -/
theorem hotswap_preserves_caller_soundness {codec : Unified.ContractCodec}
    {sys : CallSystem} {callee : Sace.SymId} {before : Sace.Symbol}
    {newBody : Sace.Body} {newArt : CallArtifact}
    {candidateCode : HotSwap.CodeId} {nextRuntime : HotSwap.RuntimeState}
    (wf : CallSystemWellFormed codec sys)
    (hOldLookup : sys.repo.lookup callee = some before)
    (hSameContract : newArt.contract.toSace codec = before.contract)
    (hRefsSub : ∀ target ∈ newArt.body.refs, target ∈ newBody.refs)
    (hSaceCheck : Sace.checkSymbol sys.repo.contracts
      { before with body := newBody, refs := newBody.refs } = true)
    (hBodyTyped : checkSymBody sys.contractTable newArt.contract newArt.body = .ok ())
    (hSwap : HotSwap.applySwap sys.runtime callee candidateCode
      (newArt.contract.toRuntime codec) true = .ok nextRuntime) :
    let updated : Sace.Symbol := { before with body := newBody, refs := newBody.refs }
    let newRepo : Sace.Repo := sys.repo.applyEdit callee (some updated)
    let nextSys : CallSystem := ⟨newRepo, nextRuntime, sys.codeStore.insert candidateCode newArt⟩
    (Sace.workSet sys.repo newRepo [callee]).toList = [callee] ∧
    CallSystemWellFormed codec nextSys ∧
    nextSys.contractTable = sys.contractTable ∧
    nextSys.runtime.dispatch[callee]? =
      some ⟨newArt.contract.toRuntime codec, candidateCode, sys.runtime.nextEpoch⟩ ∧
    nextSys.codeStore[candidateCode]? = some newArt ∧
    (∀ other, other ≠ callee →
      nextSys.runtime.dispatch[other]? = sys.runtime.dispatch[other]? ∧
      (∀ e, sys.runtime.dispatch[other]? = some e →
        nextSys.codeStore[e.codeId]? = sys.codeStore[e.codeId]?)) := by
  let updated : Sace.Symbol := { before with body := newBody, refs := newBody.refs }
  let newRepo : Sace.Repo := sys.repo.applyEdit callee (some updated)
  let nextSys : CallSystem := ⟨newRepo, nextRuntime, sys.codeStore.insert candidateCode newArt⟩
  obtain ⟨hWork, hRepoSound, hIndex⟩ :=
    Sace.applyEdit_body_locality_o1 wf.repoSound wf.indexExact hOldLookup hSaceCheck
  obtain ⟨⟨prev, hPrevDisp, _⟩, _, hUnused, _, _⟩ := HotSwap.applySwap_success hSwap
  obtain ⟨_, hDispSelf, hDispOther, hPageSelf, hPageOther, _, hNextRtWF, _, _⟩ :=
    HotSwap.hotswap_o1_contract_preserving wf.runtimeWF hSwap
  obtain ⟨sym0, oldArt, hSym0, hSym0Id, hOldArt, hSym0C, _, _⟩ :=
    wf.dispatchAligned callee prev hPrevDisp
  have hBeforeEq : sym0 = before := Option.some.inj (hSym0.symm.trans hOldLookup); subst hBeforeEq
  have hNewArtContractEq : newArt.contract = oldArt.contract :=
    SymContract.toSace_injective codec (hSameContract.trans hSym0C)
  have hCodeNe : ∀ (other : Sace.SymId) (e : HotSwap.Entry),
      sys.runtime.dispatch[other]? = some e → candidateCode ≠ e.codeId := by
    intro other e hD hEq; subst hEq
    have hLive := wf.runtimeWF.codeSafe.dispatchLive other e hD
    rw [hUnused] at hLive; cases hLive
  have hTabEq : nextSys.contractTable = sys.contractTable := by
    funext id; unfold CallSystem.contractTable
    by_cases hEq : id = callee
    · subst id; simp [nextSys, hDispSelf, hPrevDisp, hOldArt, hNewArtContractEq]
    · simp only [nextSys, hDispOther id hEq]
      cases hD : sys.runtime.dispatch[id]? with
      | none => rfl
      | some e => simp [Std.TreeMap.getElem?_insert, hCodeNe id e hD]
  have hCovered := Sace.applyEdit_covered sys.repo callee (some updated)
  have hNextWF : CallSystemWellFormed codec nextSys := by
    refine ⟨hRepoSound, hIndex, hNextRtWF, ?_, ?_, ?_⟩
    · intro cid; by_cases hEq : cid = candidateCode
      · subst cid; simp [nextSys, hPageSelf]
      · simp only [nextSys, hPageOther cid hEq]
        simpa [Std.TreeMap.getElem?_insert, Ne.symm hEq] using wf.codeStoreExact cid
    · intro id entry hD; by_cases hEq : id = callee
      · subst id
        have hE : entry = ⟨newArt.contract.toRuntime codec, candidateCode, sys.runtime.nextEpoch⟩ :=
          Option.some.inj (hD.symm.trans hDispSelf); subst hE
        refine ⟨updated, newArt, Sace.applyEdit_lookup_self sys.repo callee (some updated),
          hSym0Id, by simp [nextSys], hSameContract.symm, ?_, hRefsSub⟩
        simp [updated, SymContract.toRuntime, hSameContract]
      · rw [hDispOther id hEq] at hD
        obtain ⟨sym, art, hLook, hId, hArt, hSC, hEC, hRefs⟩ := wf.dispatchAligned id entry hD
        exact ⟨sym, art, (hCovered id (by simpa using hEq)).trans hLook, hId,
          by simpa [nextSys, Std.TreeMap.getElem?_insert, hCodeNe id entry hD] using hArt,
          hSC, hEC, hRefs⟩
    · intro cid art hA; rw [hTabEq]; by_cases hEq : cid = candidateCode
      · subst cid
        have hArtEq : art = newArt := Option.some.inj (hA.symm.trans (by simp [nextSys]))
        exact hArtEq ▸ hBodyTyped
      · have hOldA : sys.codeStore[cid]? = some art := by
          simpa [nextSys, Std.TreeMap.getElem?_insert, Ne.symm hEq] using hA
        exact wf.allPagesTyped cid art hOldA
  refine ⟨hWork, hNextWF, hTabEq, hDispSelf, by simp, ?_⟩
  intro other hNe
  exact ⟨hDispOther other hNe, fun e hD => by
    simp [Std.TreeMap.getElem?_insert, hCodeNe other e hD]⟩

end SAL.Calls
