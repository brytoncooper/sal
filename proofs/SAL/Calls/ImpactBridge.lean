import SAL.Calls.HotSwapBridge

namespace SAL.Calls

/-- Theorem 3: If `caller` invokes `callee` via `.callSym callee _`, any contract change on
    `callee` forces `caller ∈ Sace.workSet oldRepo newRepo [callee]` (via `IndexExact`) AND
    causes `HotSwap.applySwap` to reject the breaking swap with `.error .abiMismatch`. -/
theorem contract_change_forces_caller_impact {codec : Unified.ContractCodec}
    {sys : CallSystem} {caller callee : Sace.SymId}
    {callerEntry calleeEntry : HotSwap.Entry} {callerArt : CallArtifact}
    {before updated : Sace.Symbol} {candidateCode : HotSwap.CodeId} {allocOk : Bool}
    (wf : CallSystemWellFormed codec sys)
    (hCallerDisp : sys.runtime.dispatch[caller]? = some callerEntry)
    (hCallerArt : sys.codeStore[callerEntry.codeId]? = some callerArt)
    (hCallsCallee : callee ∈ callerArt.body.refs)
    (hCalleeDisp : sys.runtime.dispatch[callee]? = some calleeEntry)
    (hOldLookup : sys.repo.lookup callee = some before)
    (hUpdId : updated.id = callee)
    (hContractChanged : updated.contract ≠ before.contract) :
    let newRepo : Sace.Repo := sys.repo.applyEdit callee (some updated)
    caller ∈ Sace.workSet sys.repo newRepo [callee] ∧
    newRepo.IndexExact ∧
    HotSwap.applySwap sys.runtime callee candidateCode
      (Unified.runtimeContract updated.contract) allocOk = .error .abiMismatch := by
  let newRepo : Sace.Repo := sys.repo.applyEdit callee (some updated)
  have hNewExact : newRepo.IndexExact :=
    Sace.applyEdit_preserves_indexExact wf.indexExact callee (some updated)
  obtain ⟨symCallee, _, hCalleeLook, hCalleeId, _, _, hCalleeEC, _⟩ :=
    wf.dispatchAligned callee calleeEntry hCalleeDisp
  have hBeforeEq : symCallee = before := Option.some.inj (hCalleeLook.symm.trans hOldLookup)
  subst hBeforeEq
  have hMismatch : Unified.runtimeContract updated.contract ≠ calleeEntry.contract := by
    rw [hCalleeEC]; exact Unified.runtimeContract_ne_of_ne hContractChanged
  have hAbiErr := HotSwap.applySwap_abiMismatch (candidateCode := candidateCode)
    (allocOk := allocOk) hCalleeDisp hMismatch
  have hInWork : caller ∈ Sace.workSet sys.repo newRepo [callee] := by
    rw [Sace.mem_workSet hNewExact]
    by_cases hSelf : caller = callee
    · exact .inl (by simp [hSelf])
    · obtain ⟨symCaller, art', hCLook, _, hCArt', _, _, hCRefs⟩ :=
        wf.dispatchAligned caller callerEntry hCallerDisp
      have hSameArt : art' = callerArt := Option.some.inj (hCArt'.symm.trans hCallerArt)
      subst hSameArt
      have hCalleeRef : callee ∈ symCaller.refs := hCRefs callee hCallsCallee
      have hNewCallerLook : newRepo.lookup caller = some symCaller :=
        (Sace.applyEdit_covered sys.repo callee (some updated) caller (by simpa using hSelf)).trans hCLook
      have hContractsNe : sys.repo.contracts callee ≠ newRepo.contracts callee := by
        have hOldC : sys.repo.contracts callee = some symCallee.contract := by
          simp [Sace.Repo.contracts, hOldLookup, hCalleeId]
        have hNewC : newRepo.contracts callee = some updated.contract := by
          simp [newRepo, Sace.Repo.contracts, Sace.applyEdit_lookup_self, hUpdId]
        rw [hOldC, hNewC]; intro hEq; exact hContractChanged (Option.some.inj hEq).symm
      exact .inr ⟨callee, by simp, hContractsNe, symCaller, hNewCallerLook, hCalleeRef⟩
  exact ⟨hInWork, hNewExact, hAbiErr⟩

/-- `SymContract`-level specialization of Theorem 3 via `SymContract.toSace_ne_of_ne`. -/
theorem symContract_change_forces_caller_impact {codec : Unified.ContractCodec}
    {sys : CallSystem} {caller callee : Sace.SymId}
    {callerEntry calleeEntry : HotSwap.Entry} {callerArt calleeArt : CallArtifact}
    {before updated : Sace.Symbol} {newContract : SymContract}
    {candidateCode : HotSwap.CodeId} {allocOk : Bool}
    (wf : CallSystemWellFormed codec sys)
    (hCallerDisp : sys.runtime.dispatch[caller]? = some callerEntry)
    (hCallerArt : sys.codeStore[callerEntry.codeId]? = some callerArt)
    (hCallsCallee : callee ∈ callerArt.body.refs)
    (hCalleeDisp : sys.runtime.dispatch[callee]? = some calleeEntry)
    (hCalleeArt : sys.codeStore[calleeEntry.codeId]? = some calleeArt)
    (hOldLookup : sys.repo.lookup callee = some before)
    (hUpdId : updated.id = callee)
    (hUpdContract : updated.contract = newContract.toSace codec)
    (hChanged : newContract ≠ calleeArt.contract) :
    let newRepo : Sace.Repo := sys.repo.applyEdit callee (some updated)
    caller ∈ Sace.workSet sys.repo newRepo [callee] ∧
    newRepo.IndexExact ∧
    HotSwap.applySwap sys.runtime callee candidateCode
      (newContract.toRuntime codec) allocOk = .error .abiMismatch := by
  obtain ⟨sym0, art0, hLook0, _, hArt0, hSym0C, _, _⟩ := wf.dispatchAligned callee calleeEntry hCalleeDisp
  have hS : sym0 = before := Option.some.inj (hLook0.symm.trans hOldLookup); subst hS
  have hA : art0 = calleeArt := Option.some.inj (hArt0.symm.trans hCalleeArt); subst hA
  have hNe : updated.contract ≠ sym0.contract := by
    rw [hUpdContract, hSym0C]; exact SymContract.toSace_ne_of_ne codec hChanged
  simpa [SymContract.toRuntime, hUpdContract] using
    contract_change_forces_caller_impact (candidateCode := candidateCode) (allocOk := allocOk)
      wf hCallerDisp hCallerArt hCallsCallee hCalleeDisp hOldLookup hUpdId hNe

end SAL.Calls
