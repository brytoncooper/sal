import SAL.Unified.Model

namespace SAL.Unified

/-- Full CoreSoundness + CodegenRefinement execution contract for any compiled artifact. -/
def ArtifactExecSound (a : CompiledArtifact) : Prop :=
  ∀ {store : Store} {ledger : Ledger} {wstate : Codegen.Wasm.WasmState},
    StateTyped store ledger [] →
    Codegen.FrameAligned store.erase wstate →
    a.peakDepth ≤ wstate.sp →
    ∃ result consumed final,
      eval a.expr store ledger = .ok result ∧
      result.value.type = a.ty ∧ result.value.Valid ∧
      result.store.context = [] ∧ result.store.Valid ∧
      evalErased a.erased store.erase = .ok (result.value.erase, result.trace) ∧
      Codegen.Wasm.execWasm a.wasm wstate = .ok final ∧
      final.stack = Codegen.Wasm.encodeVal result.value.erase :: wstate.stack ∧
      final.trace = wstate.trace ++ result.trace ∧
      final.sp = wstate.sp ∧ final.memory.length = wstate.memory.length ∧
      (∀ addr, wstate.sp ≤ addr → final.memory[addr]? = wstate.memory[addr]?) ∧
      (∀ vs, ∃ fvs, Codegen.Wasm.execWasm a.wasm { wstate with stack := vs } = .ok fvs ∧
        fvs.stack = Codegen.Wasm.encodeVal result.value.erase :: vs) ∧
      (∀ event ∈ final.trace.drop wstate.trace.length, event.effect ∈ a.budget) ∧
      (∀ event ∈ result.trace, event.effect ∈ a.budget) ∧
      (∀ entry ∈ result.audit, entry.effect.isSink = true → entry.argument.type.secret = false) ∧
      (a.budget = [] → ∀ (host₁ host₂ : HostEnv) (h₁ h₂ : Nat),
        ∃ r₁ r₂,
          evalHost host₁ h₁ a.expr store ledger = .ok r₁ ∧
          evalHost host₂ h₂ a.expr store ledger = .ok r₂ ∧
          r₁.value = result.value ∧ r₁.store = result.store ∧ r₁.ledger = result.ledger ∧
          r₁.value = r₂.value ∧ r₁.store = r₂.store ∧ r₁.ledger = r₂.ledger ∧
          result.trace = [] ∧ r₁.trace = [] ∧ r₂.trace = [] ∧
          r₁.hostState = h₁ ∧ r₂.hostState = h₂) ∧
      ledger.next ≤ result.ledger.next ∧
      result.ledger.spent = consumed ++ ledger.spent ∧
      (∀ id, consumed.count id =
        if id < ledger.next then Store.owns id store
        else if id < result.ledger.next then 1 else 0) ∧
      (∀ id, ledger.next ≤ id → id < result.ledger.next → consumed.count id = 1)

theorem artifact_exec_sound {a : CompiledArtifact} (sound : ArtifactSound a) :
    ArtifactExecSound a := by
  intro store ledger wstate typed aligned space
  obtain ⟨result, consumed, runs, vty, vvalid, ctx, svalid, erasedRuns,
    effs, secrets, advances, journal, total, freshCons⟩ :=
    compile_closed_sound sound.compiled typed
  have hDepth : Codegen.frameDepth a.erased ≤ wstate.sp := sound.depthEq ▸ space
  obtain ⟨final, wasmRuns, stack, trace, sp, len, memPres⟩ :=
    Codegen.wasm_refines_evalErased erasedRuns aligned hDepth
  have wasmRuns' : Codegen.Wasm.execWasm a.wasm wstate = .ok final := by
    rw [sound.wasmEq]; exact wasmRuns
  refine ⟨result, consumed, final, runs, vty, vvalid, ctx, svalid, erasedRuns,
    wasmRuns', stack, trace, sp, len, memPres, ?_, ?_, effs, secrets, ?_,
    advances, journal, total, freshCons⟩
  · intro vs
    rw [sound.wasmEq]
    exact Codegen.wasm_stack_discipline vs erasedRuns aligned hDepth
  · simpa [trace] using effs
  · intro hPure host₁ host₂ h₁ h₂
    obtain ⟨typing, _, _⟩ := compileClosed_typing sound.compiled
    rw [hPure] at typing
    obtain ⟨other, r₁, r₂, otherRuns, hRun₁, hRun₂, hv1, hs1, hl1, hv2, hs2, hl2,
      ht0, ht1, ht2, hh1, hh2⟩ := pure_determinism typing typed host₁ host₂ h₁ h₂
    have hSame : other = result := Except.ok.inj (otherRuns.symm.trans runs)
    subst other
    exact ⟨r₁, r₂, hRun₁, hRun₂, hv1, hs1, hl1, hv2, hs2, hl2, ht0, ht1, ht2, hh1, hh2⟩

theorem unified_execute_dispatched {codec : ContractCodec}
    {exprOf : Sace.Body → Budget × Expr} {sys : UnifiedSystem}
    (wf : UnifiedWellFormed codec exprOf sys) {id : Sace.SymId} {entry : HotSwap.Entry}
    (dispatched : sys.runtime.dispatch[id]? = some entry) :
    HotSwap.executeCode sys.runtime entry.codeId = .ok (entry.page id) ∧
    ∃ sym artifact, sys.repo.lookup id = some sym ∧
      sys.codeStore[entry.codeId]? = some artifact ∧
      Sace.fullArtifacts (emitCompiled codec exprOf) sys.repo id = some (some artifact) ∧
      ArtifactSound artifact ∧ ArtifactConforms codec sym.contract artifact ∧
      ArtifactExecSound artifact := by
  obtain ⟨sym, hLookup, _, hContractEq⟩ := wf.dispatchAligned id entry dispatched
  have hLive := wf.runtimeWF.codeSafe.dispatchLive id entry dispatched
  have hNotFreed := wf.runtimeWF.codeSafe.liveDisjointFreed entry.codeId (entry.page id) hLive
  obtain ⟨a1, hStore1, hSound, c, hRc, hConf⟩ := wf.codeStoreLive entry.codeId (entry.page id) hLive
  obtain ⟨a2, hStore2, hFull⟩ := wf.dispatchArtifact id entry dispatched
  have hEq : a1 = a2 := Option.some.inj (hStore1.symm.trans hStore2)
  subst a2
  have hcEq : c = sym.contract :=
    runtimeContract_injective (hRc.trans hContractEq)
  subst hcEq
  exact ⟨by simp [HotSwap.executeCode, hNotFreed, hLive],
    ⟨sym, a1, hLookup, hStore1, hFull, hSound, hConf, artifact_exec_sound hSound⟩⟩

theorem unified_execute_active_call {codec : ContractCodec}
    {exprOf : Sace.Body → Budget × Expr} {sys : UnifiedSystem}
    (wf : UnifiedWellFormed codec exprOf sys) {call : HotSwap.ActiveCall}
    (active : call ∈ sys.runtime.activeCalls) :
    HotSwap.executeCode sys.runtime call.codeId = .ok call.page ∧
    ∃ artifact, sys.codeStore[call.codeId]? = some artifact ∧
      ArtifactSound artifact ∧
      (∃ c : Sace.Contract, runtimeContract c = call.contract ∧
        ArtifactConforms codec c artifact) ∧
      ArtifactExecSound artifact := by
  have hLive := wf.runtimeWF.codeSafe.callsLive call active
  have hNotFreed := wf.runtimeWF.codeSafe.liveDisjointFreed call.codeId call.page hLive
  obtain ⟨artifact, hStore, hSound, hConf⟩ := wf.codeStoreLive call.codeId call.page hLive
  exact ⟨by simp [HotSwap.executeCode, hNotFreed, hLive],
    ⟨artifact, hStore, hSound, hConf, artifact_exec_sound hSound⟩⟩

end SAL.Unified
