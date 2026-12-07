import SAL.Unified.RetireSound

namespace SAL.Unified

/-- End-to-end body-edit + incremental SACE compilation + O(1) hot-swap pipeline. -/
def applyBodyEditSwap (codec : ContractCodec) (exprOf : Sace.Body → Budget × Expr)
    (sys : UnifiedSystem) (id : Sace.SymId) (updated : Sace.Symbol)
    (candidateCode : HotSwap.CodeId) (allocOk : Bool) : Except UnifiedFault UnifiedSystem :=
  let newRepo := sys.repo.applyEdit id (some updated)
  match Sace.compileWorkSet (emitCompiled codec exprOf) sys.cache sys.repo newRepo [id] with
  | [(_, some (some artifact), _)] =>
      match HotSwap.applySwap sys.runtime id candidateCode
          (runtimeContract updated.contract) allocOk with
      | .ok nextRuntime =>
          let key := Sace.contentKey newRepo.contracts updated
          .ok ⟨newRepo, sys.cache.insert key (some (some artifact)), nextRuntime,
            sys.codeStore.insert candidateCode artifact⟩
      | .error fault => .error (.swapFault fault)
  | _ => .error .compileRejected

theorem bodyEdit_contracts_eq {repo : Sace.Repo} {id : Sace.SymId}
    {before : Sace.Symbol} {body : Sace.Body} (oldLookup : repo.lookup id = some before) :
    (repo.applyEdit id (some { before with body, refs := body.refs })).contracts =
      repo.contracts := by
  funext target
  by_cases h : target = id
  · subst h; simp [Sace.Repo.contracts, Sace.applyEdit_lookup_self, oldLookup]
  · have hCov := Sace.applyEdit_covered repo id
      (some { before with body, refs := body.refs }) target (by simpa using h)
    simp [Sace.Repo.contracts, hCov]

theorem bodyEdit_emit_eq {codec : ContractCodec} {exprOf : Sace.Body → Budget × Expr}
    {sys : UnifiedSystem} (wf : UnifiedWellFormed codec exprOf sys) {id : Sace.SymId}
    {before : Sace.Symbol} {body : Sace.Body} {budget : Budget} {expr : Expr}
    {ty : Ty} {erased : ErasedExpr} (oldLookup : sys.repo.lookup id = some before)
    (hBeforeId : before.id = id)
    (checks : Sace.checkSymbol sys.repo.contracts { before with body, refs := body.refs } = true)
    (hExpr : exprOf body = (budget, expr)) (compiled : SAL.compileClosed budget expr = .ok (ty, erased))
    (conforms : codec.tyId ty = before.contract.result ∧
      budget.all (fun e => decide (codec.effId e ∈ before.contract.effects)) = true) :
    let updated : Sace.Symbol := { before with body, refs := body.refs }
    let newRepo := sys.repo.applyEdit id (some updated)
    let key := Sace.contentKey newRepo.contracts updated
    let art : CompiledArtifact :=
      ⟨budget, expr, ty, erased, Codegen.compileWasm erased, Codegen.frameDepth erased⟩
    Sace.compileInput (emitCompiled codec exprOf) key = some (some art) ∧
    Sace.fullArtifacts (emitCompiled codec exprOf) newRepo id = some (some art) ∧
    (Sace.compileAt (emitCompiled codec exprOf) sys.cache newRepo id).1 = some (some art) := by
  let updated : Sace.Symbol := { before with body, refs := body.refs }
  let newRepo := sys.repo.applyEdit id (some updated)
  let key := Sace.contentKey newRepo.contracts updated
  let art : CompiledArtifact :=
    ⟨budget, expr, ty, erased, Codegen.compileWasm erased, Codegen.frameDepth erased⟩
  have hContracts : newRepo.contracts = sys.repo.contracts := bodyEdit_contracts_eq oldLookup
  have hCheckInput : Sace.checkInput key = true := by
    have hc := checks; simp only [Sace.checkSymbol, Bool.and_eq_true] at hc
    simpa [key, updated, hContracts] using hc.2
  have hEmit : emitCompiled codec exprOf key = some art :=
    emitCompiled_eq_some hExpr compiled conforms
  have hInput : Sace.compileInput (emitCompiled codec exprOf) key = some (some art) := by
    simp [Sace.compileInput, hCheckInput, hEmit]
  have hLookup : newRepo.lookup id = some updated := Sace.applyEdit_lookup_self ..
  have hFresh : Sace.compileFresh (emitCompiled codec exprOf) newRepo updated = some (some art) := by
    simpa [Sace.compileFresh, updated] using hInput
  have hCached := (Sace.cache_reuse_preserves_semantics wf.cacheSound newRepo updated).1
  refine ⟨hInput, ?_, ?_⟩
  · change Sace.fullArtifacts (emitCompiled codec exprOf) newRepo id = some (some art)
    simp only [Sace.fullArtifacts, hLookup, updated, hBeforeId, ↓reduceIte]; exact hFresh
  · change (Sace.compileAt (emitCompiled codec exprOf) sys.cache newRepo id).1 = some (some art)
    simp only [Sace.compileAt, hLookup, updated, hBeforeId, ↓reduceIte]; exact hCached.trans hFresh

theorem bodyEdit_applySwap_ok {state : HotSwap.RuntimeState} {id : Sace.SymId}
    {entry : HotSwap.Entry} {candidateCode : HotSwap.CodeId}
    (dispatched : state.dispatch[id]? = some entry)
    (unusedCode : state.codePages[candidateCode]? = none)
    (notFreed : candidateCode ∉ state.freedCodes) :
    HotSwap.applySwap state id candidateCode entry.contract true =
      .ok (HotSwap.applySwapState state id candidateCode entry.contract true) :=
  HotSwap.applySwap_ok_of_guards dispatched rfl rfl unusedCode notFreed

end SAL.Unified
