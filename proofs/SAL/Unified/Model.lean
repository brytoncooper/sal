import SAL.Unified.Artifact

namespace SAL.Unified

/-- Distinct fault classification separating compilation/conformance rejection from HotSwap faults. -/
inductive UnifiedFault where
  | compileRejected
  | swapFault (fault : HotSwap.SwapFault)
  deriving DecidableEq, Repr

/-- Unified live SAL system coupling SACE, cache, HotSwap runtime, and WASM code store. -/
structure UnifiedSystem where
  repo : Sace.Repo
  cache : Sace.Cache (Option CompiledArtifact)
  runtime : HotSwap.RuntimeState
  codeStore : Std.TreeMap HotSwap.CodeId CompiledArtifact

/-- Cross-layer consistency invariants coupling SACE, cache, HotSwap, and code store. -/
structure UnifiedWellFormed (codec : ContractCodec) (exprOf : Sace.Body → Budget × Expr)
    (sys : UnifiedSystem) : Prop where
  repoSound : Sace.RepoSound sys.repo
  indexExact : sys.repo.IndexExact
  cacheSound : sys.cache.Sound (emitCompiled codec exprOf)
  runtimeWF : HotSwap.WellFormed sys.runtime
  dispatchAligned : ∀ (id : Sace.SymId) (entry : HotSwap.Entry),
    sys.runtime.dispatch[id]? = some entry →
    ∃ sym, sys.repo.lookup id = some sym ∧ sym.id = id ∧
      entry.contract = runtimeContract sym.contract
  codeStoreExact : ∀ (cid : HotSwap.CodeId),
    (sys.codeStore[cid]?).isSome ↔ (sys.runtime.codePages[cid]?).isSome
  codeStoreLive : ∀ (codeId : HotSwap.CodeId) (page : HotSwap.CodePage),
    sys.runtime.codePages[codeId]? = some page →
    ∃ artifact, sys.codeStore[codeId]? = some artifact ∧ ArtifactSound artifact ∧
      ∃ c : Sace.Contract, runtimeContract c = page.contract ∧
        ArtifactConforms codec c artifact
  dispatchArtifact : ∀ (id : Sace.SymId) (entry : HotSwap.Entry),
    sys.runtime.dispatch[id]? = some entry →
    ∃ artifact, sys.codeStore[entry.codeId]? = some artifact ∧
      Sace.fullArtifacts (emitCompiled codec exprOf) sys.repo id = some (some artifact)

def retireUnified (sys : UnifiedSystem) (codeId : HotSwap.CodeId) :
    Except HotSwap.SwapFault UnifiedSystem :=
  match HotSwap.retireCode sys.runtime codeId with
  | .ok nextRuntime =>
      .ok { sys with runtime := nextRuntime, codeStore := sys.codeStore.erase codeId }
  | .error fault => .error fault

end SAL.Unified
