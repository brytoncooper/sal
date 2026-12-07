import SAL.GpuShaderModel
import SAL.GpuShaderExec

namespace SAL.GpuShader

/-- Theorem 1 (Zero-Alloc & Effect Purity): any GPU-admissible function emits no
    `alloc`, `io`, `log`, `net`, `hw`, or `ffi` effects along any execution trace. -/
theorem gpu_shader_zero_alloc {cg : CallGraph} {rank : Nat → Nat} {fn : GpuFnSpec}
    (hadm : GpuAdmissibleFn cg rank fn) {trace : List GpuEffect}
    (htrace : TraceRespectsBudget fn.effects trace) :
    trace = [] ∧ ∀ e : GpuEffect, e ∉ trace := by
  have hnone : ∀ e : GpuEffect, e ∉ trace := by
    intro e he
    have hmem := htrace e he
    rw [hadm.pure] at hmem
    cases hmem
  cases trace with
  | nil => exact ⟨rfl, hnone⟩
  | cons hd tl => exact False.elim (hnone hd (by simp))

/-- Theorem 2 (Data-Race-Free Parallel Workgroup Lanes): disjoint `edit` buffer regions
    across distinct workgroup invocations (`laneId₁ ≠ laneId₂`) commute and produce
    identical final GPU memory regardless of scheduling order. -/
theorem gpu_shader_race_free_lanes
    (laneRegion : Nat → Nat → Prop)
    (hdisj : ∀ i j, i ≠ j → DisjointRegions (laneRegion i) (laneRegion j))
    {laneId₁ laneId₂ : Nat} (hne : laneId₁ ≠ laneId₂)
    {ws₁ ws₂ : List (Nat × Int)}
    (h₁ : WritesInRegion (laneRegion laneId₁) ws₁)
    (h₂ : WritesInRegion (laneRegion laneId₂) ws₂)
    (mem : GpuMem) :
    applyWrites (applyWrites mem ws₁) ws₂ = applyWrites (applyWrites mem ws₂) ws₁ :=
  applyWrites_comm (hdisj laneId₁ laneId₂ hne) h₁ h₂ mem

private theorem callChain_depth_le_rank {cg : CallGraph} {rank : Nat → Nat}
    (hacyc : CallGraphAcyclic cg rank) {f d : Nat} (hchain : CallChain cg f d) :
    d ≤ rank f := by
  induction hchain with
  | leaf _ => exact Nat.zero_le _
  | @call u v k hedge _ ih =>
    have hlt : rank v < rank u := hacyc u v hedge
    exact Nat.le_trans (Nat.succ_le_succ ih) hlt

/-- Theorem 3 (Bounded Call Depth & No WGSL Recursion): every call chain in an
    acyclic ranked call graph has stack depth `≤ maxRank`. -/
theorem gpu_shader_terminating_call_depth {cg : CallGraph} {rank : Nat → Nat}
    {fn : GpuFnSpec} (hadm : GpuAdmissibleFn cg rank fn)
    {f d maxRank : Nat} (hchain : CallChain cg f d) (hbound : rank f ≤ maxRank) :
    d ≤ maxRank :=
  Nat.le_trans (callChain_depth_le_rank hadm.acyclic hchain) hbound

/-- Direct recursion is impossible in any GPU-admissible call graph. -/
theorem gpu_shader_no_self_recursion {cg : CallGraph} {rank : Nat → Nat}
    {fn : GpuFnSpec} (hadm : GpuAdmissibleFn cg rank fn) (f : Nat) :
    f ∉ cg.callees f := by
  intro hself
  exact Nat.lt_irrefl (rank f) (hadm.acyclic f f hself)

private theorem evalGpu_pure_host_indep (e : GpuExpr) (hpure : ∀ eff, eff ∉ exprEffects e)
    (host₁ host₂ : HostEnv) (env : Nat → Int) :
    evalGpu host₁ env e = evalGpu host₂ env e := by
  induction e with
  | lit _ | var _ => rfl
  | add a b iha ihb =>
    have ha := iha (fun eff he => hpure eff (by simp [exprEffects, he]))
    have hb := ihb (fun eff he => hpure eff (by simp [exprEffects, he]))
    simp [evalGpu, ha, hb]
  | sub a b iha ihb =>
    have ha := iha (fun eff he => hpure eff (by simp [exprEffects, he]))
    have hb := ihb (fun eff he => hpure eff (by simp [exprEffects, he]))
    simp [evalGpu, ha, hb]
  | mul a b iha ihb =>
    have ha := iha (fun eff he => hpure eff (by simp [exprEffects, he]))
    have hb := ihb (fun eff he => hpure eff (by simp [exprEffects, he]))
    simp [evalGpu, ha, hb]
  | ite c t f ihc iht ihf =>
    have hc := ihc (fun eff he => hpure eff (by simp [exprEffects, he]))
    have ht := iht (fun eff he => hpure eff (by simp [exprEffects, he]))
    have hf := ihf (fun eff he => hpure eff (by simp [exprEffects, he]))
    simp [evalGpu, hc, ht, hf]
  | hostOp eff _ =>
    exact False.elim (hpure eff (by simp [exprEffects]))

/-- Theorem 4 (Host-Independent Determinism): pure GPU kernel evaluation produces
    the exact same result across arbitrary host environments. -/
theorem gpu_shader_deterministic {cg : CallGraph} {rank : Nat → Nat} {fn : GpuFnSpec}
    (hadm : GpuAdmissibleFn cg rank fn) {e : GpuExpr}
    (hbudget : TraceRespectsBudget fn.effects (exprEffects e))
    (host₁ host₂ : HostEnv) (env : Nat → Int) :
    evalGpu host₁ env e = evalGpu host₂ env e := by
  have hpure : ∀ eff, eff ∉ exprEffects e := (gpu_shader_zero_alloc hadm hbudget).2
  exact evalGpu_pure_host_indep e hpure host₁ host₂ env

end SAL.GpuShader
