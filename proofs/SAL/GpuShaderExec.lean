import SAL.GpuShaderModel

namespace SAL.GpuShader

/-- Every effect emitted during execution must belong to the declared budget. -/
def TraceRespectsBudget (budget trace : List GpuEffect) : Prop :=
  ∀ e, e ∈ trace → e ∈ budget

/-- Word-addressed GPU buffer memory. -/
abbrev GpuMem := Nat → Int

def writeAddr (mem : GpuMem) (addr : Nat) (val : Int) : GpuMem :=
  fun a => if a = addr then val else mem a

def applyWrites (mem : GpuMem) : List (Nat × Int) → GpuMem
  | [] => mem
  | (a, v) :: rest => applyWrites (writeAddr mem a v) rest

def WritesInRegion (region : Nat → Prop) (ws : List (Nat × Int)) : Prop :=
  ∀ p, p ∈ ws → region p.1

def DisjointRegions (r₁ r₂ : Nat → Prop) : Prop :=
  ∀ a, ¬ (r₁ a ∧ r₂ a)

theorem writeAddr_comm (mem : GpuMem) {a₁ a₂ : Nat} (hne : a₁ ≠ a₂) (v₁ v₂ : Int) :
    writeAddr (writeAddr mem a₁ v₁) a₂ v₂ = writeAddr (writeAddr mem a₂ v₂) a₁ v₁ := by
  funext a
  simp only [writeAddr]
  by_cases h2 : a = a₂
  · subst h2
    have h1 : a ≠ a₁ := fun h => hne h.symm
    simp [h1]
  · simp [h2]

theorem applyWrites_writeAddr_comm (mem : GpuMem) {a : Nat} (v : Int)
    {ws : List (Nat × Int)} (hfresh : ∀ p, p ∈ ws → p.1 ≠ a) :
    writeAddr (applyWrites mem ws) a v = applyWrites (writeAddr mem a v) ws := by
  induction ws generalizing mem with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : hd.1 ≠ a := hfresh hd (by simp)
    have htl : ∀ p, p ∈ tl → p.1 ≠ a := fun p hp => hfresh p (by simp [hp])
    simp only [applyWrites]
    rw [ih (writeAddr mem hd.1 hd.2) htl, writeAddr_comm mem hhd hd.2 v]

theorem applyWrites_comm {r₁ r₂ : Nat → Prop} (hdisj : DisjointRegions r₁ r₂)
    {ws₁ ws₂ : List (Nat × Int)} (h₁ : WritesInRegion r₁ ws₁) (h₂ : WritesInRegion r₂ ws₂)
    (mem : GpuMem) :
    applyWrites (applyWrites mem ws₁) ws₂ = applyWrites (applyWrites mem ws₂) ws₁ := by
  induction ws₁ generalizing mem with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : r₁ hd.1 := h₁ hd (by simp)
    have htl : WritesInRegion r₁ tl := fun p hp => h₁ p (by simp [hp])
    have hfresh : ∀ p, p ∈ ws₂ → p.1 ≠ hd.1 := fun p hp heq =>
      hdisj hd.1 ⟨hhd, heq ▸ h₂ p hp⟩
    simp only [applyWrites]
    rw [ih htl (writeAddr mem hd.1 hd.2), ← applyWrites_writeAddr_comm mem hd.2 hfresh]

/-- Finite call chain in `cg` starting at function `f` of stack depth `d`. -/
inductive CallChain (cg : CallGraph) : Nat → Nat → Prop where
  | leaf (f : Nat) : CallChain cg f 0
  | call {f g d : Nat} : g ∈ cg.callees f → CallChain cg g d → CallChain cg f (d + 1)

/-- Arbitrary host environment providing effectful host callbacks. -/
structure HostEnv where
  oracle : GpuEffect → Int → Int

/-- Expression AST for GPU kernel evaluation with explicit host effect calls. -/
inductive GpuExpr where
  | lit (v : Int)
  | var (slot : Nat)
  | add (a b : GpuExpr)
  | sub (a b : GpuExpr)
  | mul (a b : GpuExpr)
  | ite (c t e : GpuExpr)
  | hostOp (eff : GpuEffect) (arg : GpuExpr)

def exprEffects : GpuExpr → List GpuEffect
  | .lit _ | .var _ => []
  | .add a b | .sub a b | .mul a b => exprEffects a ++ exprEffects b
  | .ite c t e => exprEffects c ++ exprEffects t ++ exprEffects e
  | .hostOp eff arg => eff :: exprEffects arg

def evalGpu (host : HostEnv) (env : Nat → Int) : GpuExpr → Int
  | .lit v => v
  | .var s => env s
  | .add a b => evalGpu host env a + evalGpu host env b
  | .sub a b => evalGpu host env a - evalGpu host env b
  | .mul a b => evalGpu host env a * evalGpu host env b
  | .ite c t e => if evalGpu host env c = 0 then evalGpu host env e else evalGpu host env t
  | .hostOp eff arg => host.oracle eff (evalGpu host env arg)

end SAL.GpuShader
