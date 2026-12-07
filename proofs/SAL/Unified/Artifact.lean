import SAL.Check
import SAL.CodegenRefinement
import SAL.SaceLocality
import SAL.HotSwap
import SAL.CompilerComplexity
import SAL.Unified.Contract

namespace SAL.Unified

/-- Compiled output of a closed SAL symbol: source, type, erased IR, WASM, and peak depth. -/
structure CompiledArtifact where
  budget : Budget
  expr : Expr
  ty : Ty
  erased : ErasedExpr
  wasm : List Codegen.Wasm.WasmInstr
  peakDepth : Nat

/-- Consistency certificate tying a `CompiledArtifact` to `compileClosed` and `Codegen`. -/
structure ArtifactSound (a : CompiledArtifact) : Prop where
  compiled : SAL.compileClosed a.budget a.expr = .ok (a.ty, a.erased)
  wasmEq : a.wasm = Codegen.compileWasm a.erased
  depthEq : a.peakDepth = Codegen.frameDepth a.erased

/-- Injective bridge mapping SAL types and effects to SACE contract identifiers. -/
structure ContractCodec where
  tyId : Ty → Sace.TypeId
  effId : Effect → Sace.EffectId
  tyId_inj : Function.Injective tyId
  effId_inj : Function.Injective effId

/-- Decidable check that a compiled artifact conforms to a SACE symbol contract. -/
def artifactConformsBool (codec : ContractCodec) (contract : Sace.Contract)
    (artifact : CompiledArtifact) : Bool :=
  decide (codec.tyId artifact.ty = contract.result) &&
    artifact.budget.all (fun e => decide (codec.effId e ∈ contract.effects))

/-- Specification that a compiled artifact's return type and effect budget match `contract`. -/
def ArtifactConforms (codec : ContractCodec) (contract : Sace.Contract)
    (artifact : CompiledArtifact) : Prop :=
  codec.tyId artifact.ty = contract.result ∧
    artifact.budget.all (fun e => decide (codec.effId e ∈ contract.effects)) = true

theorem artifactConformsBool_eq_true (codec : ContractCodec) (contract : Sace.Contract)
    (artifact : CompiledArtifact) :
    artifactConformsBool codec contract artifact = true ↔ ArtifactConforms codec contract artifact := by
  simp [artifactConformsBool, ArtifactConforms]

theorem ArtifactConforms.effect_declared {codec : ContractCodec} {contract : Sace.Contract}
    {artifact : CompiledArtifact} (h : ArtifactConforms codec contract artifact)
    {e : Effect} (he : e ∈ artifact.budget) : codec.effId e ∈ contract.effects :=
  of_decide_eq_true (List.all_eq_true.mp h.2 e he)

theorem ArtifactConforms.ty_eq_of_eq {codec : ContractCodec} {a b : CompiledArtifact}
    (h : codec.tyId a.ty = codec.tyId b.ty) : a.ty = b.ty := codec.tyId_inj h
theorem ArtifactConforms.effect_eq_of_eq {codec : ContractCodec} {e₁ e₂ : Effect}
    (h : codec.effId e₁ = codec.effId e₂) : e₁ = e₂ := codec.effId_inj h

/-- Contract-aware content-addressed emitter: returns `some` only when type and budget conform. -/
def emitCompiled (codec : ContractCodec) (exprOf : Sace.Body → Budget × Expr)
    (key : Sace.ContentKey) : Option CompiledArtifact :=
  let (budget, expr) := exprOf key.body
  match SAL.compileClosed budget expr with
  | .ok (ty, erased) =>
      let a : CompiledArtifact := ⟨budget, expr, ty, erased, Codegen.compileWasm erased, Codegen.frameDepth erased⟩
      if artifactConformsBool codec key.contract a then some a else none
  | .error _ => none

theorem emitCompiled_eq_some {codec : ContractCodec} {exprOf : Sace.Body → Budget × Expr}
    {key : Sace.ContentKey} {budget : Budget} {expr : Expr} {ty : Ty} {erased : ErasedExpr}
    (hExpr : exprOf key.body = (budget, expr))
    (hComp : SAL.compileClosed budget expr = .ok (ty, erased))
    (hConf : ArtifactConforms codec key.contract
      ⟨budget, expr, ty, erased, Codegen.compileWasm erased, Codegen.frameDepth erased⟩) :
    emitCompiled codec exprOf key =
      some ⟨budget, expr, ty, erased, Codegen.compileWasm erased, Codegen.frameDepth erased⟩ := by
  have hBool := (artifactConformsBool_eq_true codec key.contract _).mpr hConf
  simp [emitCompiled, hExpr, hComp, hBool]

private theorem emitCompiled_some_inv {codec : ContractCodec} {exprOf : Sace.Body → Budget × Expr}
    {key : Sace.ContentKey} {a : CompiledArtifact} (h : emitCompiled codec exprOf key = some a) :
    ArtifactSound a ∧ ArtifactConforms codec key.contract a := by
  unfold emitCompiled at h; rcases hExpr : exprOf key.body with ⟨budget, expr⟩; rw [hExpr] at h
  cases hComp : SAL.compileClosed budget expr with
  | error _ => simp [hComp] at h
  | ok res =>
      rcases res with ⟨ty, erased⟩; simp only [hComp] at h; split at h
      · next hBool =>
          cases h; exact ⟨⟨hComp, rfl, rfl⟩, (artifactConformsBool_eq_true codec key.contract _).mp hBool⟩
      · cases h

theorem emitCompiled_sound {codec : ContractCodec} {exprOf : Sace.Body → Budget × Expr}
    {key : Sace.ContentKey} {a : CompiledArtifact} (h : emitCompiled codec exprOf key = some a) :
    ArtifactSound a := (emitCompiled_some_inv h).1
theorem emitCompiled_conforms {codec : ContractCodec} {exprOf : Sace.Body → Budget × Expr}
    {key : Sace.ContentKey} {a : CompiledArtifact} (h : emitCompiled codec exprOf key = some a) :
    ArtifactConforms codec key.contract a := (emitCompiled_some_inv h).2

theorem compileClosed_to_checked {budget : Budget} {expr : Expr} {ty : Ty} {erased : ErasedExpr}
    (h : SAL.compileClosed budget expr = .ok (ty, erased)) :
    SAL.compileChecked budget [] expr = .ok (ty, [], erased) ∧ ty.copyable = true := by
  simp only [SAL.compileClosed, SAL.Check.bind_eq_ok, SAL.Check.require_ok, exists_const,
    Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨_, _, _⟩, hChecked, rfl, hCopy, rfl, rfl⟩ := h; exact ⟨hChecked, hCopy⟩

theorem compileClosed_typing {budget : Budget} {expr : Expr} {ty : Ty} {erased : ErasedExpr}
    (h : SAL.compileClosed budget expr = .ok (ty, erased)) :
    HasType budget [] expr ty [] ∧ erased = SAL.erase expr ∧ ty.copyable = true := by
  obtain ⟨hChecked, hCopy⟩ := compileClosed_to_checked h
  simp only [SAL.compileChecked, SAL.Check.bind_eq_ok, Pure.pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at hChecked
  obtain ⟨⟨_, _⟩, hCheck, rfl, rfl, rfl⟩ := hChecked; exact ⟨check_sound hCheck, rfl, hCopy⟩

end SAL.Unified
