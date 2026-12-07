import SAL.Syntax
import SAL.Sace.Model
import SAL.Unified.Contract
import SAL.Unified.Codec

namespace SAL.Calls

/-- Typed single-argument symbol contract bridged injectively to SACE and HotSwap. -/
structure SymContract where
  paramTy : Ty
  retTy : Ty
  budget : Budget
  deriving DecidableEq, Repr

def SymContract.paramMode (ty : Ty) : Sace.Mode :=
  if ty.copyable then .read else .take

def SymContract.toSace (codec : Unified.ContractCodec) (c : SymContract) : Sace.Contract :=
  ⟨[⟨codec.tyId c.paramTy, paramMode c.paramTy⟩], codec.tyId c.retTy, c.budget.map codec.effId⟩

def SymContract.toRuntime (codec : Unified.ContractCodec) (c : SymContract) : HotSwap.Contract :=
  Unified.runtimeContract (c.toSace codec)

private theorem list_map_inj {f : α → β} (hf : Function.Injective f) :
    ∀ {xs ys : List α}, xs.map f = ys.map f → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hf h.1, list_map_inj hf h.2]

theorem SymContract.toSace_injective (codec : Unified.ContractCodec) :
    Function.Injective (SymContract.toSace codec) := by
  intro c₁ c₂ h
  cases c₁; cases c₂
  simp only [SymContract.toSace, Sace.Contract.mk.injEq, List.cons.injEq,
    Sace.Param.mk.injEq, and_true] at h
  rw [codec.tyId_inj h.1.1, codec.tyId_inj h.2.1, list_map_inj codec.effId_inj h.2.2]

theorem SymContract.toRuntime_injective (codec : Unified.ContractCodec) :
    Function.Injective (SymContract.toRuntime codec) := by
  intro c₁ c₂ h
  exact SymContract.toSace_injective codec (Unified.runtimeContract_injective h)

theorem SymContract.toSace_ne_of_ne (codec : Unified.ContractCodec) {c₁ c₂ : SymContract}
    (h : c₁ ≠ c₂) : c₁.toSace codec ≠ c₂.toSace codec :=
  fun eq => h (SymContract.toSace_injective codec eq)

theorem SymContract.toRuntime_ne_of_ne (codec : Unified.ContractCodec) {c₁ c₂ : SymContract}
    (h : c₁ ≠ c₂) : c₁.toRuntime codec ≠ c₂.toRuntime codec :=
  fun eq => h (SymContract.toRuntime_injective codec eq)

/-- Multi-symbol SAL expression language with live inter-symbol calls via `.callSym`. -/
inductive CallExpr where
  | unit
  | bool (value : Bool)
  | number (kind : NumberKind) (val : Int64)
  | param
  | add (kind : NumberKind) (lhs rhs : CallExpr)
  | ite (cond yes no : CallExpr)
  | secret (inner : CallExpr)
  | newMust (name : String)
  | consume (target : CallExpr)
  | emit (eff : Effect) (arg : CallExpr)
  | callSym (callee : Sace.SymId) (arg : CallExpr)
  deriving DecidableEq, Repr

/-- Collects every callee symbol ID referenced by `.callSym` inside an expression. -/
def CallExpr.refs : CallExpr → List Sace.SymId
  | .unit | .bool _ | .number _ _ | .param | .newMust _ => []
  | .add _ lhs rhs => lhs.refs ++ rhs.refs
  | .ite cond yes no => cond.refs ++ yes.refs ++ no.refs
  | .secret inner | .consume inner | .emit _ inner => inner.refs
  | .callSym callee arg => callee :: arg.refs

end SAL.Calls
