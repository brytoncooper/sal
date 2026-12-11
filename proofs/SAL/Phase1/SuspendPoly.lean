/-!
# Phase 1.0.1: transitive `may_suspend` and higher-order effect polymorphism

A signature is a predicate over events (suspension and each effect). The checker derives a
body's signature from callees' *declared* signatures, so `may_suspend` is transitive. A
higher-order function is checked once against an empty callback; each instantiation gets
`sig(ho(cb)) = sig(ho) ∪ sig(cb)`. Mirrors `models/sal_closures_suspend.qnt`.
-/

namespace SAL.Phase1

inductive Effect where
  | io | log | net | alloc
  deriving DecidableEq, Repr

inductive Event where
  | suspend | effect (e : Effect)
  deriving DecidableEq, Repr

/-- A signature: which events a function may produce (`maySuspend` = `sig .suspend`). -/
abbrev Sig := Event → Bool
def Sig.none : Sig := fun _ => false

/-- Instantiated signature of higher-order `f` with callback `cb`. -/
def instSig (sigs : Nat → Sig) (f cb : Nat) : Sig := fun ev => sigs f ev || sigs cb ev

def maySuspend (sig : Sig) : Bool := sig .suspend

inductive Body where
  | skip | await | perform (e : Effect)
  | seq (a b : Body)
  | call (f : Nat)
  | callHo (f cb : Nat)
  | invokeCb
  deriving Repr

/-- Compiler-derived signature of a body; `cbSig` is the signature of the callback in scope. -/
def derive (sigs : Nat → Sig) (cbSig : Sig) : Body → Sig
  | .skip, _ => false
  | .await, ev => ev == .suspend
  | .perform e, ev => ev == .effect e
  | .seq a b, ev => derive sigs cbSig a ev || derive sigs cbSig b ev
  | .call g, ev => sigs g ev
  | .callHo g cb, ev => instSig sigs g cb ev
  | .invokeCb, ev => cbSig ev

/-- The checker accepts a program when every body, checked against an empty callback,
    derives nothing beyond its declared signature. -/
def WellSigned (env : Nat → Body) (sigs : Nat → Sig) : Prop :=
  ∀ f ev, derive sigs Sig.none (env f) ev = true → sigs f ev = true

/-- Big-step traces. A higher-order body runs with its callback in scope (`some cb`). -/
inductive Exec (env : Nat → Body) : Option Nat → Body → List Event → Prop where
  | skip : Exec env ctx .skip []
  | await : Exec env ctx .await [.suspend]
  | perform : Exec env ctx (.perform e) [.effect e]
  | seq : Exec env ctx a t₁ → Exec env ctx b t₂ → Exec env ctx (.seq a b) (t₁ ++ t₂)
  | call : Exec env none (env g) t → Exec env ctx (.call g) t
  | callHo : Exec env (some cb) (env g) t → Exec env ctx (.callHo g cb) t
  | invokeCb : Exec env none (env cb) t → Exec env (some cb) .invokeCb t

def ctxSig (sigs : Nat → Sig) : Option Nat → Sig
  | none => Sig.none
  | some cb => sigs cb

/-- Polymorphic decomposition: anything a body derives under a callback comes from the body
    itself (checked against an empty callback) or from the callback. -/
theorem derive_split (sigs : Nat → Sig) (cbSig : Sig) (b : Body) (ev : Event)
    (h : derive sigs cbSig b ev = true) : derive sigs Sig.none b ev = true ∨ cbSig ev = true := by
  induction b with
  | seq a b iha ihb =>
    simp only [derive, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · rcases iha h with h' | h' <;> simp_all
    · rcases ihb h with h' | h' <;> simp_all
  | invokeCb => exact .inr h
  | _ => exact .inl h

/-- Every event in a trace is admitted by the derived signature of the executed body. -/
theorem exec_sound {env : Nat → Body} {sigs : Nat → Sig} (wf : WellSigned env sigs)
    {ctx : Option Nat} {b : Body} {tr : List Event} (run : Exec env ctx b tr) :
    ∀ ev ∈ tr, derive sigs (ctxSig sigs ctx) b ev = true := by
  induction run with
  | skip => intro _ h; cases h
  | await => intro ev h; simp_all [derive]
  | perform => intro ev h; simp_all [derive]
  | seq _ _ ih₁ ih₂ =>
    intro ev h
    rcases List.mem_append.mp h with h | h
    · simp [derive, ih₁ ev h]
    · simp [derive, ih₂ ev h]
  | @call g _ _ _ ih => intro ev h; exact wf g ev (ih ev h)
  | @callHo cb g _ _ _ ih =>
    intro ev h
    simp only [derive, instSig, Bool.or_eq_true]
    rcases derive_split sigs (sigs cb) (env g) ev (ih ev h) with h' | h'
    · exact .inl (wf g ev h')
    · exact .inr h'
  | @invokeCb cb _ _ ih => intro ev h; exact wf cb ev (ih ev h)

/-- A function whose derived `may_suspend` is `false` never executes a suspension. -/
theorem non_suspending_never_suspends {env : Nat → Body} {sigs : Nat → Sig}
    (wf : WellSigned env sigs) {f : Nat} (ns : maySuspend (sigs f) = false)
    {ctx : Option Nat} {tr : List Event} (run : Exec env ctx (.call f) tr) : Event.suspend ∉ tr := by
  intro h
  have := exec_sound wf run _ h
  simp_all [derive, maySuspend]

/-- `eff(ho(cb)) = eff(ho) ∪ eff(cb)` and `maySuspend(ho(cb)) = maySuspend(ho) || maySuspend(cb)`
    are sound: every effect or suspension of `ho(cb)` is declared by `ho` or by `cb`. -/
theorem higher_order_effect_soundness {env : Nat → Body} {sigs : Nat → Sig}
    (wf : WellSigned env sigs) {f cb : Nat} {ctx : Option Nat} {tr : List Event}
    (run : Exec env ctx (.callHo f cb) tr) :
    (∀ e, Event.effect e ∈ tr → sigs f (.effect e) = true ∨ sigs cb (.effect e) = true) ∧
      (Event.suspend ∈ tr → maySuspend (instSig sigs f cb) = true) := by
  refine ⟨fun e h => ?_, fun h => exec_sound wf run _ h⟩
  have := exec_sound wf run _ h
  simpa [derive, instSig] using this

end SAL.Phase1
