import SAL.Prove.Semantics

/-!
# Contract-check elision soundness

`sal build --proofs` drops a runtime contract check only when the facts prove it can never
fail. For `ensures` that is the obligation itself (`EnsuresProved`): with it, the build without
the postcondition check behaves exactly like the checked one on every input (`elide_sound`).

For `requires` the obligation is about the *callers*: an internal function whose every call
site is proved to meet `requires` (`CallersProved`) behaves the same on every argument it can
actually receive (`elide_requires_sound`). An exported function can be called with anything,
so proved internal call sites are not enough (`requires_elision_needs_internal`): that is why
`elide.rs` never drops the `requires` of an `--entry` export.
-/

namespace SAL.Prove

/-- The `ensures` obligation: whenever `requires` holds and the body returns, `ensures` holds. -/
def EnsuresProved (f : Fn) : Prop :=
  ∀ x r, f.pre x = true → f.body x = some r → f.post x r = true

/-- Every argument passed at a call site satisfies `requires`. -/
def CallersProved (f : Fn) (calls : List Int) : Prop := ∀ x ∈ calls, f.pre x = true

/-- Dropping a proved `ensures` check (behind a checked `requires`) changes nothing. -/
theorem elide_sound (f : Fn) (h : EnsuresProved f) (x : Int) :
    f.run true true x = f.run true false x := by
  unfold Fn.run
  cases hp : f.pre x
  · simp
  · cases hb : f.body x with
    | none => simp
    | some r => simp [h x r hp hb]

/-- The `ensures`-elided build still returns only values satisfying `ensures`. -/
theorem elide_keeps_post (f : Fn) (h : EnsuresProved f) (x r : Int)
    (hr : f.run true false x = some r) : f.post x r = true :=
  Fn.run_post f x r ((elide_sound f h x).trans hr)

/-- Dropping `requires` from an internal function whose call sites are proved changes nothing
on any argument a call site passes. -/
theorem elide_requires_sound (f : Fn) (calls : List Int) (h : CallersProved f calls)
    (checkPost : Bool) : ∀ x ∈ calls, f.run true checkPost x = f.run false checkPost x := by
  intro x hx
  simp [Fn.run, h x hx]

/-- Negative: proved internal call sites do not justify dropping the `requires` of an exported
function: an external caller passes `-1`, which the checked build rejects and the elided one
runs. -/
theorem requires_elision_needs_internal :
    ∃ (f : Fn) (calls : List Int), CallersProved f calls ∧
      ∃ x, f.run true true x ≠ f.run false true x := by
  refine ⟨⟨fun x => decide (0 ≤ x), fun x => some x, fun _ _ => true⟩, [1], ?_, -1, ?_⟩
  · intro x hx; simp at hx; subst hx; decide
  · simp [Fn.run]

end SAL.Prove
