/-!
# `sal prove` core vocabulary

The objects the `sal-prove` soundness proofs talk about, independent of any SACE model:

* `Width`: the range `[lo, hi]` of a SAL machine integer type;
* `Ex`: pure checked arithmetic over integer variables (the `FIR` fragment Tier 0 and the
  SMT encoder reason about), with a short-circuit `ite` whose untaken branch never runs;
* `Iv`: closed integer intervals, Tier 0's abstract domain;
* `Fn`: a function with a `requires` / `ensures` contract over one integer argument.
-/

namespace SAL.Prove

/-- The value range `[lo, hi]` of a SAL `IntN` / `UIntN`. -/
structure Width where
  lo : Int
  hi : Int

/-- `v` is representable in `w`. -/
def Width.fits (w : Width) (v : Int) : Prop := w.lo ≤ v ∧ v ≤ w.hi

instance (w : Width) (v : Int) : Decidable (w.fits v) := by
  unfold Width.fits; infer_instance

/-- Pure checked arithmetic expressions (`FIR` `Prim` / `Check` / `Ite` fragment). -/
inductive Ex where
  | lit (n : Int)
  | var (x : Nat)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  /-- `clamp(lo, hi, a)`: `a` limited to `[lo, hi]`. -/
  | clamp (lo hi : Int) (a : Ex)
  /-- `if c ≠ 0 then a else b`; only the taken branch is evaluated (and can trap). -/
  | ite (c a b : Ex)

/-- A closed interval `[lo, hi]` of mathematical integers. -/
structure Iv where
  lo : Int
  hi : Int

/-- `v ∈ [i.lo, i.hi]`. -/
def Iv.mem (i : Iv) (v : Int) : Prop := i.lo ≤ v ∧ v ≤ i.hi

/-- The interval fits a width: every member is representable. -/
def Iv.within (i : Iv) (w : Width) : Prop := w.lo ≤ i.lo ∧ i.hi ≤ w.hi

instance (i : Iv) (w : Width) : Decidable (i.within w) := by
  unfold Iv.within; infer_instance

/-- A function with a contract: `pre` (`requires`), a body that may trap (`none`), and `post`
(`ensures`, over the argument and the result). -/
structure Fn where
  pre : Int → Bool
  body : Int → Option Int
  post : Int → Int → Bool

end SAL.Prove
