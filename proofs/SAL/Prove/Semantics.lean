import SAL.Prove.Core

/-!
# Reference semantics of checked expressions and contracts

`eval` is the trapping semantics every backend implements: each arithmetic result is checked
against the width (a failed check is a trap, `none`), and `ite` evaluates only the taken
branch. `Fn.run` is the executable lowering of a contract: `requires` at entry, `ensures`
before the return, each optional (an elided check is simply not performed).
-/

namespace SAL.Prove

/-- The overflow check: `v` if it fits `w`, else a trap. -/
def chk (w : Width) (v : Int) : Option Int := if w.fits v then some v else none

/-- Checked evaluation under `env` (`none`: some check on the evaluated path failed). -/
def eval (w : Width) (env : Nat → Int) : Ex → Option Int
  | .lit n => chk w n
  | .var x => some (env x)
  | .add a b => (eval w env a).bind fun x => (eval w env b).bind fun y => chk w (x + y)
  | .sub a b => (eval w env a).bind fun x => (eval w env b).bind fun y => chk w (x - y)
  | .mul a b => (eval w env a).bind fun x => (eval w env b).bind fun y => chk w (x * y)
  | .clamp lo hi a => (eval w env a).bind fun x => chk w (max lo (min hi x))
  | .ite c a b => (eval w env c).bind fun x => if x ≠ 0 then eval w env a else eval w env b

/-- Every variable holds a representable value. -/
def EnvOk (w : Width) (env : Nat → Int) : Prop := ∀ x, w.fits (env x)

theorem chk_some {w : Width} {v r : Int} : chk w v = some r ↔ w.fits v ∧ r = v := by
  unfold chk; split <;> simp_all [eq_comm]

theorem chk_of_fits {w : Width} {v : Int} (h : w.fits v) : chk w v = some v := by
  simp [chk, h]

/-- The executable lowering of `f` with its `requires` / `ensures` checks on or off. -/
def Fn.run (f : Fn) (checkPre checkPost : Bool) (x : Int) : Option Int :=
  if checkPre && !f.pre x then none
  else match f.body x with
    | none => none
    | some r => if checkPost && !f.post x r then none else some r

/-- With every check on, a returned value satisfies `ensures`. -/
theorem Fn.run_post (f : Fn) (x r : Int) (h : f.run true true x = some r) : f.post x r = true := by
  unfold Fn.run at h
  cases hp : f.pre x <;> simp [hp] at h
  cases hb : f.body x with
  | none => simp [hb] at h
  | some v => simp [hb] at h; obtain ⟨hq, rfl⟩ := h; exact hq

end SAL.Prove
