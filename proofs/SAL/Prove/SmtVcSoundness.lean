import SAL.Prove.Semantics

/-!
# SMT verification-condition soundness

The SMT encoder computes, for each expression, its exact mathematical value (`exact`, the
`w + 1` / `2w`-bit extension in `QF_ABV`) and a no-trap condition (`okE`, every check on the
evaluated path; `ite` only constrains the taken branch). `enc_correct` ties the encoding to
the reference semantics in both directions, so:

* `vc_sound`: an `unsat` answer to `pre ∧ ¬ okE` proves that no input satisfying `pre`
  traps (the obligation is discharged);
* `model_replays`: a `sat` model of `pre ∧ ¬ okE` traps on the reference semantics, which is
  why a model that does not replay can only come from abstraction, never from this encoding.
-/

namespace SAL.Prove

/-- The exact (unbounded) value the encoding assigns to `e`. -/
def exact (env : Nat → Int) : Ex → Int
  | .lit n => n
  | .var x => env x
  | .add a b => exact env a + exact env b
  | .sub a b => exact env a - exact env b
  | .mul a b => exact env a * exact env b
  | .clamp lo hi a => max lo (min hi (exact env a))
  | .ite c a b => if exact env c ≠ 0 then exact env a else exact env b

/-- The encoder's no-trap condition of `e`. -/
def okE (w : Width) (env : Nat → Int) : Ex → Prop
  | .lit n => w.fits n
  | .var _ => True
  | .add a b => okE w env a ∧ okE w env b ∧ w.fits (exact env a + exact env b)
  | .sub a b => okE w env a ∧ okE w env b ∧ w.fits (exact env a - exact env b)
  | .mul a b => okE w env a ∧ okE w env b ∧ w.fits (exact env a * exact env b)
  | .clamp lo hi a => okE w env a ∧ w.fits (max lo (min hi (exact env a)))
  | .ite c a b => okE w env c ∧ (exact env c ≠ 0 → okE w env a) ∧ (exact env c = 0 → okE w env b)

/-- The encoding agrees with the reference semantics: `eval` returns `v` exactly when the
no-trap condition holds and `v` is the exact value. -/
theorem enc_correct (w : Width) (env : Nat → Int) :
    ∀ (e : Ex) (v : Int), eval w env e = some v ↔ okE w env e ∧ v = exact env e := by
  intro e
  induction e with
  | lit n => intro v; simp [eval, okE, exact, chk_some]
  | var x => intro v; simp [eval, okE, exact, eq_comm]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    intro v
    simp only [eval, okE, exact, Option.bind_eq_some_iff, iha, ihb, chk_some]
    constructor
    · rintro ⟨x, ⟨hoa, rfl⟩, y, ⟨hob, rfl⟩, hf, rfl⟩; exact ⟨⟨hoa, hob, hf⟩, rfl⟩
    · rintro ⟨⟨hoa, hob, hf⟩, rfl⟩; exact ⟨_, ⟨hoa, rfl⟩, _, ⟨hob, rfl⟩, hf, rfl⟩
  | clamp lo hi a iha =>
    intro v
    simp only [eval, okE, exact, Option.bind_eq_some_iff, iha, chk_some]
    constructor
    · rintro ⟨x, ⟨hoa, rfl⟩, hf, rfl⟩; exact ⟨⟨hoa, hf⟩, rfl⟩
    · rintro ⟨⟨hoa, hf⟩, rfl⟩; exact ⟨_, ⟨hoa, rfl⟩, hf, rfl⟩
  | ite c a b ihc iha ihb =>
    intro v
    have key : eval w env (.ite c a b) = some v ↔
        okE w env c ∧ (if exact env c ≠ 0 then eval w env a else eval w env b) = some v := by
      simp only [eval, Option.bind_eq_some_iff, ihc]
      constructor
      · rintro ⟨_, ⟨hoc, rfl⟩, h⟩; exact ⟨hoc, h⟩
      · rintro ⟨hoc, h⟩; exact ⟨_, ⟨hoc, rfl⟩, h⟩
    rw [key]; simp only [okE, exact]
    by_cases hz : exact env c ≠ 0
    · rw [ite_eq_left hz, ite_eq_left hz, iha]
      exact ⟨fun ⟨hoc, ho, hv⟩ => ⟨⟨hoc, fun _ => ho, fun h0 => absurd h0 hz⟩, hv⟩,
        fun ⟨⟨hoc, hta, _⟩, hv⟩ => ⟨hoc, hta hz, hv⟩⟩
    · rw [ite_eq_right hz, ite_eq_right hz, ihb]
      exact ⟨fun ⟨hoc, ho, hv⟩ => ⟨⟨hoc, fun h0 => absurd h0 hz, fun _ => ho⟩, hv⟩,
        fun ⟨⟨hoc, _, htb⟩, hv⟩ => ⟨hoc, htb (Classical.not_not.mp hz), hv⟩⟩

/-- `unsat` of the query `pre ∧ ¬ okE` discharges the obligation for every input meeting `pre`. -/
theorem vc_sound (w : Width) (pre : (Nat → Int) → Prop) (e : Ex)
    (unsat : ¬ ∃ env, pre env ∧ ¬ okE w env e) :
    ∀ env, pre env → ∃ v, eval w env e = some v := by
  intro env hp
  have hok : okE w env e := Classical.byContradiction fun h => unsat ⟨env, hp, h⟩
  exact ⟨exact env e, (enc_correct w env e _).2 ⟨hok, rfl⟩⟩

/-- A model of `pre ∧ ¬ okE` is a real counterexample: the reference semantics traps on it. -/
theorem model_replays (w : Width) (env : Nat → Int) (e : Ex) (h : ¬ okE w env e) :
    eval w env e = none := by
  cases hv : eval w env e with
  | none => rfl
  | some v => exact absurd ((enc_correct w env e v).1 hv).1 h

end SAL.Prove
