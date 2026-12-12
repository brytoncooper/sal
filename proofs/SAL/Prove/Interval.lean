import SAL.Prove.Semantics

/-!
# Tier 0 interval soundness

Interval transfer functions for `+`, `-`, `*` and `clamp` are sound, and so is the Tier 0
analysis built from them: when the abstract evaluation of an expression succeeds (every
intermediate interval fits the width), the concrete evaluation does not trap and its value is
in the computed interval. This is what lets Tier 0 discharge overflow checks in microseconds.
-/

namespace SAL.Prove

def Iv.add (a b : Iv) : Iv := ⟨a.lo + b.lo, a.hi + b.hi⟩
def Iv.sub (a b : Iv) : Iv := ⟨a.lo - b.hi, a.hi - b.lo⟩
def Iv.mul (a b : Iv) : Iv :=
  ⟨min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)),
   max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))⟩
def Iv.clamp (lo hi : Int) (a : Iv) : Iv := ⟨max lo (min hi a.lo), max lo (min hi a.hi)⟩
def Iv.join (a b : Iv) : Iv := ⟨min a.lo b.lo, max a.hi b.hi⟩

theorem add_sound {a b : Iv} {x y : Int} (hx : a.mem x) (hy : b.mem y) : (a.add b).mem (x + y) := by
  simp only [Iv.mem, Iv.add] at *; omega

theorem sub_sound {a b : Iv} {x y : Int} (hx : a.mem x) (hy : b.mem y) : (a.sub b).mem (x - y) := by
  simp only [Iv.mem, Iv.sub] at *; omega

/-- `x * y` lies between `lo * y` and `hi * y` for `x ∈ [lo, hi]` (either order). -/
theorem mul_between {lo hi x : Int} (y : Int) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    min (lo * y) (hi * y) ≤ x * y ∧ x * y ≤ max (lo * y) (hi * y) := by
  rcases Int.le_total 0 y with hy | hy
  · have a := Int.mul_le_mul_of_nonneg_right h1 hy
    have b := Int.mul_le_mul_of_nonneg_right h2 hy
    constructor
    · exact Int.le_trans (Int.min_le_left _ _) a
    · exact Int.le_trans b (Int.le_max_right _ _)
  · have a := Int.mul_le_mul_of_nonpos_right h1 hy
    have b := Int.mul_le_mul_of_nonpos_right h2 hy
    constructor
    · exact Int.le_trans (Int.min_le_right _ _) b
    · exact Int.le_trans a (Int.le_max_left _ _)

theorem mul_sound {a b : Iv} {x y : Int} (hx : a.mem x) (hy : b.mem y) : (a.mul b).mem (x * y) := by
  obtain ⟨l1, u1⟩ := mul_between y hx.1 hx.2
  have hl := mul_between a.lo hy.1 hy.2
  have hh := mul_between a.hi hy.1 hy.2
  simp only [Int.mul_comm _ a.lo, Int.mul_comm _ a.hi] at hl hh
  simp only [Iv.mem, Iv.mul]
  constructor
  · exact Int.le_trans (by omega) l1
  · exact Int.le_trans u1 (by omega)

theorem clamp_sound {a : Iv} {x : Int} (lo hi : Int) (hx : a.mem x) :
    (a.clamp lo hi).mem (max lo (min hi x)) := by
  simp only [Iv.mem, Iv.clamp] at *; omega

/-- Tier 0: abstract evaluation, `none` when some intermediate interval may not fit. -/
def absEval (w : Width) (ρ : Nat → Iv) : Ex → Option Iv
  | .lit n => if w.fits n then some ⟨n, n⟩ else none
  | .var x => some (ρ x)
  | .add a b => (absEval w ρ a).bind fun i => (absEval w ρ b).bind fun j =>
      if (i.add j).within w then some (i.add j) else none
  | .sub a b => (absEval w ρ a).bind fun i => (absEval w ρ b).bind fun j =>
      if (i.sub j).within w then some (i.sub j) else none
  | .mul a b => (absEval w ρ a).bind fun i => (absEval w ρ b).bind fun j =>
      if (i.mul j).within w then some (i.mul j) else none
  | .clamp lo hi a => (absEval w ρ a).bind fun i =>
      if (i.clamp lo hi).within w then some (i.clamp lo hi) else none
  | .ite c a b => (absEval w ρ c).bind fun _ => (absEval w ρ a).bind fun i =>
      (absEval w ρ b).bind fun j => if (i.join j).within w then some (i.join j) else none

theorem t0_fin {w : Width} {i : Iv} {v : Int} {o : Option Int} (m : i.mem v) (hw : i.within w)
    (ho : o = chk w v) : ∃ r, o = some r ∧ i.mem r :=
  ⟨v, ho.trans (chk_of_fits (by simp only [Width.fits, Iv.within, Iv.mem] at *; omega)), m⟩

/-- A Tier 0 success is a proof: no check on any evaluated path traps. -/
theorem tier0_sound (w : Width) (ρ : Nat → Iv) (env : Nat → Int) (hρ : ∀ x, (ρ x).mem (env x)) :
    ∀ (e : Ex) (i : Iv), absEval w ρ e = some i → ∃ v, eval w env e = some v ∧ i.mem v := by
  intro e
  induction e with
  | lit n =>
    intro i h; simp only [absEval] at h; split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h; exact ⟨n, chk_of_fits ‹_›, by simp [Iv.mem]⟩
  | var x => intro i h; simp only [absEval, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hρ x⟩
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    intro i h; simp only [absEval, Option.bind_eq_some_iff] at h
    obtain ⟨ia, ha, ib, hb, h⟩ := h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    obtain ⟨x, ex, mx⟩ := iha ia ha
    obtain ⟨y, ey, my⟩ := ihb ib hb
    subst h
    first
      | exact t0_fin (add_sound mx my) ‹_› (by simp [eval, ex, ey])
      | exact t0_fin (sub_sound mx my) ‹_› (by simp [eval, ex, ey])
      | exact t0_fin (mul_sound mx my) ‹_› (by simp [eval, ex, ey])
  | clamp lo hi a iha =>
    intro i h; simp only [absEval, Option.bind_eq_some_iff] at h
    obtain ⟨ia, ha, h⟩ := h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    obtain ⟨x, ex, mx⟩ := iha ia ha
    subst h
    exact t0_fin (clamp_sound lo hi mx) ‹_› (by simp [eval, ex])
  | ite c a b ihc iha ihb =>
    intro i h; simp only [absEval, Option.bind_eq_some_iff] at h
    obtain ⟨ic, hcv, ia, ha, ib, hb, h⟩ := h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    obtain ⟨cv, ec, _⟩ := ihc ic hcv
    obtain ⟨x, ex, mx⟩ := iha ia ha
    obtain ⟨y, ey, my⟩ := ihb ib hb
    by_cases hz : cv ≠ 0
    · exact ⟨x, by simp [eval, ec, hz, ex], by simp only [Iv.mem, Iv.join] at *; omega⟩
    · exact ⟨y, by simp [eval, ec, hz, ey], by simp only [Iv.mem, Iv.join] at *; omega⟩

end SAL.Prove
