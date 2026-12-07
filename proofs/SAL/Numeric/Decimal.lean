namespace SAL.Numeric

def decMaxDigits : Nat := 34
def decMaxScale : Nat := 28
def decMaxCoeff : Nat := 10 ^ decMaxDigits - 1

def inDecRange (m : Int) : Prop :=
  -(decMaxCoeff : Int) ≤ m ∧ m ≤ (decMaxCoeff : Int)

instance (m : Int) : Decidable (inDecRange m) :=
  inferInstanceAs (Decidable (-(decMaxCoeff : Int) ≤ m ∧ m ≤ (decMaxCoeff : Int)))

def inDecRangeBool (m : Int) : Bool :=
  decide (inDecRange m)

theorem inDecRangeBool_iff (m : Int) :
    inDecRangeBool m = true ↔ inDecRange m := by
  simp [inDecRangeBool]

structure Decimal where
  mantissa : Int
  scale : Nat
  deriving DecidableEq, Repr

def Decimal.Valid (d : Decimal) : Prop :=
  inDecRange d.mantissa ∧ d.scale ≤ decMaxScale

instance (d : Decimal) : Decidable d.Valid :=
  inferInstanceAs (Decidable (inDecRange d.mantissa ∧ d.scale ≤ decMaxScale))

def Decimal.eqVal (a b : Decimal) : Prop :=
  a.mantissa * (10 ^ b.scale : Int) = b.mantissa * (10 ^ a.scale : Int)

def Decimal.leVal (a b : Decimal) : Prop :=
  a.mantissa * (10 ^ b.scale : Int) ≤ b.mantissa * (10 ^ a.scale : Int)

instance (a b : Decimal) : Decidable (a.eqVal b) :=
  inferInstanceAs (Decidable (a.mantissa * (10 ^ b.scale : Int) = b.mantissa * (10 ^ a.scale : Int)))

instance (a b : Decimal) : Decidable (a.leVal b) :=
  inferInstanceAs (Decidable (a.mantissa * (10 ^ b.scale : Int) ≤ b.mantissa * (10 ^ a.scale : Int)))

def decEq (a b : Decimal) : Bool := decide (a.eqVal b)
def decLe (a b : Decimal) : Bool := decide (a.leVal b)

theorem decEq_iff_eqVal (a b : Decimal) : decEq a b = true ↔ a.eqVal b := by simp [decEq]
theorem decLe_iff_leVal (a b : Decimal) : decLe a b = true ↔ a.leVal b := by simp [decLe]

theorem pow10_pos (n : Nat) : (0 : Int) < (10 ^ n : Int) := by
  induction n with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega

theorem pow10_ne_zero (n : Nat) : (10 ^ n : Int) ≠ 0 := by
  have := pow10_pos n; omega

theorem eqVal_refl (a : Decimal) : a.eqVal a := rfl
theorem eqVal_symm {a b : Decimal} (h : a.eqVal b) : b.eqVal a := h.symm

theorem eqVal_trans {a b c : Decimal} (hab : a.eqVal b) (hbc : b.eqVal c) : a.eqVal c := by
  unfold Decimal.eqVal at *
  have h1 : (a.mantissa * (10 ^ c.scale : Int)) * (10 ^ b.scale : Int) =
            (c.mantissa * (10 ^ a.scale : Int)) * (10 ^ b.scale : Int) := by
    calc (a.mantissa * (10 ^ c.scale : Int)) * (10 ^ b.scale : Int)
        = (a.mantissa * (10 ^ b.scale : Int)) * (10 ^ c.scale : Int) := Int.mul_right_comm ..
      _ = (b.mantissa * (10 ^ a.scale : Int)) * (10 ^ c.scale : Int) := by rw [hab]
      _ = (b.mantissa * (10 ^ c.scale : Int)) * (10 ^ a.scale : Int) := Int.mul_right_comm ..
      _ = (c.mantissa * (10 ^ b.scale : Int)) * (10 ^ a.scale : Int) := by rw [hbc]
      _ = (c.mantissa * (10 ^ a.scale : Int)) * (10 ^ b.scale : Int) := Int.mul_right_comm ..
  exact Int.eq_of_mul_eq_mul_right (pow10_ne_zero b.scale) h1

theorem leVal_refl (a : Decimal) : a.leVal a := Int.le_refl _
theorem leVal_total (a b : Decimal) : a.leVal b ∨ b.leVal a := Int.le_total _ _

theorem leVal_antisymm_eqVal {a b : Decimal} (hab : a.leVal b) (hba : b.leVal a) :
    a.eqVal b := Int.le_antisymm hab hba

theorem leVal_trans {a b c : Decimal} (hab : a.leVal b) (hbc : b.leVal c) : a.leVal c := by
  unfold Decimal.leVal at *
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (pow10_pos c.scale))
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt (pow10_pos a.scale))
  rw [Int.mul_right_comm a.mantissa, Int.mul_right_comm b.mantissa] at h1
  rw [Int.mul_right_comm c.mantissa] at h2
  exact Int.le_of_mul_le_mul_right (Int.le_trans h1 h2) (pow10_pos b.scale)

theorem leVal_congr {a a' b b' : Decimal} (ha : a.eqVal a') (hb : b.eqVal b') :
    a.leVal b ↔ a'.leVal b' :=
  ⟨fun h => leVal_trans (leVal_trans (Int.le_of_eq ha.symm) h) (Int.le_of_eq hb),
   fun h => leVal_trans (leVal_trans (Int.le_of_eq ha) h) (Int.le_of_eq hb.symm)⟩

end SAL.Numeric
