import SAL.Numeric.DecimalOps

namespace SAL.Numeric

private theorem decNormalizeAux_eqVal (s : Nat) :
    ∀ m : Int, (decNormalizeAux m s).eqVal ⟨m, s⟩ := by
  induction s with
  | zero => intro m; exact eqVal_refl _
  | succ k ih =>
    intro m; unfold decNormalizeAux; split
    · rename_i hmod
      have hdiv : m / 10 * 10 = m := by have := beq_iff_eq.mp hmod; omega
      have hstep : Decimal.eqVal ⟨m / 10, k⟩ ⟨m, k + 1⟩ := by
        unfold Decimal.eqVal; dsimp only
        rw [Int.pow_succ, Int.mul_comm ((10 : Int) ^ k) 10, ← Int.mul_assoc, hdiv]
      exact eqVal_trans (ih (m / 10)) hstep
    · exact eqVal_refl _

theorem decNormalize_eqVal (a : Decimal) : (decNormalize a).eqVal a := by
  unfold decNormalize; split
  · rename_i h0; unfold Decimal.eqVal; simp [beq_iff_eq.mp h0]
  · exact decNormalizeAux_eqVal a.scale a.mantissa

private theorem mkCheckedDec_ok {m : Int} {s : Nat} {c : Decimal}
    (h : mkCheckedDec m s = .ok c) : c.Valid ∧ c.eqVal ⟨m, s⟩ := by
  unfold mkCheckedDec at h; dsimp only at h; split at h
  · cases h
  · rename_i hs; split at h
    · rename_i hm; injection h with hc; subst hc
      exact ⟨⟨(inDecRangeBool_iff _).mp hm, Nat.le_of_not_lt hs⟩, decNormalize_eqVal ⟨m, s⟩⟩
    · cases h

private theorem alignMantissa_mul_pow (d : Decimal) {s : Nat} (h : d.scale ≤ s) :
    alignMantissa d s * (10 ^ d.scale : Int) = d.mantissa * (10 ^ s : Int) := by
  unfold alignMantissa; rw [Int.mul_assoc, ← Int.pow_add, Nat.sub_add_cancel h]

theorem decNeg_valid {a : Decimal} (h : a.Valid) : (decNeg a).Valid := by
  obtain ⟨⟨hlo, hhi⟩, hs⟩ := h
  exact ⟨⟨by dsimp [decNeg]; omega, by dsimp [decNeg]; omega⟩, hs⟩

theorem decNeg_involutive (a : Decimal) : decNeg (decNeg a) = a := by cases a; simp [decNeg]
theorem decAdd_comm (a b : Decimal) : decAdd a b = decAdd b a := by
  unfold decAdd; rw [Nat.max_comm a.scale b.scale, Int.add_comm]
theorem decMul_comm (a b : Decimal) : decMul a b = decMul b a := by
  unfold decMul; rw [Nat.add_comm a.scale b.scale, Int.mul_comm a.mantissa b.mantissa]
theorem decSub_eq_add_neg (a b : Decimal) : decSub a b = decAdd a (decNeg b) := by
  simp [decSub, decAdd, decNeg, alignMantissa, Int.neg_mul, Int.sub_eq_add_neg]

theorem decAdd_exact {a b c : Decimal} (h : decAdd a b = .ok c) :
    c.Valid ∧ c.mantissa * (10 ^ a.scale * 10 ^ b.scale : Int) =
      (a.mantissa * (10 ^ b.scale : Int) + b.mantissa * (10 ^ a.scale : Int)) * (10 ^ c.scale : Int) := by
  obtain ⟨hval, heq⟩ := mkCheckedDec_ok h
  unfold Decimal.eqVal at heq; dsimp only at heq
  refine ⟨hval, ?_⟩
  let s := max a.scale b.scale
  let m := alignMantissa a s + alignMantissa b s
  have ha := alignMantissa_mul_pow a (Nat.le_max_left a.scale b.scale)
  have hb := alignMantissa_mul_pow b (Nat.le_max_right a.scale b.scale)
  have hm : m * ((10 ^ a.scale : Int) * (10 ^ b.scale : Int)) =
      (a.mantissa * (10 ^ b.scale : Int) + b.mantissa * (10 ^ a.scale : Int)) * (10 ^ s : Int) := by
    dsimp only [m]
    rw [Int.add_mul, ← Int.mul_assoc, ha, Int.mul_comm (10 ^ a.scale : Int), ← Int.mul_assoc, hb,
      Int.add_mul, Int.mul_right_comm a.mantissa, Int.mul_right_comm b.mantissa]
  have hmul : (c.mantissa * ((10 ^ a.scale : Int) * (10 ^ b.scale : Int))) * (10 ^ s : Int) =
      ((a.mantissa * (10 ^ b.scale : Int) + b.mantissa * (10 ^ a.scale : Int)) *
        (10 ^ c.scale : Int)) * (10 ^ s : Int) := by
    rw [Int.mul_right_comm c.mantissa, heq, Int.mul_right_comm m, hm, Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right (pow10_ne_zero s) hmul

theorem decSub_exact {a b c : Decimal} (h : decSub a b = .ok c) :
    c.Valid ∧ c.mantissa * (10 ^ a.scale * 10 ^ b.scale : Int) =
      (a.mantissa * (10 ^ b.scale : Int) - b.mantissa * (10 ^ a.scale : Int)) * (10 ^ c.scale : Int) := by
  rw [decSub_eq_add_neg] at h
  obtain ⟨hval, heq⟩ := decAdd_exact h
  exact ⟨hval, by simpa [decNeg, Int.neg_mul, Int.sub_eq_add_neg] using heq⟩

theorem decMul_exact {a b c : Decimal} (h : decMul a b = .ok c) :
    c.Valid ∧ c.mantissa * (10 ^ a.scale * 10 ^ b.scale : Int) =
      (a.mantissa * b.mantissa) * (10 ^ c.scale : Int) := by
  obtain ⟨hval, heq⟩ := mkCheckedDec_ok h
  unfold Decimal.eqVal at heq; dsimp only at heq
  exact ⟨hval, by rw [← Int.pow_add]; exact heq⟩

private theorem decNormalizeAux_valid (s : Nat) :
    ∀ m : Int, Decimal.Valid ⟨m, s⟩ → (decNormalizeAux m s).Valid := by
  induction s with
  | zero => intro m hv; exact hv
  | succ k ih =>
    intro m hv; unfold decNormalizeAux; split
    · obtain ⟨⟨hlo, hhi⟩, hs⟩ := hv
      exact ih (m / 10) ⟨⟨by dsimp at *; omega, by dsimp at *; omega⟩, Nat.le_of_succ_le hs⟩
    · exact hv

theorem decNormalize_preserves_val_and_valid {a : Decimal} (h : a.Valid) :
    (decNormalize a).Valid ∧ (decNormalize a).eqVal a := by
  refine ⟨?_, decNormalize_eqVal a⟩
  unfold decNormalize; split
  · exact ⟨⟨by decide, by decide⟩, Nat.zero_le _⟩
  · exact decNormalizeAux_valid a.scale a.mantissa h

theorem decNormalize_scale_le (a : Decimal) : (decNormalize a).scale ≤ a.scale := by
  unfold decNormalize; split
  · exact Nat.zero_le _
  · generalize a.mantissa = m
    induction a.scale generalizing m with
    | zero => exact Nat.le_refl 0
    | succ k ih =>
      unfold decNormalizeAux; split
      · exact Nat.le_trans (ih (m / 10)) (Nat.le_succ k)
      · exact Nat.le_refl (k + 1)

end SAL.Numeric
