import SAL.Numeric.IntOps

namespace SAL.Numeric

theorem mkChecked_iff {w : IntWidth} {n : Int} {err : ArithError} {r : FixedInt w} :
    FixedInt.mkChecked w n err = .ok r ↔ inRange w n ∧ r.val = n := by
  unfold FixedInt.mkChecked
  split
  · rename_i h
    exact ⟨fun hok => by injection hok with hr; exact ⟨h, hr ▸ rfl⟩,
      fun ⟨_, hval⟩ => congrArg Except.ok (FixedInt.ext hval.symm)⟩
  · rename_i h
    exact ⟨fun hok => (by cases hok), fun ⟨hr, _⟩ => absurd hr h⟩

theorem bounds_exact_pow (w : IntWidth) :
    (w.isSigned = true →
      w.minVal = -((2 : Int) ^ (w.bitWidth - 1)) ∧
      w.maxVal = (2 : Int) ^ (w.bitWidth - 1) - 1) ∧
    (w.isSigned = false →
      w.minVal = 0 ∧ w.maxVal = (2 : Int) ^ w.bitWidth - 1) := by
  cases w <;> decide

theorem checkedAdd_iff {w : IntWidth} (a b r : FixedInt w) :
    checkedAdd a b = .ok r ↔ inRange w (a.val + b.val) ∧ r.val = a.val + b.val := mkChecked_iff

theorem checkedSub_iff {w : IntWidth} (a b r : FixedInt w) :
    checkedSub a b = .ok r ↔ inRange w (a.val - b.val) ∧ r.val = a.val - b.val := mkChecked_iff

theorem checkedMul_iff {w : IntWidth} (a b r : FixedInt w) :
    checkedMul a b = .ok r ↔ inRange w (a.val * b.val) ∧ r.val = a.val * b.val := mkChecked_iff

theorem checkedAdd_comm {w : IntWidth} (a b : FixedInt w) :
    checkedAdd a b = checkedAdd b a := by simp [checkedAdd, Int.add_comm]

theorem checkedMul_comm {w : IntWidth} (a b : FixedInt w) :
    checkedMul a b = checkedMul b a := by simp [checkedMul, Int.mul_comm]

theorem checkedDiv_iff {w : IntWidth} (a b r : FixedInt w) :
    checkedDiv a b = .ok r ↔
      b.val ≠ 0 ∧ inRange w (Int.tdiv a.val b.val) ∧ r.val = Int.tdiv a.val b.val := by
  unfold checkedDiv
  split
  · rename_i hz
    exact ⟨fun h => (by cases h), fun ⟨hne, _⟩ => absurd hz hne⟩
  · rename_i hne
    rw [mkChecked_iff]
    exact ⟨fun ⟨hr, hv⟩ => ⟨hne, hr, hv⟩, fun ⟨_, hr, hv⟩ => ⟨hr, hv⟩⟩

theorem checkedDiv_sound {w : IntWidth} {a b r : FixedInt w}
    (h : checkedDiv a b = .ok r) :
    b.val ≠ 0 ∧ inRange w (Int.tdiv a.val b.val) ∧ r.val = Int.tdiv a.val b.val :=
  (checkedDiv_iff a b r).mp h

theorem checkedDiv_zero {w : IntWidth} (a b : FixedInt w) (hz : b.val = 0) :
    checkedDiv a b = .error .divByZero := by simp [checkedDiv, hz]

theorem checkedDiv_min_neg_one {w : IntWidth} (hs : w.isSigned = true)
    (a b : FixedInt w) (ha : a.val = w.minVal) (hb : b.val = -1) :
    checkedDiv a b = .error .overflow := by
  unfold checkedDiv FixedInt.mkChecked
  have hne : b.val ≠ 0 := by omega
  have hout : ¬ inRange w (Int.tdiv a.val b.val) := by
    rw [ha, hb]; cases w <;> simp [IntWidth.isSigned] at hs <;> decide
  simp [hne, hout]

theorem checkedRem_sound {w : IntWidth} {a b r : FixedInt w}
    (h : checkedRem a b = .ok r) :
    b.val ≠ 0 ∧ inRange w (Int.tmod a.val b.val) ∧ r.val = Int.tmod a.val b.val := by
  unfold checkedRem at h
  split at h
  · cases h
  · rename_i hne
    split at h
    · cases h
    · obtain ⟨hr, hv⟩ := mkChecked_iff.mp h
      exact ⟨hne, hr, hv⟩

theorem checkedRem_zero {w : IntWidth} (a b : FixedInt w) (hz : b.val = 0) :
    checkedRem a b = .error .divByZero := by simp [checkedRem, hz]

theorem checkedRem_min_neg_one {w : IntWidth} (hs : w.isSigned = true)
    (a b : FixedInt w) (ha : a.val = w.minVal) (hb : b.val = -1) :
    checkedRem a b = .error .overflow := by simp [checkedRem, hs, ha, hb]

theorem checkedDiv_rem_identity {w : IntWidth} {a b q r : FixedInt w}
    (hq : checkedDiv a b = .ok q) (hr : checkedRem a b = .ok r) :
    b.val * q.val + r.val = a.val := by
  rw [(checkedDiv_sound hq).2.2, (checkedRem_sound hr).2.2]
  exact Int.mul_tdiv_add_tmod a.val b.val

theorem widen_exact {src dst : IntWidth} (h : CanWiden src dst) (x : FixedInt src) :
    (widen h x).val = x.val := rfl

theorem CanWiden.refl (w : IntWidth) : CanWiden w w := by cases w <;> decide

theorem CanWiden.trans {a b c : IntWidth}
    (hab : CanWiden a b) (hbc : CanWiden b c) : CanWiden a c := by
  have ⟨h1, h2⟩ := (canWiden_iff_bounds a b).mp hab
  have ⟨h3, h4⟩ := (canWiden_iff_bounds b c).mp hbc
  exact (canWiden_iff_bounds a c).mpr ⟨Int.le_trans h3 h1, Int.le_trans h2 h4⟩

theorem CanWiden.antisymm {a b : IntWidth}
    (hab : CanWiden a b) (hba : CanWiden b a) : a = b := by
  cases a <;> cases b <;> simp_all [CanWiden, canWiden]

theorem narrow_iff {src : IntWidth} (dst : IntWidth) (x : FixedInt src) (r : FixedInt dst) :
    narrow dst x = .ok r ↔ inRange dst x.val ∧ r.val = x.val := mkChecked_iff

theorem narrow_outOfRange {src : IntWidth} (dst : IntWidth) (x : FixedInt src)
    (h : ¬ inRange dst x.val) : narrow dst x = .error .outOfRange := by
  simp [narrow, FixedInt.mkChecked, h]

end SAL.Numeric
