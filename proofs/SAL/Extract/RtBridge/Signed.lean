import SAL.Extract.RtBridge.Core
/-!
# `SalRt` ↔ `SAL.Numeric`: signed arithmetic

For every width, the checked `SalRt` operation and the `SAL.Numeric` checked operation agree:
same fault, or the same exact integer result.
-/
set_option autoImplicit false

namespace SalRt.Bridge
open SAL.Numeric

-- ── Int8 ──
theorem add_I8 (a b : Int8) : (addI8 a b).map valI8 = lift (checkedAdd (fixI8 a) (fixI8 b)) := by
  unfold addI8 checkedAdd; exact range_bridge (by unfold addOkI8 inRangeI8 valI8 fixI8; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI8] at h; unfold valI8 fixI8; rw [Int8.toInt_add, Int.bmod_eq_of_le] <;> omega) rfl
theorem sub_I8 (a b : Int8) : (subI8 a b).map valI8 = lift (checkedSub (fixI8 a) (fixI8 b)) := by
  unfold subI8 checkedSub; exact range_bridge (by unfold subOkI8 inRangeI8 valI8 fixI8; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI8] at h; unfold valI8 fixI8; rw [Int8.toInt_sub, Int.bmod_eq_of_le] <;> omega) rfl
theorem mul_I8 (a b : Int8) : (mulI8 a b).map valI8 = lift (checkedMul (fixI8 a) (fixI8 b)) := by
  unfold mulI8 checkedMul; exact range_bridge (by unfold mulOkI8 inRangeI8 valI8 fixI8; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI8] at h; unfold valI8 fixI8; rw [Int8.toInt_mul, Int.bmod_eq_of_le] <;> omega) rfl
theorem div_I8 (a b : Int8) : (divI8 a b).map valI8 = lift (checkedDiv (fixI8 a) (fixI8 b)) := by
  unfold divI8 checkedDiv
  refine div_bridge (by unfold nonZeroI8 fixI8; simp [← Int8.toInt_inj]) (fun hb => ?_) (fun hb h => ?_)
  · unfold divOkI8 valI8 fixI8; simp only [inRange, IntWidth.minVal, IntWidth.maxVal]
    by_cases hm : a.toInt = -128 ∧ b.toInt = -1
    · simp only [hm]; decide
    · rw [tdivI8 a b hm]; grind
  · simp only [valI8, fixI8]; by_cases hm : a.toInt = -128 ∧ b.toInt = -1
    · simp [fixI8, hm, inRange, IntWidth.minVal, IntWidth.maxVal] at h
    · exact (tdivI8 a b hm).symm
theorem rem_I8 (a b : Int8) : (remI8 a b).map valI8 = lift (checkedRem (fixI8 a) (fixI8 b)) := by
  unfold remI8 checkedRem
  refine rem_bridge (by unfold nonZeroI8 fixI8; simp [← Int8.toInt_inj])
    (fun hb => by unfold divOkI8 valI8 fixI8; simp [IntWidth.isSigned, IntWidth.minVal]; grind) (fun hb hm => ?_)
  rw [fixI8, fixI8, valI8, ← Int8.toInt_mod]; simp only [inRange, IntWidth.minVal, IntWidth.maxVal]; grind

-- ── Int16 ──
theorem add_I16 (a b : Int16) : (addI16 a b).map valI16 = lift (checkedAdd (fixI16 a) (fixI16 b)) := by
  unfold addI16 checkedAdd; exact range_bridge (by unfold addOkI16 inRangeI16 valI16 fixI16; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI16] at h; unfold valI16 fixI16; rw [Int16.toInt_add, Int.bmod_eq_of_le] <;> omega) rfl
theorem sub_I16 (a b : Int16) : (subI16 a b).map valI16 = lift (checkedSub (fixI16 a) (fixI16 b)) := by
  unfold subI16 checkedSub; exact range_bridge (by unfold subOkI16 inRangeI16 valI16 fixI16; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI16] at h; unfold valI16 fixI16; rw [Int16.toInt_sub, Int.bmod_eq_of_le] <;> omega) rfl
theorem mul_I16 (a b : Int16) : (mulI16 a b).map valI16 = lift (checkedMul (fixI16 a) (fixI16 b)) := by
  unfold mulI16 checkedMul; exact range_bridge (by unfold mulOkI16 inRangeI16 valI16 fixI16; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI16] at h; unfold valI16 fixI16; rw [Int16.toInt_mul, Int.bmod_eq_of_le] <;> omega) rfl
theorem div_I16 (a b : Int16) : (divI16 a b).map valI16 = lift (checkedDiv (fixI16 a) (fixI16 b)) := by
  unfold divI16 checkedDiv
  refine div_bridge (by unfold nonZeroI16 fixI16; simp [← Int16.toInt_inj]) (fun hb => ?_) (fun hb h => ?_)
  · unfold divOkI16 valI16 fixI16; simp only [inRange, IntWidth.minVal, IntWidth.maxVal]
    by_cases hm : a.toInt = -32768 ∧ b.toInt = -1
    · simp only [hm]; decide
    · rw [tdivI16 a b hm]; grind
  · simp only [valI16, fixI16]; by_cases hm : a.toInt = -32768 ∧ b.toInt = -1
    · simp [fixI16, hm, inRange, IntWidth.minVal, IntWidth.maxVal] at h
    · exact (tdivI16 a b hm).symm
theorem rem_I16 (a b : Int16) : (remI16 a b).map valI16 = lift (checkedRem (fixI16 a) (fixI16 b)) := by
  unfold remI16 checkedRem
  refine rem_bridge (by unfold nonZeroI16 fixI16; simp [← Int16.toInt_inj])
    (fun hb => by unfold divOkI16 valI16 fixI16; simp [IntWidth.isSigned, IntWidth.minVal]; grind) (fun hb hm => ?_)
  rw [fixI16, fixI16, valI16, ← Int16.toInt_mod]; simp only [inRange, IntWidth.minVal, IntWidth.maxVal]; grind

-- ── Int32 ──
theorem add_I32 (a b : Int32) : (addI32 a b).map valI32 = lift (checkedAdd (fixI32 a) (fixI32 b)) := by
  unfold addI32 checkedAdd; exact range_bridge (by unfold addOkI32 inRangeI32 valI32 fixI32; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI32] at h; unfold valI32 fixI32; rw [Int32.toInt_add, Int.bmod_eq_of_le] <;> omega) rfl
theorem sub_I32 (a b : Int32) : (subI32 a b).map valI32 = lift (checkedSub (fixI32 a) (fixI32 b)) := by
  unfold subI32 checkedSub; exact range_bridge (by unfold subOkI32 inRangeI32 valI32 fixI32; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI32] at h; unfold valI32 fixI32; rw [Int32.toInt_sub, Int.bmod_eq_of_le] <;> omega) rfl
theorem mul_I32 (a b : Int32) : (mulI32 a b).map valI32 = lift (checkedMul (fixI32 a) (fixI32 b)) := by
  unfold mulI32 checkedMul; exact range_bridge (by unfold mulOkI32 inRangeI32 valI32 fixI32; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI32] at h; unfold valI32 fixI32; rw [Int32.toInt_mul, Int.bmod_eq_of_le] <;> omega) rfl
theorem div_I32 (a b : Int32) : (divI32 a b).map valI32 = lift (checkedDiv (fixI32 a) (fixI32 b)) := by
  unfold divI32 checkedDiv
  refine div_bridge (by unfold nonZeroI32 fixI32; simp [← Int32.toInt_inj]) (fun hb => ?_) (fun hb h => ?_)
  · unfold divOkI32 valI32 fixI32; simp only [inRange, IntWidth.minVal, IntWidth.maxVal]
    by_cases hm : a.toInt = -2147483648 ∧ b.toInt = -1
    · simp only [hm]; decide
    · rw [tdivI32 a b hm]; grind
  · simp only [valI32, fixI32]; by_cases hm : a.toInt = -2147483648 ∧ b.toInt = -1
    · simp [fixI32, hm, inRange, IntWidth.minVal, IntWidth.maxVal] at h
    · exact (tdivI32 a b hm).symm
theorem rem_I32 (a b : Int32) : (remI32 a b).map valI32 = lift (checkedRem (fixI32 a) (fixI32 b)) := by
  unfold remI32 checkedRem
  refine rem_bridge (by unfold nonZeroI32 fixI32; simp [← Int32.toInt_inj])
    (fun hb => by unfold divOkI32 valI32 fixI32; simp [IntWidth.isSigned, IntWidth.minVal]; grind) (fun hb hm => ?_)
  rw [fixI32, fixI32, valI32, ← Int32.toInt_mod]; simp only [inRange, IntWidth.minVal, IntWidth.maxVal]; grind

-- ── Int64 ──
theorem add_I64 (a b : Int64) : (addI64 a b).map valI64 = lift (checkedAdd (fixI64 a) (fixI64 b)) := by
  unfold addI64 checkedAdd; exact range_bridge (by unfold addOkI64 inRangeI64 valI64 fixI64; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI64] at h; unfold valI64 fixI64; rw [Int64.toInt_add, Int.bmod_eq_of_le] <;> omega) rfl
theorem sub_I64 (a b : Int64) : (subI64 a b).map valI64 = lift (checkedSub (fixI64 a) (fixI64 b)) := by
  unfold subI64 checkedSub; exact range_bridge (by unfold subOkI64 inRangeI64 valI64 fixI64; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI64] at h; unfold valI64 fixI64; rw [Int64.toInt_sub, Int.bmod_eq_of_le] <;> omega) rfl
theorem mul_I64 (a b : Int64) : (mulI64 a b).map valI64 = lift (checkedMul (fixI64 a) (fixI64 b)) := by
  unfold mulI64 checkedMul; exact range_bridge (by unfold mulOkI64 inRangeI64 valI64 fixI64; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI64] at h; unfold valI64 fixI64; rw [Int64.toInt_mul, Int.bmod_eq_of_le] <;> omega) rfl
theorem div_I64 (a b : Int64) : (divI64 a b).map valI64 = lift (checkedDiv (fixI64 a) (fixI64 b)) := by
  unfold divI64 checkedDiv
  refine div_bridge (by unfold nonZeroI64 fixI64; simp [← Int64.toInt_inj]) (fun hb => ?_) (fun hb h => ?_)
  · unfold divOkI64 valI64 fixI64; simp only [inRange, IntWidth.minVal, IntWidth.maxVal]
    by_cases hm : a.toInt = -9223372036854775808 ∧ b.toInt = -1
    · simp only [hm]; decide
    · rw [tdivI64 a b hm]; grind
  · simp only [valI64, fixI64]; by_cases hm : a.toInt = -9223372036854775808 ∧ b.toInt = -1
    · simp [fixI64, hm, inRange, IntWidth.minVal, IntWidth.maxVal] at h
    · exact (tdivI64 a b hm).symm
theorem rem_I64 (a b : Int64) : (remI64 a b).map valI64 = lift (checkedRem (fixI64 a) (fixI64 b)) := by
  unfold remI64 checkedRem
  refine rem_bridge (by unfold nonZeroI64 fixI64; simp [← Int64.toInt_inj])
    (fun hb => by unfold divOkI64 valI64 fixI64; simp [IntWidth.isSigned, IntWidth.minVal]; grind) (fun hb hm => ?_)
  rw [fixI64, fixI64, valI64, ← Int64.toInt_mod]; simp only [inRange, IntWidth.minVal, IntWidth.maxVal]; grind

end SalRt.Bridge
