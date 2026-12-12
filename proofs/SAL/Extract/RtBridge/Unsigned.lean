import SAL.Extract.RtBridge.Core
/-!
# `SalRt` ↔ `SAL.Numeric`: unsigned arithmetic

For every width, the checked `SalRt` operation and the `SAL.Numeric` checked operation agree:
same fault, or the same exact integer result.
-/
set_option autoImplicit false

namespace SalRt.Bridge
open SAL.Numeric

-- ── UInt8 ──
theorem add_U8 (a b : UInt8) : (addU8 a b).map valU8 = lift (checkedAdd (fixU8 a) (fixU8 b)) := by
  unfold addU8 checkedAdd; exact range_bridge (by unfold addOkU8 inRangeU8 valU8 fixU8; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU8] at h; simp only [valU8, fixU8]; rw [UInt8.toNat_add, Nat.mod_eq_of_lt] <;> omega) rfl
theorem sub_U8 (a b : UInt8) : (subU8 a b).map valU8 = lift (checkedSub (fixU8 a) (fixU8 b)) := by
  unfold subU8 checkedSub; exact range_bridge (by unfold subOkU8 inRangeU8 valU8 fixU8; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU8] at h; unfold valU8 fixU8; grind) rfl
theorem mul_U8 (a b : UInt8) : (mulU8 a b).map valU8 = lift (checkedMul (fixU8 a) (fixU8 b)) := by
  unfold mulU8 checkedMul; exact range_bridge (by unfold mulOkU8 inRangeU8 valU8 fixU8; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU8] at h; simp only [valU8, fixU8]; rw [UInt8.toNat_mul, Nat.mod_eq_of_lt] <;> omega) rfl
theorem div_U8 (a b : UInt8) : (divU8 a b).map valU8 = lift (checkedDiv (fixU8 a) (fixU8 b)) := by
  unfold divU8 checkedDiv
  refine div_bridge (by unfold nonZeroU8 fixU8; simp [← UInt8.toNat_inj]) (fun hb => ?_) (fun hb h => ?_) <;>
    simp only [divOkU8, valU8, fixU8, ← Int.ofNat_tdiv, ← UInt8.toNat_div, inRange, IntWidth.minVal, IntWidth.maxVal] <;> grind
theorem rem_U8 (a b : UInt8) : (remU8 a b).map valU8 = lift (checkedRem (fixU8 a) (fixU8 b)) := by
  unfold remU8 checkedRem
  refine rem_bridge (by unfold nonZeroU8 fixU8; simp [← UInt8.toNat_inj]) (fun hb => by simp [divOkU8, IntWidth.isSigned]) (fun hb hm => ?_)
  simp only [valU8, fixU8, ← Int.ofNat_tmod, ← UInt8.toNat_mod, inRange, IntWidth.minVal, IntWidth.maxVal]; grind

-- ── UInt16 ──
theorem add_U16 (a b : UInt16) : (addU16 a b).map valU16 = lift (checkedAdd (fixU16 a) (fixU16 b)) := by
  unfold addU16 checkedAdd; exact range_bridge (by unfold addOkU16 inRangeU16 valU16 fixU16; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU16] at h; simp only [valU16, fixU16]; rw [UInt16.toNat_add, Nat.mod_eq_of_lt] <;> omega) rfl
theorem sub_U16 (a b : UInt16) : (subU16 a b).map valU16 = lift (checkedSub (fixU16 a) (fixU16 b)) := by
  unfold subU16 checkedSub; exact range_bridge (by unfold subOkU16 inRangeU16 valU16 fixU16; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU16] at h; unfold valU16 fixU16; grind) rfl
theorem mul_U16 (a b : UInt16) : (mulU16 a b).map valU16 = lift (checkedMul (fixU16 a) (fixU16 b)) := by
  unfold mulU16 checkedMul; exact range_bridge (by unfold mulOkU16 inRangeU16 valU16 fixU16; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU16] at h; simp only [valU16, fixU16]; rw [UInt16.toNat_mul, Nat.mod_eq_of_lt] <;> omega) rfl
theorem div_U16 (a b : UInt16) : (divU16 a b).map valU16 = lift (checkedDiv (fixU16 a) (fixU16 b)) := by
  unfold divU16 checkedDiv
  refine div_bridge (by unfold nonZeroU16 fixU16; simp [← UInt16.toNat_inj]) (fun hb => ?_) (fun hb h => ?_) <;>
    simp only [divOkU16, valU16, fixU16, ← Int.ofNat_tdiv, ← UInt16.toNat_div, inRange, IntWidth.minVal, IntWidth.maxVal] <;> grind
theorem rem_U16 (a b : UInt16) : (remU16 a b).map valU16 = lift (checkedRem (fixU16 a) (fixU16 b)) := by
  unfold remU16 checkedRem
  refine rem_bridge (by unfold nonZeroU16 fixU16; simp [← UInt16.toNat_inj]) (fun hb => by simp [divOkU16, IntWidth.isSigned]) (fun hb hm => ?_)
  simp only [valU16, fixU16, ← Int.ofNat_tmod, ← UInt16.toNat_mod, inRange, IntWidth.minVal, IntWidth.maxVal]; grind

-- ── UInt32 ──
theorem add_U32 (a b : UInt32) : (addU32 a b).map valU32 = lift (checkedAdd (fixU32 a) (fixU32 b)) := by
  unfold addU32 checkedAdd; exact range_bridge (by unfold addOkU32 inRangeU32 valU32 fixU32; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU32] at h; simp only [valU32, fixU32]; rw [UInt32.toNat_add, Nat.mod_eq_of_lt] <;> omega) rfl
theorem sub_U32 (a b : UInt32) : (subU32 a b).map valU32 = lift (checkedSub (fixU32 a) (fixU32 b)) := by
  unfold subU32 checkedSub; exact range_bridge (by unfold subOkU32 inRangeU32 valU32 fixU32; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU32] at h; unfold valU32 fixU32; grind) rfl
theorem mul_U32 (a b : UInt32) : (mulU32 a b).map valU32 = lift (checkedMul (fixU32 a) (fixU32 b)) := by
  unfold mulU32 checkedMul; exact range_bridge (by unfold mulOkU32 inRangeU32 valU32 fixU32; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU32] at h; simp only [valU32, fixU32]; rw [UInt32.toNat_mul, Nat.mod_eq_of_lt] <;> omega) rfl
theorem div_U32 (a b : UInt32) : (divU32 a b).map valU32 = lift (checkedDiv (fixU32 a) (fixU32 b)) := by
  unfold divU32 checkedDiv
  refine div_bridge (by unfold nonZeroU32 fixU32; simp [← UInt32.toNat_inj]) (fun hb => ?_) (fun hb h => ?_) <;>
    simp only [divOkU32, valU32, fixU32, ← Int.ofNat_tdiv, ← UInt32.toNat_div, inRange, IntWidth.minVal, IntWidth.maxVal] <;> grind
theorem rem_U32 (a b : UInt32) : (remU32 a b).map valU32 = lift (checkedRem (fixU32 a) (fixU32 b)) := by
  unfold remU32 checkedRem
  refine rem_bridge (by unfold nonZeroU32 fixU32; simp [← UInt32.toNat_inj]) (fun hb => by simp [divOkU32, IntWidth.isSigned]) (fun hb hm => ?_)
  simp only [valU32, fixU32, ← Int.ofNat_tmod, ← UInt32.toNat_mod, inRange, IntWidth.minVal, IntWidth.maxVal]; grind

-- ── UInt64 ──
theorem add_U64 (a b : UInt64) : (addU64 a b).map valU64 = lift (checkedAdd (fixU64 a) (fixU64 b)) := by
  unfold addU64 checkedAdd; exact range_bridge (by unfold addOkU64 inRangeU64 valU64 fixU64; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU64] at h; simp only [valU64, fixU64]; rw [UInt64.toNat_add, Nat.mod_eq_of_lt] <;> omega) rfl
theorem sub_U64 (a b : UInt64) : (subU64 a b).map valU64 = lift (checkedSub (fixU64 a) (fixU64 b)) := by
  unfold subU64 checkedSub; exact range_bridge (by unfold subOkU64 inRangeU64 valU64 fixU64; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU64] at h; unfold valU64 fixU64; grind) rfl
theorem mul_U64 (a b : UInt64) : (mulU64 a b).map valU64 = lift (checkedMul (fixU64 a) (fixU64 b)) := by
  unfold mulU64 checkedMul; exact range_bridge (by unfold mulOkU64 inRangeU64 valU64 fixU64; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU64] at h; simp only [valU64, fixU64]; rw [UInt64.toNat_mul, Nat.mod_eq_of_lt] <;> omega) rfl
theorem div_U64 (a b : UInt64) : (divU64 a b).map valU64 = lift (checkedDiv (fixU64 a) (fixU64 b)) := by
  unfold divU64 checkedDiv
  refine div_bridge (by unfold nonZeroU64 fixU64; simp [← UInt64.toNat_inj]) (fun hb => ?_) (fun hb h => ?_) <;>
    simp only [divOkU64, valU64, fixU64, ← Int.ofNat_tdiv, ← UInt64.toNat_div, inRange, IntWidth.minVal, IntWidth.maxVal] <;> grind
theorem rem_U64 (a b : UInt64) : (remU64 a b).map valU64 = lift (checkedRem (fixU64 a) (fixU64 b)) := by
  unfold remU64 checkedRem
  refine rem_bridge (by unfold nonZeroU64 fixU64; simp [← UInt64.toNat_inj]) (fun hb => by simp [divOkU64, IntWidth.isSigned]) (fun hb hm => ?_)
  simp only [valU64, fixU64, ← Int.ofNat_tmod, ← UInt64.toNat_mod, inRange, IntWidth.minVal, IntWidth.maxVal]; grind

end SalRt.Bridge
