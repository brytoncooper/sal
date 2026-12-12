import SAL.Extract.RtBridge.Core
/-!
# `SalRt` ↔ `SAL.Numeric`: casts from unsigned sources

Every checked `SalRt` cast agrees with `SAL.Numeric.narrow`: a `.cast` fault exactly when the
value is out of the target range, otherwise the same exact integer.
-/
set_option autoImplicit false

namespace SalRt.Bridge
open SAL.Numeric

theorem cast_U8I8 (a : UInt8) : (castU8I8 a).map valI8 = lift (narrow .i8 (fixU8 a)) := by
  unfold castU8I8 narrow; exact range_bridge (by unfold inRangeI8 valU8 fixU8; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU8] at h; unfold valI8 cvtU8I8 fixU8; rw [Int8.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [Int8.size] <;> omega) rfl
theorem cast_U8I16 (a : UInt8) : (castU8I16 a).map valI16 = lift (narrow .i16 (fixU8 a)) := by
  unfold castU8I16 narrow; exact range_bridge (by unfold inRangeI16 valU8 fixU8; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU8] at h; unfold valI16 cvtU8I16 fixU8; rw [Int16.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [Int16.size] <;> omega) rfl
theorem cast_U8I32 (a : UInt8) : (castU8I32 a).map valI32 = lift (narrow .i32 (fixU8 a)) := by
  unfold castU8I32 narrow; exact range_bridge (by unfold inRangeI32 valU8 fixU8; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU8] at h; unfold valI32 cvtU8I32 fixU8; rw [Int32.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [Int32.size] <;> omega) rfl
theorem cast_U8I64 (a : UInt8) : (castU8I64 a).map valI64 = lift (narrow .i64 (fixU8 a)) := by
  unfold castU8I64 narrow; exact range_bridge (by unfold inRangeI64 valU8 fixU8; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU8] at h; unfold valI64 cvtU8I64 fixU8; rw [Int64.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [Int64.size] <;> omega) rfl
theorem cast_U8U16 (a : UInt8) : (castU8U16 a).map valU16 = lift (narrow .u16 (fixU8 a)) := by
  unfold castU8U16 narrow; exact range_bridge (by unfold inRangeU16 valU8 fixU8; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU8] at h; unfold valU16 cvtU8U16 fixU8; grind) rfl
theorem cast_U8U32 (a : UInt8) : (castU8U32 a).map valU32 = lift (narrow .u32 (fixU8 a)) := by
  unfold castU8U32 narrow; exact range_bridge (by unfold inRangeU32 valU8 fixU8; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU8] at h; unfold valU32 cvtU8U32 fixU8; grind) rfl
theorem cast_U8U64 (a : UInt8) : (castU8U64 a).map valU64 = lift (narrow .u64 (fixU8 a)) := by
  unfold castU8U64 narrow; exact range_bridge (by unfold inRangeU64 valU8 fixU8; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU8] at h; unfold valU64 cvtU8U64 fixU8; grind) rfl
theorem cast_U16I8 (a : UInt16) : (castU16I8 a).map valI8 = lift (narrow .i8 (fixU16 a)) := by
  unfold castU16I8 narrow; exact range_bridge (by unfold inRangeI8 valU16 fixU16; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU16] at h; unfold valI8 cvtU16I8 fixU16; rw [Int8.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [Int8.size] <;> omega) rfl
theorem cast_U16I16 (a : UInt16) : (castU16I16 a).map valI16 = lift (narrow .i16 (fixU16 a)) := by
  unfold castU16I16 narrow; exact range_bridge (by unfold inRangeI16 valU16 fixU16; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU16] at h; unfold valI16 cvtU16I16 fixU16; rw [Int16.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [Int16.size] <;> omega) rfl
theorem cast_U16I32 (a : UInt16) : (castU16I32 a).map valI32 = lift (narrow .i32 (fixU16 a)) := by
  unfold castU16I32 narrow; exact range_bridge (by unfold inRangeI32 valU16 fixU16; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU16] at h; unfold valI32 cvtU16I32 fixU16; rw [Int32.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [Int32.size] <;> omega) rfl
theorem cast_U16I64 (a : UInt16) : (castU16I64 a).map valI64 = lift (narrow .i64 (fixU16 a)) := by
  unfold castU16I64 narrow; exact range_bridge (by unfold inRangeI64 valU16 fixU16; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU16] at h; unfold valI64 cvtU16I64 fixU16; rw [Int64.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [Int64.size] <;> omega) rfl
theorem cast_U16U8 (a : UInt16) : (castU16U8 a).map valU8 = lift (narrow .u8 (fixU16 a)) := by
  unfold castU16U8 narrow; exact range_bridge (by unfold inRangeU8 valU16 fixU16; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU16] at h; unfold valU8 cvtU16U8 fixU16; grind) rfl
theorem cast_U16U32 (a : UInt16) : (castU16U32 a).map valU32 = lift (narrow .u32 (fixU16 a)) := by
  unfold castU16U32 narrow; exact range_bridge (by unfold inRangeU32 valU16 fixU16; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU16] at h; unfold valU32 cvtU16U32 fixU16; grind) rfl
theorem cast_U16U64 (a : UInt16) : (castU16U64 a).map valU64 = lift (narrow .u64 (fixU16 a)) := by
  unfold castU16U64 narrow; exact range_bridge (by unfold inRangeU64 valU16 fixU16; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU16] at h; unfold valU64 cvtU16U64 fixU16; grind) rfl
theorem cast_U32I8 (a : UInt32) : (castU32I8 a).map valI8 = lift (narrow .i8 (fixU32 a)) := by
  unfold castU32I8 narrow; exact range_bridge (by unfold inRangeI8 valU32 fixU32; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU32] at h; unfold valI8 cvtU32I8 fixU32; rw [Int8.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [Int8.size] <;> omega) rfl
theorem cast_U32I16 (a : UInt32) : (castU32I16 a).map valI16 = lift (narrow .i16 (fixU32 a)) := by
  unfold castU32I16 narrow; exact range_bridge (by unfold inRangeI16 valU32 fixU32; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU32] at h; unfold valI16 cvtU32I16 fixU32; rw [Int16.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [Int16.size] <;> omega) rfl
theorem cast_U32I32 (a : UInt32) : (castU32I32 a).map valI32 = lift (narrow .i32 (fixU32 a)) := by
  unfold castU32I32 narrow; exact range_bridge (by unfold inRangeI32 valU32 fixU32; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU32] at h; unfold valI32 cvtU32I32 fixU32; rw [Int32.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [Int32.size] <;> omega) rfl
theorem cast_U32I64 (a : UInt32) : (castU32I64 a).map valI64 = lift (narrow .i64 (fixU32 a)) := by
  unfold castU32I64 narrow; exact range_bridge (by unfold inRangeI64 valU32 fixU32; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU32] at h; unfold valI64 cvtU32I64 fixU32; rw [Int64.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [Int64.size] <;> omega) rfl
theorem cast_U32U8 (a : UInt32) : (castU32U8 a).map valU8 = lift (narrow .u8 (fixU32 a)) := by
  unfold castU32U8 narrow; exact range_bridge (by unfold inRangeU8 valU32 fixU32; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU32] at h; unfold valU8 cvtU32U8 fixU32; grind) rfl
theorem cast_U32U16 (a : UInt32) : (castU32U16 a).map valU16 = lift (narrow .u16 (fixU32 a)) := by
  unfold castU32U16 narrow; exact range_bridge (by unfold inRangeU16 valU32 fixU32; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU32] at h; unfold valU16 cvtU32U16 fixU32; grind) rfl
theorem cast_U32U64 (a : UInt32) : (castU32U64 a).map valU64 = lift (narrow .u64 (fixU32 a)) := by
  unfold castU32U64 narrow; exact range_bridge (by unfold inRangeU64 valU32 fixU32; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU32] at h; unfold valU64 cvtU32U64 fixU32; grind) rfl
theorem cast_U64I8 (a : UInt64) : (castU64I8 a).map valI8 = lift (narrow .i8 (fixU64 a)) := by
  unfold castU64I8 narrow; exact range_bridge (by unfold inRangeI8 valU64 fixU64; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU64] at h; unfold valI8 cvtU64I8 fixU64; rw [Int8.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [Int8.size] <;> omega) rfl
theorem cast_U64I16 (a : UInt64) : (castU64I16 a).map valI16 = lift (narrow .i16 (fixU64 a)) := by
  unfold castU64I16 narrow; exact range_bridge (by unfold inRangeI16 valU64 fixU64; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU64] at h; unfold valI16 cvtU64I16 fixU64; rw [Int16.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [Int16.size] <;> omega) rfl
theorem cast_U64I32 (a : UInt64) : (castU64I32 a).map valI32 = lift (narrow .i32 (fixU64 a)) := by
  unfold castU64I32 narrow; exact range_bridge (by unfold inRangeI32 valU64 fixU64; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU64] at h; unfold valI32 cvtU64I32 fixU64; rw [Int32.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [Int32.size] <;> omega) rfl
theorem cast_U64I64 (a : UInt64) : (castU64I64 a).map valI64 = lift (narrow .i64 (fixU64 a)) := by
  unfold castU64I64 narrow; exact range_bridge (by unfold inRangeI64 valU64 fixU64; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU64] at h; unfold valI64 cvtU64I64 fixU64; rw [Int64.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [Int64.size] <;> omega) rfl
theorem cast_U64U8 (a : UInt64) : (castU64U8 a).map valU8 = lift (narrow .u8 (fixU64 a)) := by
  unfold castU64U8 narrow; exact range_bridge (by unfold inRangeU8 valU64 fixU64; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU64] at h; unfold valU8 cvtU64U8 fixU64; grind) rfl
theorem cast_U64U16 (a : UInt64) : (castU64U16 a).map valU16 = lift (narrow .u16 (fixU64 a)) := by
  unfold castU64U16 narrow; exact range_bridge (by unfold inRangeU16 valU64 fixU64; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU64] at h; unfold valU16 cvtU64U16 fixU64; grind) rfl
theorem cast_U64U32 (a : UInt64) : (castU64U32 a).map valU32 = lift (narrow .u32 (fixU64 a)) := by
  unfold castU64U32 narrow; exact range_bridge (by unfold inRangeU32 valU64 fixU64; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixU64] at h; unfold valU32 cvtU64U32 fixU64; grind) rfl

end SalRt.Bridge
