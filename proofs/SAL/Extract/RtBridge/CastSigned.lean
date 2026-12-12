import SAL.Extract.RtBridge.Core
/-!
# `SalRt` ↔ `SAL.Numeric`: casts from signed sources

Every checked `SalRt` cast agrees with `SAL.Numeric.narrow`: a `.cast` fault exactly when the
value is out of the target range, otherwise the same exact integer.
-/
set_option autoImplicit false

namespace SalRt.Bridge
open SAL.Numeric

theorem cast_I8I16 (a : Int8) : (castI8I16 a).map valI16 = lift (narrow .i16 (fixI8 a)) := by
  unfold castI8I16 narrow; exact range_bridge (by unfold inRangeI16 valI8 fixI8; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI8] at h; unfold valI16 cvtI8I16 fixI8; grind) rfl
theorem cast_I8I32 (a : Int8) : (castI8I32 a).map valI32 = lift (narrow .i32 (fixI8 a)) := by
  unfold castI8I32 narrow; exact range_bridge (by unfold inRangeI32 valI8 fixI8; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI8] at h; unfold valI32 cvtI8I32 fixI8; grind) rfl
theorem cast_I8I64 (a : Int8) : (castI8I64 a).map valI64 = lift (narrow .i64 (fixI8 a)) := by
  unfold castI8I64 narrow; exact range_bridge (by unfold inRangeI64 valI8 fixI8; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI8] at h; unfold valI64 cvtI8I64 fixI8; grind) rfl
theorem cast_I8U8 (a : Int8) : (castI8U8 a).map valU8 = lift (narrow .u8 (fixI8 a)) := by
  unfold castI8U8 narrow; exact range_bridge (by unfold inRangeU8 valI8 fixI8; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI8] at h; unfold valU8 cvtI8U8 fixI8; grind) rfl
theorem cast_I8U16 (a : Int8) : (castI8U16 a).map valU16 = lift (narrow .u16 (fixI8 a)) := by
  unfold castI8U16 narrow; exact range_bridge (by unfold inRangeU16 valI8 fixI8; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI8] at h; unfold valU16 cvtI8U16 fixI8; grind) rfl
theorem cast_I8U32 (a : Int8) : (castI8U32 a).map valU32 = lift (narrow .u32 (fixI8 a)) := by
  unfold castI8U32 narrow; exact range_bridge (by unfold inRangeU32 valI8 fixI8; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI8] at h; unfold valU32 cvtI8U32 fixI8; grind) rfl
theorem cast_I8U64 (a : Int8) : (castI8U64 a).map valU64 = lift (narrow .u64 (fixI8 a)) := by
  unfold castI8U64 narrow; exact range_bridge (by unfold inRangeU64 valI8 fixI8; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI8] at h; unfold valU64 cvtI8U64 fixI8; grind) rfl
theorem cast_I16I8 (a : Int16) : (castI16I8 a).map valI8 = lift (narrow .i8 (fixI16 a)) := by
  unfold castI16I8 narrow; exact range_bridge (by unfold inRangeI8 valI16 fixI16; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI16] at h; unfold valI8 cvtI16I8 fixI16; grind) rfl
theorem cast_I16I32 (a : Int16) : (castI16I32 a).map valI32 = lift (narrow .i32 (fixI16 a)) := by
  unfold castI16I32 narrow; exact range_bridge (by unfold inRangeI32 valI16 fixI16; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI16] at h; unfold valI32 cvtI16I32 fixI16; grind) rfl
theorem cast_I16I64 (a : Int16) : (castI16I64 a).map valI64 = lift (narrow .i64 (fixI16 a)) := by
  unfold castI16I64 narrow; exact range_bridge (by unfold inRangeI64 valI16 fixI16; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI16] at h; unfold valI64 cvtI16I64 fixI16; grind) rfl
theorem cast_I16U8 (a : Int16) : (castI16U8 a).map valU8 = lift (narrow .u8 (fixI16 a)) := by
  unfold castI16U8 narrow; exact range_bridge (by unfold inRangeU8 valI16 fixI16; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI16] at h; unfold valU8 cvtI16U8 fixI16; grind) rfl
theorem cast_I16U16 (a : Int16) : (castI16U16 a).map valU16 = lift (narrow .u16 (fixI16 a)) := by
  unfold castI16U16 narrow; exact range_bridge (by unfold inRangeU16 valI16 fixI16; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI16] at h; unfold valU16 cvtI16U16 fixI16; grind) rfl
theorem cast_I16U32 (a : Int16) : (castI16U32 a).map valU32 = lift (narrow .u32 (fixI16 a)) := by
  unfold castI16U32 narrow; exact range_bridge (by unfold inRangeU32 valI16 fixI16; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI16] at h; unfold valU32 cvtI16U32 fixI16; grind) rfl
theorem cast_I16U64 (a : Int16) : (castI16U64 a).map valU64 = lift (narrow .u64 (fixI16 a)) := by
  unfold castI16U64 narrow; exact range_bridge (by unfold inRangeU64 valI16 fixI16; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI16] at h; unfold valU64 cvtI16U64 fixI16; grind) rfl
theorem cast_I32I8 (a : Int32) : (castI32I8 a).map valI8 = lift (narrow .i8 (fixI32 a)) := by
  unfold castI32I8 narrow; exact range_bridge (by unfold inRangeI8 valI32 fixI32; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI32] at h; unfold valI8 cvtI32I8 fixI32; grind) rfl
theorem cast_I32I16 (a : Int32) : (castI32I16 a).map valI16 = lift (narrow .i16 (fixI32 a)) := by
  unfold castI32I16 narrow; exact range_bridge (by unfold inRangeI16 valI32 fixI32; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI32] at h; unfold valI16 cvtI32I16 fixI32; grind) rfl
theorem cast_I32I64 (a : Int32) : (castI32I64 a).map valI64 = lift (narrow .i64 (fixI32 a)) := by
  unfold castI32I64 narrow; exact range_bridge (by unfold inRangeI64 valI32 fixI32; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI32] at h; unfold valI64 cvtI32I64 fixI32; grind) rfl
theorem cast_I32U8 (a : Int32) : (castI32U8 a).map valU8 = lift (narrow .u8 (fixI32 a)) := by
  unfold castI32U8 narrow; exact range_bridge (by unfold inRangeU8 valI32 fixI32; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI32] at h; unfold valU8 cvtI32U8 fixI32; grind) rfl
theorem cast_I32U16 (a : Int32) : (castI32U16 a).map valU16 = lift (narrow .u16 (fixI32 a)) := by
  unfold castI32U16 narrow; exact range_bridge (by unfold inRangeU16 valI32 fixI32; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI32] at h; unfold valU16 cvtI32U16 fixI32; grind) rfl
theorem cast_I32U32 (a : Int32) : (castI32U32 a).map valU32 = lift (narrow .u32 (fixI32 a)) := by
  unfold castI32U32 narrow; exact range_bridge (by unfold inRangeU32 valI32 fixI32; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI32] at h; unfold valU32 cvtI32U32 fixI32; grind) rfl
theorem cast_I32U64 (a : Int32) : (castI32U64 a).map valU64 = lift (narrow .u64 (fixI32 a)) := by
  unfold castI32U64 narrow; exact range_bridge (by unfold inRangeU64 valI32 fixI32; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI32] at h; unfold valU64 cvtI32U64 fixI32; grind) rfl
theorem cast_I64I8 (a : Int64) : (castI64I8 a).map valI8 = lift (narrow .i8 (fixI64 a)) := by
  unfold castI64I8 narrow; exact range_bridge (by unfold inRangeI8 valI64 fixI64; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI64] at h; unfold valI8 cvtI64I8 fixI64; grind) rfl
theorem cast_I64I16 (a : Int64) : (castI64I16 a).map valI16 = lift (narrow .i16 (fixI64 a)) := by
  unfold castI64I16 narrow; exact range_bridge (by unfold inRangeI16 valI64 fixI64; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI64] at h; unfold valI16 cvtI64I16 fixI64; grind) rfl
theorem cast_I64I32 (a : Int64) : (castI64I32 a).map valI32 = lift (narrow .i32 (fixI64 a)) := by
  unfold castI64I32 narrow; exact range_bridge (by unfold inRangeI32 valI64 fixI64; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI64] at h; unfold valI32 cvtI64I32 fixI64; grind) rfl
theorem cast_I64U8 (a : Int64) : (castI64U8 a).map valU8 = lift (narrow .u8 (fixI64 a)) := by
  unfold castI64U8 narrow; exact range_bridge (by unfold inRangeU8 valI64 fixI64; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI64] at h; unfold valU8 cvtI64U8 fixI64; grind) rfl
theorem cast_I64U16 (a : Int64) : (castI64U16 a).map valU16 = lift (narrow .u16 (fixI64 a)) := by
  unfold castI64U16 narrow; exact range_bridge (by unfold inRangeU16 valI64 fixI64; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI64] at h; unfold valU16 cvtI64U16 fixI64; grind) rfl
theorem cast_I64U32 (a : Int64) : (castI64U32 a).map valU32 = lift (narrow .u32 (fixI64 a)) := by
  unfold castI64U32 narrow; exact range_bridge (by unfold inRangeU32 valI64 fixI64; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI64] at h; unfold valU32 cvtI64U32 fixI64; grind) rfl
theorem cast_I64U64 (a : Int64) : (castI64U64 a).map valU64 = lift (narrow .u64 (fixI64 a)) := by
  unfold castI64U64 narrow; exact range_bridge (by unfold inRangeU64 valI64 fixI64; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
    (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, fixI64] at h; unfold valU64 cvtI64U64 fixI64; grind) rfl

end SalRt.Bridge
