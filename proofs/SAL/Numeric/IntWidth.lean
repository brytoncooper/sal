namespace SAL.Numeric

inductive ArithError where
  | overflow
  | underflow
  | divByZero
  | outOfRange
  | scaleOverflow
  deriving DecidableEq, Repr

inductive IntWidth where
  | i8 | i16 | i32 | i64
  | u8 | u16 | u32 | u64
  deriving DecidableEq, Repr

namespace IntWidth

def isSigned : IntWidth → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | .u8 | .u16 | .u32 | .u64 => false

def bitWidth : IntWidth → Nat
  | .i8 | .u8 => 8
  | .i16 | .u16 => 16
  | .i32 | .u32 => 32
  | .i64 | .u64 => 64

def minVal : IntWidth → Int
  | .i8  => -128
  | .i16 => -32768
  | .i32 => -2147483648
  | .i64 => -9223372036854775808
  | .u8 | .u16 | .u32 | .u64 => 0

def maxVal : IntWidth → Int
  | .i8  => 127
  | .i16 => 32767
  | .i32 => 2147483647
  | .i64 => 9223372036854775807
  | .u8  => 255
  | .u16 => 65535
  | .u32 => 4294967295
  | .u64 => 18446744073709551615

theorem minVal_le_zero (w : IntWidth) : w.minVal ≤ 0 := by cases w <;> decide
theorem zero_le_maxVal (w : IntWidth) : 0 ≤ w.maxVal := by cases w <;> decide
theorem minVal_le_maxVal (w : IntWidth) : w.minVal ≤ w.maxVal := by cases w <;> decide

end IntWidth

def inRange (w : IntWidth) (n : Int) : Prop :=
  w.minVal ≤ n ∧ n ≤ w.maxVal

instance (w : IntWidth) (n : Int) : Decidable (inRange w n) :=
  inferInstanceAs (Decidable (w.minVal ≤ n ∧ n ≤ w.maxVal))

def inRangeBool (w : IntWidth) (n : Int) : Bool :=
  decide (inRange w n)

theorem inRangeBool_iff (w : IntWidth) (n : Int) :
    inRangeBool w n = true ↔ inRange w n := by
  simp [inRangeBool]

structure FixedInt (w : IntWidth) where
  val : Int
  valid : inRange w val
  deriving DecidableEq

instance {w : IntWidth} : Repr (FixedInt w) where
  reprPrec x p := Repr.addAppParen ("FixedInt.mk " ++ repr x.val) p

@[ext]
theorem FixedInt.ext {w : IntWidth} {a b : FixedInt w} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

def canWiden : IntWidth → IntWidth → Bool
  | .i8,  .i8  | .i8,  .i16 | .i8,  .i32 | .i8,  .i64 => true
  | .i16, .i16 | .i16, .i32 | .i16, .i64 => true
  | .i32, .i32 | .i32, .i64 => true
  | .i64, .i64 => true
  | .u8,  .u8  | .u8,  .u16 | .u8,  .u32 | .u8,  .u64 => true
  | .u8,  .i16 | .u8,  .i32 | .u8,  .i64 => true
  | .u16, .u16 | .u16, .u32 | .u16, .u64 => true
  | .u16, .i32 | .u16, .i64 => true
  | .u32, .u32 | .u32, .u64 => true
  | .u32, .i64 => true
  | .u64, .u64 => true
  | _, _ => false

def CanWiden (src dst : IntWidth) : Prop :=
  canWiden src dst = true

instance (src dst : IntWidth) : Decidable (CanWiden src dst) :=
  inferInstanceAs (Decidable (canWiden src dst = true))

theorem canWiden_iff_bounds (src dst : IntWidth) :
    CanWiden src dst ↔ dst.minVal ≤ src.minVal ∧ src.maxVal ≤ dst.maxVal := by
  cases src <;> cases dst <;> decide

theorem canWiden_inRange {src dst : IntWidth} {n : Int}
    (h : CanWiden src dst) (hn : inRange src n) : inRange dst n := by
  have ⟨hmin, hmax⟩ := (canWiden_iff_bounds src dst).mp h
  exact ⟨Int.le_trans hmin hn.1, Int.le_trans hn.2 hmax⟩

end SAL.Numeric
