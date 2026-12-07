import SAL.Numeric.IntProofs
import SAL.Numeric.DecimalProofs

namespace SAL.Numeric.Examples

-- Exact base-10 Decimal128 arithmetic (zero binary floating-point drift)
example : decAdd ⟨1, 1⟩ ⟨2, 1⟩ = .ok ⟨3, 1⟩ := rfl
example : decSub ⟨3, 1⟩ ⟨1, 1⟩ = .ok ⟨2, 1⟩ := rfl
example : decAdd ⟨1, 1⟩ ⟨25, 2⟩ = .ok ⟨35, 2⟩ := rfl

-- Scale-invariant equality and ordering (1.0 == 1.00)
example : decEq ⟨10, 1⟩ ⟨100, 2⟩ = true := rfl
example : decEq ⟨10, 1⟩ ⟨101, 2⟩ = false := rfl
example : decLe ⟨10, 1⟩ ⟨100, 2⟩ = true := rfl
example : decLe ⟨-5, 1⟩ ⟨1, 2⟩ = true := rfl
example : decNeg ⟨-1999, 2⟩ = ⟨1999, 2⟩ := rfl

-- Financial calculation: $19.99 * 3 + $0.03 = $60.00, normalized to 60
example : (do
    let subtotal ← decMul ⟨1999, 2⟩ ⟨3, 0⟩
    let total ← decAdd subtotal ⟨3, 2⟩
    pure (total, decNormalize total)) = .ok (⟨60, 0⟩, ⟨60, 0⟩) := rfl

example : decNormalize ⟨6000, 2⟩ = ⟨60, 0⟩ := rfl
example : decNormalize ⟨-6000, 2⟩ = ⟨-60, 0⟩ := rfl
example : decNormalize ⟨0, 5⟩ = ⟨0, 0⟩ := rfl

-- Intermediate normalization prevents false overflow on max + 0.0 and 10^-28 * 1.0
example : decAdd ⟨decMaxCoeff, 0⟩ ⟨0, 1⟩ = .ok ⟨decMaxCoeff, 0⟩ := rfl
example : decMul ⟨1, 28⟩ ⟨10, 1⟩ = .ok ⟨1, 28⟩ := rfl
example : decSub ⟨decMaxCoeff, 0⟩ ⟨decMaxCoeff, 0⟩ = .ok ⟨0, 0⟩ := rfl
example : decMul ⟨0, 28⟩ ⟨1, 28⟩ = .ok ⟨0, 0⟩ := rfl

-- Decimal128 34-digit overflow and scale overflow cleanly rejected
example : decAdd ⟨decMaxCoeff, 0⟩ ⟨1, 0⟩ = .error .overflow := rfl
example : decSub ⟨-(decMaxCoeff : Int), 0⟩ ⟨1, 0⟩ = .error .overflow := rfl
example : decMul ⟨1, 15⟩ ⟨1, 14⟩ = .error .scaleOverflow := rfl
example : decMul ⟨1, 28⟩ ⟨1, 1⟩ = .error .scaleOverflow := rfl

-- Fixed-width checked integer fixtures
private def i8Max : FixedInt .i8 := ⟨127, by decide⟩
private def i8Min : FixedInt .i8 := ⟨-128, by decide⟩
private def i8Zero : FixedInt .i8 := ⟨0, by decide⟩
private def i8One : FixedInt .i8 := ⟨1, by decide⟩
private def i8NegOne : FixedInt .i8 := ⟨-1, by decide⟩
private def i8Seven : FixedInt .i8 := ⟨7, by decide⟩
private def i8NegTwo : FixedInt .i8 := ⟨-2, by decide⟩
private def u8Zero : FixedInt .u8 := ⟨0, by decide⟩
private def u8One : FixedInt .u8 := ⟨1, by decide⟩
private def u8Max : FixedInt .u8 := ⟨255, by decide⟩
private def i16_255 : FixedInt .i16 := ⟨255, by decide⟩
private def i16_256 : FixedInt .i16 := ⟨256, by decide⟩

-- Checked fixed-width overflow, underflow, MIN / -1, and division by zero
example : checkedAdd i8Max i8One = .error .overflow := rfl
example : checkedSub u8Zero u8One = .error .overflow := rfl
example : checkedMul i8Max i8NegTwo = .error .overflow := rfl
example : checkedDiv i8Min i8NegOne = .error .overflow := rfl
example : checkedDiv i8Max i8Zero = .error .divByZero := rfl
example : checkedRem i8Min i8NegOne = .error .overflow := rfl
example : checkedRem i8Max i8Zero = .error .divByZero := rfl

-- Truncating division / remainder toward zero and in-range arithmetic
example : checkedDiv i8Seven i8NegTwo = .ok ⟨-3, by decide⟩ := rfl
example : checkedRem i8Seven i8NegTwo = .ok ⟨1, by decide⟩ := rfl
example : checkedAdd (w := .i8) ⟨10, by decide⟩ ⟨20, by decide⟩ = .ok ⟨30, by decide⟩ := rfl

-- Lossless widening (u8 255 -> i16 255) and checked narrowing (i16 256 -> u8 rejected)
example : widen (src := .u8) (dst := .i16) rfl u8Max = i16_255 := rfl
example : narrow .u8 i16_256 = .error .outOfRange := rfl
example : narrow .u8 i16_255 = .ok u8Max := rfl
example : canWiden .u8 .i8 = false := rfl
example : canWiden .u64 .i64 = false := rfl
example : canWiden .u32 .i64 = true := rfl

-- 64-bit hardware integer boundaries
private def i64Max : FixedInt .i64 := ⟨9223372036854775807, by decide⟩
private def i64Min : FixedInt .i64 := ⟨-9223372036854775808, by decide⟩
private def i64One : FixedInt .i64 := ⟨1, by decide⟩
private def i64NegOne : FixedInt .i64 := ⟨-1, by decide⟩
private def u64Max : FixedInt .u64 := ⟨18446744073709551615, by decide⟩
private def u64One : FixedInt .u64 := ⟨1, by decide⟩

example : checkedAdd i64Max i64One = .error .overflow := rfl
example : checkedDiv i64Min i64NegOne = .error .overflow := rfl
example : checkedAdd u64Max u64One = .error .overflow := rfl

end SAL.Numeric.Examples
