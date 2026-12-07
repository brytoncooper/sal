import SAL.Numeric.IntWidth
import SAL.Numeric.IntOps
import SAL.Numeric.IntProofs
import SAL.Numeric.Decimal
import SAL.Numeric.DecimalOps
import SAL.Numeric.DecimalProofs
import SAL.Numeric.Examples

/-!
SAL numeric semantics: checked fixed-width hardware integers (`Int8`..`Int64`,
`UInt8`..`UInt64`) with lossless widening / checked narrowing, and exact base-10
`Decimal` (`Decimal128`, 34 exact decimal digits) with proved rational exactness.
-/
