import SAL.Numeric.IntWidth
import SAL.Numeric.Decimal

namespace SAL.Numeric

def alignMantissa (d : Decimal) (targetScale : Nat) : Int :=
  d.mantissa * (10 ^ (targetScale - d.scale) : Int)

def decNormalizeAux (m : Int) : Nat → Decimal
  | 0 => ⟨m, 0⟩
  | s + 1 =>
    if m % 10 == 0 then
      decNormalizeAux (m / 10) s
    else
      ⟨m, s + 1⟩

def decNormalize (a : Decimal) : Decimal :=
  if a.mantissa == 0 then ⟨0, 0⟩ else decNormalizeAux a.mantissa a.scale

def mkCheckedDec (m : Int) (s : Nat) : Except ArithError Decimal :=
  let norm := decNormalize ⟨m, s⟩
  if norm.scale > decMaxScale then
    .error .scaleOverflow
  else if inDecRangeBool norm.mantissa then
    .ok norm
  else
    .error .overflow

def decAdd (a b : Decimal) : Except ArithError Decimal :=
  mkCheckedDec (alignMantissa a (max a.scale b.scale) + alignMantissa b (max a.scale b.scale))
    (max a.scale b.scale)

def decSub (a b : Decimal) : Except ArithError Decimal :=
  mkCheckedDec (alignMantissa a (max a.scale b.scale) - alignMantissa b (max a.scale b.scale))
    (max a.scale b.scale)

def decMul (a b : Decimal) : Except ArithError Decimal :=
  mkCheckedDec (a.mantissa * b.mantissa) (a.scale + b.scale)

def decNeg (a : Decimal) : Decimal :=
  ⟨-a.mantissa, a.scale⟩

end SAL.Numeric
