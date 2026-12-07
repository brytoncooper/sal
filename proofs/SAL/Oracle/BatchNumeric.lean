import SAL.Numeric.OracleOps
import SAL.Semantics

namespace SAL.Oracle.Batch

open SAL.Numeric

def arithFault : ArithError → String
  | .overflow => "overflow"
  | .underflow => "underflow"
  | .divByZero => "divByZero"
  | .outOfRange => "outOfRange"
  | .scaleOverflow => "scaleOverflow"

def intToken (s : String) : Except String Int :=
  match s.toInt? with
  | some value => .ok value
  | none => .error "invalidQuery"

def natToken (s : String) : Except String Nat :=
  match s.toNat? with
  | some value => .ok value
  | none => .error "invalidQuery"

private def width : String → Except String IntWidth
  | "i8" => .ok .i8
  | "i16" => .ok .i16
  | "i32" => .ok .i32
  | "i64" => .ok .i64
  | "u8" => .ok .u8
  | "u16" => .ok .u16
  | "u32" => .ok .u32
  | "u64" => .ok .u64
  | _ => .error "invalidQuery"

private def parseFixed (w : IntWidth) (s : String) : Except String (FixedInt w) := do
  (FixedInt.ofInt w (← intToken s)).mapError arithFault

private def showFixed {w : IntWidth} (r : Except ArithError (FixedInt w)) :
    Except String String :=
  (r.map (fun x => toString x.val)).mapError arithFault

private def boolValue (b : Bool) : String :=
  if b then "1" else "0"

private def intBinary (op x y : String) : Except String String := do
  let evaluate : FixedInt .i64 → FixedInt .i64 → Except String String ← match op with
    | "add" => pure fun a b => showFixed (checkedAdd a b)
    | "sub" => pure fun a b => showFixed (checkedSub a b)
    | "mul" => pure fun a b => showFixed (checkedMul a b)
    | "div" => pure fun a b => showFixed (checkedDiv a b)
    | "rem" => pure fun a b => showFixed (checkedRem a b)
    | "eq" => pure fun a b => pure (boolValue (compareFixed a b == .eq))
    | "ne" => pure fun a b => pure (boolValue (compareFixed a b != .eq))
    | "lt" => pure fun a b => pure (boolValue (compareFixed a b == .lt))
    | "le" => pure fun a b => pure (boolValue (compareFixed a b != .gt))
    | "gt" => pure fun a b => pure (boolValue (compareFixed a b == .gt))
    | "ge" => pure fun a b => pure (boolValue (compareFixed a b != .lt))
    | _ => throw "invalidQuery"
  evaluate (← parseFixed .i64 x) (← parseFixed .i64 y)

private def branch (condition yes no : String) : Except String String := do
  let cond ← match condition with
    | "0" => pure false
    | "1" => pure true
    | _ => throw "invalidQuery"
  let a ← parseFixed .i64 yes
  let b ← parseFixed .i64 no
  let expr : SAL.Expr :=
    .ite (.bool cond) (.number .plain (Int64.ofInt a.val)) (.number .plain (Int64.ofInt b.val))
  match SAL.eval expr [] {} with
  | .ok result =>
      match result.value with
      | .number _ n => pure (toString n.toInt)
      | _ => throw "wrongType"
  | .error _ => throw "evaluationFault"

private def parseDecimal (m s : String) : Except String Decimal := do
  (decFromScaled (← intToken m) (← natToken s)).mapError arithFault

private def showDecimal (d : Decimal) : String :=
  s!"{d.mantissa},{d.scale}"

private def showCheckedDecimal (result : Except ArithError Decimal) : Except String String :=
  (result.map showDecimal).mapError arithFault

private def decimalBinary (op m s n t : String) : Except String String := do
  let evaluate : Decimal → Decimal → Except String String ← match op with
    | "dcmp" => pure fun a b => pure (if Numeric.decEq a b then "0" else if decLe a b then "-1" else "1")
    | "dadd" => pure fun a b => showCheckedDecimal (decAdd a b)
    | "dsub" => pure fun a b => showCheckedDecimal (decSub a b)
    | "dmul" => pure fun a b => showCheckedDecimal (decMul a b)
    | _ => throw "invalidQuery"
  evaluate (← parseDecimal m s) (← parseDecimal n t)

def numeric : List String → Except String String
  | ["neg", x] => do showFixed (checkedNeg (← parseFixed .i64 x))
  | ["cast", src, dst, x] => do
      let a ← parseFixed (← width src) x
      let target ← width dst
      if h : CanWiden _ target then pure (toString (widen h a).val)
      else showFixed (narrow target a)
  | ["if", cond, yes, no] => branch cond yes no
  | ["dscaled", m, s] => do pure (showDecimal (← parseDecimal m s))
  | ["dscale", m, s] => do pure (toString (← parseDecimal m s).scale)
  | ["dtrunc", m, s] => do showFixed (decTruncI64 (← parseDecimal m s))
  | [op, x, y] => intBinary op x y
  | [op, m, s, n, t] => decimalBinary op m s n t
  | _ => .error "invalidQuery"

end SAL.Oracle.Batch
