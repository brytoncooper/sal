import SAL.Extract.Rt
import SAL.Numeric.IntOps
/-!
# `SalRt` ↔ `SAL.Numeric` bridge: shared definitions

`faultOf` maps `SAL.Numeric.ArithError` onto the `SalRt.SalFault` the emitted Lean code raises;
`lift` forgets the width proof; `fixW` views a machine integer as a `FixedInt`. The three
`*_bridge` lemmas reduce every agreement theorem to its arithmetic facts.
-/
set_option autoImplicit false

namespace SalRt.Bridge
open SAL.Numeric

/-- The `SalFault` a `SAL.Numeric` error surfaces as in extracted code. -/
def faultOf : ArithError → SalFault
  | .overflow | .underflow | .scaleOverflow => .overflow
  | .divByZero => .divZero
  | .outOfRange => .cast

/-- A `SAL.Numeric` result as an exact integer (or the extracted fault). -/
def lift {w : IntWidth} : Except ArithError (FixedInt w) → Except SalFault Int
  | .ok s => .ok s.val
  | .error e => .error (faultOf e)

def fixI8 (a : Int8) : FixedInt .i8 := ⟨a.toInt, by simp only [inRange, IntWidth.minVal, IntWidth.maxVal]; grind⟩
def fixI16 (a : Int16) : FixedInt .i16 := ⟨a.toInt, by simp only [inRange, IntWidth.minVal, IntWidth.maxVal]; grind⟩
def fixI32 (a : Int32) : FixedInt .i32 := ⟨a.toInt, by simp only [inRange, IntWidth.minVal, IntWidth.maxVal]; grind⟩
def fixI64 (a : Int64) : FixedInt .i64 := ⟨a.toInt, by simp only [inRange, IntWidth.minVal, IntWidth.maxVal]; grind⟩
def fixU8 (a : UInt8) : FixedInt .u8 := ⟨a.toNat, by simp only [inRange, IntWidth.minVal, IntWidth.maxVal]; grind⟩
def fixU16 (a : UInt16) : FixedInt .u16 := ⟨a.toNat, by simp only [inRange, IntWidth.minVal, IntWidth.maxVal]; grind⟩
def fixU32 (a : UInt32) : FixedInt .u32 := ⟨a.toNat, by simp only [inRange, IntWidth.minVal, IntWidth.maxVal]; grind⟩
def fixU64 (a : UInt64) : FixedInt .u64 := ⟨a.toNat, by simp only [inRange, IntWidth.minVal, IntWidth.maxVal]; grind⟩

theorem range_bridge {α : Type} {w : IntWidth} {c : Bool} {x : α} {val : α → Int} {n : Int} {err : ArithError}
    {f : SalFault} (hc : c = true ↔ inRange w n) (hv : inRange w n → val x = n) (hf : f = faultOf err) :
    (if c then .ok x else .error f : Except SalFault α).map val = lift (FixedInt.mkChecked w n err) := by
  subst hf; by_cases h : inRange w n <;> simp_all [FixedInt.mkChecked, lift, Except.map]

theorem div_bridge {α : Type} {w : IntWidth} {nz ok : Bool} {x : α} {val : α → Int} {bz : Prop} [Decidable bz]
    {q : Int} (hz : nz = true ↔ ¬bz) (hok : ¬bz → (ok = true ↔ inRange w q)) (hv : ¬bz → inRange w q → val x = q) :
    (if nz then (if ok then .ok x else .error .overflow) else .error .divZero : Except SalFault α).map val =
      lift (if bz then .error .divByZero else FixedInt.mkChecked w q .overflow) := by
  by_cases hb : bz
  · simp_all [lift, Except.map, faultOf]
  · by_cases h : inRange w q <;> simp_all [FixedInt.mkChecked, lift, Except.map, faultOf]

theorem rem_bridge {α : Type} {w : IntWidth} {nz ok : Bool} {x : α} {val : α → Int} {bz m : Prop} [Decidable bz]
    [Decidable m] {q : Int} (hz : nz = true ↔ ¬bz) (hok : ¬bz → (ok = true ↔ ¬m))
    (hv : ¬bz → ¬m → val x = q ∧ inRange w q) :
    (if nz then (if ok then .ok x else .error .overflow) else .error .divZero : Except SalFault α).map val =
      lift (if bz then .error .divByZero else if m then .error .overflow else FixedInt.mkChecked w q .overflow) := by
  by_cases hb : bz
  · simp_all [lift, Except.map, faultOf]
  · by_cases hm : m <;> simp_all [FixedInt.mkChecked, lift, Except.map, faultOf]

theorem tdivI8 (a b : Int8) (hm : ¬(a.toInt = -128 ∧ b.toInt = -1)) :
    a.toInt.tdiv b.toInt = (a / b).toInt := by
  by_cases ha : a = Int8.minValue
  · refine (Int8.toInt_div_of_ne_right a b fun hb => hm ⟨?_, ?_⟩).symm <;> simp [ha, hb]
  · exact (Int8.toInt_div_of_ne_left a b ha).symm
theorem tdivI16 (a b : Int16) (hm : ¬(a.toInt = -32768 ∧ b.toInt = -1)) :
    a.toInt.tdiv b.toInt = (a / b).toInt := by
  by_cases ha : a = Int16.minValue
  · refine (Int16.toInt_div_of_ne_right a b fun hb => hm ⟨?_, ?_⟩).symm <;> simp [ha, hb]
  · exact (Int16.toInt_div_of_ne_left a b ha).symm
theorem tdivI32 (a b : Int32) (hm : ¬(a.toInt = -2147483648 ∧ b.toInt = -1)) :
    a.toInt.tdiv b.toInt = (a / b).toInt := by
  by_cases ha : a = Int32.minValue
  · refine (Int32.toInt_div_of_ne_right a b fun hb => hm ⟨?_, ?_⟩).symm <;> simp [ha, hb]
  · exact (Int32.toInt_div_of_ne_left a b ha).symm
theorem tdivI64 (a b : Int64) (hm : ¬(a.toInt = -9223372036854775808 ∧ b.toInt = -1)) :
    a.toInt.tdiv b.toInt = (a / b).toInt := by
  by_cases ha : a = Int64.minValue
  · refine (Int64.toInt_div_of_ne_right a b fun hb => hm ⟨?_, ?_⟩).symm <;> simp [ha, hb]
  · exact (Int64.toInt_div_of_ne_left a b ha).symm

end SalRt.Bridge
