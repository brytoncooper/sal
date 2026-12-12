import SAL.Extract.Rt.Core
import SAL.Extract.Rt.Seq
/-!
# `SalRt` signed integers

Part of the `sal emit lean` runtime prelude (see `SAL.Extract.Rt`). Per width: the exact value
(`val`), range test, the `Bool` check predicates of `FIR` (`addOk`, `divOk`, ...), total rotates and `popCount`,
and the checked operations (the check, then the total Lean operation; Lean's `IntN` `/` and
`%` truncate toward zero like SAL). Shifts and rotates trap unless `0 <= count < width`.
-/
set_option autoImplicit false

namespace SalRt

-- ── Int8 ──
def valI8 (a : Int8) : Int := a.toInt
def inRangeI8 (x : Int) : Bool := decide ((-128) ≤ x ∧ x ≤ 127)
def addOkI8 (a b : Int8) : Bool := inRangeI8 (valI8 a + valI8 b)
def subOkI8 (a b : Int8) : Bool := inRangeI8 (valI8 a - valI8 b)
def mulOkI8 (a b : Int8) : Bool := inRangeI8 (valI8 a * valI8 b)
def negOkI8 (a : Int8) : Bool := inRangeI8 (-valI8 a)
def nonZeroI8 (b : Int8) : Bool := decide (b ≠ 0)
def divOkI8 (a b : Int8) : Bool := !(decide (valI8 a = (-128)) && decide (valI8 b = -1))
def rotlI8 (a : Int8) (count : Nat) : Int8 := Int8.ofBitVec (a.toBitVec.rotateLeft count)
def rotrI8 (a : Int8) (count : Nat) : Int8 := Int8.ofBitVec (a.toBitVec.rotateRight count)
def popcntI8 (a : Int8) : Int64 := Int64.ofNat (popcntNat 8 a.toBitVec.toNat)
def addI8 (a b : Int8) : Except SalFault Int8 := if addOkI8 a b then .ok (a + b) else .error .overflow
def subI8 (a b : Int8) : Except SalFault Int8 := if subOkI8 a b then .ok (a - b) else .error .overflow
def mulI8 (a b : Int8) : Except SalFault Int8 := if mulOkI8 a b then .ok (a * b) else .error .overflow
def negI8 (a : Int8) : Except SalFault Int8 := if negOkI8 a then .ok (-a) else .error .overflow
def divI8 (a b : Int8) : Except SalFault Int8 := if nonZeroI8 b then (if divOkI8 a b then .ok (a / b) else .error .overflow) else .error .divZero
def remI8 (a b : Int8) : Except SalFault Int8 := if nonZeroI8 b then (if divOkI8 a b then .ok (a % b) else .error .overflow) else .error .divZero
def shlI8 (a : Int8) (count : Int) : Except SalFault Int8 := if countOk 8 count then .ok (a <<< Int8.ofNat count.toNat) else .error .overflow
def shrI8 (a : Int8) (count : Int) : Except SalFault Int8 := if countOk 8 count then .ok (a >>> Int8.ofNat count.toNat) else .error .overflow
def rotlCheckedI8 (a : Int8) (count : Int) : Except SalFault Int8 := if countOk 8 count then .ok (rotlI8 a count.toNat) else .error .overflow
def rotrCheckedI8 (a : Int8) (count : Int) : Except SalFault Int8 := if countOk 8 count then .ok (rotrI8 a count.toNat) else .error .overflow

-- ── Int16 ──
def valI16 (a : Int16) : Int := a.toInt
def inRangeI16 (x : Int) : Bool := decide ((-32768) ≤ x ∧ x ≤ 32767)
def addOkI16 (a b : Int16) : Bool := inRangeI16 (valI16 a + valI16 b)
def subOkI16 (a b : Int16) : Bool := inRangeI16 (valI16 a - valI16 b)
def mulOkI16 (a b : Int16) : Bool := inRangeI16 (valI16 a * valI16 b)
def negOkI16 (a : Int16) : Bool := inRangeI16 (-valI16 a)
def nonZeroI16 (b : Int16) : Bool := decide (b ≠ 0)
def divOkI16 (a b : Int16) : Bool := !(decide (valI16 a = (-32768)) && decide (valI16 b = -1))
def rotlI16 (a : Int16) (count : Nat) : Int16 := Int16.ofBitVec (a.toBitVec.rotateLeft count)
def rotrI16 (a : Int16) (count : Nat) : Int16 := Int16.ofBitVec (a.toBitVec.rotateRight count)
def popcntI16 (a : Int16) : Int64 := Int64.ofNat (popcntNat 16 a.toBitVec.toNat)
def addI16 (a b : Int16) : Except SalFault Int16 := if addOkI16 a b then .ok (a + b) else .error .overflow
def subI16 (a b : Int16) : Except SalFault Int16 := if subOkI16 a b then .ok (a - b) else .error .overflow
def mulI16 (a b : Int16) : Except SalFault Int16 := if mulOkI16 a b then .ok (a * b) else .error .overflow
def negI16 (a : Int16) : Except SalFault Int16 := if negOkI16 a then .ok (-a) else .error .overflow
def divI16 (a b : Int16) : Except SalFault Int16 := if nonZeroI16 b then (if divOkI16 a b then .ok (a / b) else .error .overflow) else .error .divZero
def remI16 (a b : Int16) : Except SalFault Int16 := if nonZeroI16 b then (if divOkI16 a b then .ok (a % b) else .error .overflow) else .error .divZero
def shlI16 (a : Int16) (count : Int) : Except SalFault Int16 := if countOk 16 count then .ok (a <<< Int16.ofNat count.toNat) else .error .overflow
def shrI16 (a : Int16) (count : Int) : Except SalFault Int16 := if countOk 16 count then .ok (a >>> Int16.ofNat count.toNat) else .error .overflow
def rotlCheckedI16 (a : Int16) (count : Int) : Except SalFault Int16 := if countOk 16 count then .ok (rotlI16 a count.toNat) else .error .overflow
def rotrCheckedI16 (a : Int16) (count : Int) : Except SalFault Int16 := if countOk 16 count then .ok (rotrI16 a count.toNat) else .error .overflow

-- ── Int32 ──
def valI32 (a : Int32) : Int := a.toInt
def inRangeI32 (x : Int) : Bool := decide ((-2147483648) ≤ x ∧ x ≤ 2147483647)
def addOkI32 (a b : Int32) : Bool := inRangeI32 (valI32 a + valI32 b)
def subOkI32 (a b : Int32) : Bool := inRangeI32 (valI32 a - valI32 b)
def mulOkI32 (a b : Int32) : Bool := inRangeI32 (valI32 a * valI32 b)
def negOkI32 (a : Int32) : Bool := inRangeI32 (-valI32 a)
def nonZeroI32 (b : Int32) : Bool := decide (b ≠ 0)
def divOkI32 (a b : Int32) : Bool := !(decide (valI32 a = (-2147483648)) && decide (valI32 b = -1))
def rotlI32 (a : Int32) (count : Nat) : Int32 := Int32.ofBitVec (a.toBitVec.rotateLeft count)
def rotrI32 (a : Int32) (count : Nat) : Int32 := Int32.ofBitVec (a.toBitVec.rotateRight count)
def popcntI32 (a : Int32) : Int64 := Int64.ofNat (popcntNat 32 a.toBitVec.toNat)
def addI32 (a b : Int32) : Except SalFault Int32 := if addOkI32 a b then .ok (a + b) else .error .overflow
def subI32 (a b : Int32) : Except SalFault Int32 := if subOkI32 a b then .ok (a - b) else .error .overflow
def mulI32 (a b : Int32) : Except SalFault Int32 := if mulOkI32 a b then .ok (a * b) else .error .overflow
def negI32 (a : Int32) : Except SalFault Int32 := if negOkI32 a then .ok (-a) else .error .overflow
def divI32 (a b : Int32) : Except SalFault Int32 := if nonZeroI32 b then (if divOkI32 a b then .ok (a / b) else .error .overflow) else .error .divZero
def remI32 (a b : Int32) : Except SalFault Int32 := if nonZeroI32 b then (if divOkI32 a b then .ok (a % b) else .error .overflow) else .error .divZero
def shlI32 (a : Int32) (count : Int) : Except SalFault Int32 := if countOk 32 count then .ok (a <<< Int32.ofNat count.toNat) else .error .overflow
def shrI32 (a : Int32) (count : Int) : Except SalFault Int32 := if countOk 32 count then .ok (a >>> Int32.ofNat count.toNat) else .error .overflow
def rotlCheckedI32 (a : Int32) (count : Int) : Except SalFault Int32 := if countOk 32 count then .ok (rotlI32 a count.toNat) else .error .overflow
def rotrCheckedI32 (a : Int32) (count : Int) : Except SalFault Int32 := if countOk 32 count then .ok (rotrI32 a count.toNat) else .error .overflow

-- ── Int64 ──
def valI64 (a : Int64) : Int := a.toInt
def inRangeI64 (x : Int) : Bool := decide ((-9223372036854775808) ≤ x ∧ x ≤ 9223372036854775807)
def addOkI64 (a b : Int64) : Bool := inRangeI64 (valI64 a + valI64 b)
def subOkI64 (a b : Int64) : Bool := inRangeI64 (valI64 a - valI64 b)
def mulOkI64 (a b : Int64) : Bool := inRangeI64 (valI64 a * valI64 b)
def negOkI64 (a : Int64) : Bool := inRangeI64 (-valI64 a)
def nonZeroI64 (b : Int64) : Bool := decide (b ≠ 0)
def divOkI64 (a b : Int64) : Bool := !(decide (valI64 a = (-9223372036854775808)) && decide (valI64 b = -1))
def rotlI64 (a : Int64) (count : Nat) : Int64 := Int64.ofBitVec (a.toBitVec.rotateLeft count)
def rotrI64 (a : Int64) (count : Nat) : Int64 := Int64.ofBitVec (a.toBitVec.rotateRight count)
def popcntI64 (a : Int64) : Int64 := Int64.ofNat (popcntNat 64 a.toBitVec.toNat)
def addI64 (a b : Int64) : Except SalFault Int64 := if addOkI64 a b then .ok (a + b) else .error .overflow
def subI64 (a b : Int64) : Except SalFault Int64 := if subOkI64 a b then .ok (a - b) else .error .overflow
def mulI64 (a b : Int64) : Except SalFault Int64 := if mulOkI64 a b then .ok (a * b) else .error .overflow
def negI64 (a : Int64) : Except SalFault Int64 := if negOkI64 a then .ok (-a) else .error .overflow
def divI64 (a b : Int64) : Except SalFault Int64 := if nonZeroI64 b then (if divOkI64 a b then .ok (a / b) else .error .overflow) else .error .divZero
def remI64 (a b : Int64) : Except SalFault Int64 := if nonZeroI64 b then (if divOkI64 a b then .ok (a % b) else .error .overflow) else .error .divZero
def shlI64 (a : Int64) (count : Int) : Except SalFault Int64 := if countOk 64 count then .ok (a <<< Int64.ofNat count.toNat) else .error .overflow
def shrI64 (a : Int64) (count : Int) : Except SalFault Int64 := if countOk 64 count then .ok (a >>> Int64.ofNat count.toNat) else .error .overflow
def rotlCheckedI64 (a : Int64) (count : Int) : Except SalFault Int64 := if countOk 64 count then .ok (rotlI64 a count.toNat) else .error .overflow
def rotrCheckedI64 (a : Int64) (count : Int) : Except SalFault Int64 := if countOk 64 count then .ok (rotrI64 a count.toNat) else .error .overflow
/-- A checked read of a `[v; n]` repeat literal (`Array.replicate`) is `v` (`simp` uses it under the
`indexOk` guard every `arrayGet` carries, so long repeats never unfold element by element). -/
@[simp] theorem arrayGetD_replicate {α : Type} [Inhabited α] {n : Nat} {i : Int64} (v : α)
    (h : indexOk n (valI64 i) = true) : arrayGetD (Array.replicate n v) i = v := by
  have hr : 0 ≤ i.toInt ∧ i.toInt < n := of_decide_eq_true h
  have hn : i.toInt.toNat < (Array.replicate n v).size := by simp only [Array.size_replicate]; omega
  unfold arrayGetD; rw [Array.getD, dite_eq_left_of_eq_true (eq_true hn)]; exact Array.getElem_replicate ..
end SalRt
