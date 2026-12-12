import SAL.Extract.Rt.Core
/-!
# `SalRt` arrays, slices and loops

Part of the `sal emit lean` runtime prelude (see `SAL.Extract.Rt`). Arrays and slices are
`Array T` with `Int64` indices; every checked access traps `.bounds` out of range.
-/
set_option autoImplicit false

namespace SalRt

/-- Total element read (exact whenever `indexOk`). -/
def arrayGetD {α : Type} [Inhabited α] (a : Array α) (i : Int64) : α := a.getD i.toInt.toNat default

/-- Total element write (exact whenever `indexOk`). -/
def arraySetD {α : Type} (a : Array α) (i : Int64) (v : α) : Array α := a.setIfInBounds i.toInt.toNat v

/-- `a[i]`, `.bounds` unless `0 <= i < a.size`. -/
def arrayGet {α : Type} [Inhabited α] (a : Array α) (i : Int64) : Except SalFault α :=
  if indexOk a.size i.toInt then .ok (arrayGetD a i) else .error .bounds

/-- `a[i] := v`, `.bounds` unless `0 <= i < a.size`. -/
def arraySet {α : Type} (a : Array α) (i : Int64) (v : α) : Except SalFault (Array α) :=
  if indexOk a.size i.toInt then .ok (arraySetD a i v) else .error .bounds

/-- `sliceLength(s)`. -/
def sliceLen {α : Type} (s : Array α) : Int64 := Int64.ofNat s.size

/-- `sliceGet(s, i)`, `.bounds` unless `0 <= i < sliceLength(s)`. -/
def sliceGet {α : Type} [Inhabited α] (s : Array α) (i : Int64) : Except SalFault α := arrayGet s i

/-- `0 <= start <= stop <= sliceLength(s)`. -/
def subSliceOk {α : Type} (s : Array α) (start stop : Int64) : Bool :=
  decide (0 ≤ start.toInt ∧ start.toInt ≤ stop.toInt ∧ stop.toInt ≤ s.size)

/-- Total sub-slice (exact whenever `subSliceOk`). -/
def subSliceD {α : Type} (s : Array α) (start stop : Int64) : Array α :=
  s.extract start.toInt.toNat stop.toInt.toNat

/-- `subSlice(s, start, stop)`, `.bounds` unless `0 <= start <= stop <= sliceLength(s)`. -/
def subSlice {α : Type} (s : Array α) (start stop : Int64) : Except SalFault (Array α) :=
  if subSliceOk s start stop then .ok (subSliceD s start stop) else .error .bounds

/-- Number of iterations of `for i in lo..hi` (`0` when `hi <= lo`). -/
def tripCount (lo hi : Int) : Nat := (hi - lo).toNat

/-- Structural fold of `body` over `i = lo, lo + 1, ..` for `n` iterations, stopping at the
first fault. Recurses on the trip count `n`, so it is total (never `partial`). -/
def forRange {σ : Type} : Nat → Int → σ → (Int → σ → Except SalFault σ) → Except SalFault σ
  | 0, _, s, _ => .ok s
  | n + 1, i, s, body =>
    match body i s with
    | .error e => .error e
    | .ok s' => forRange n (i + 1) s' body

end SalRt
