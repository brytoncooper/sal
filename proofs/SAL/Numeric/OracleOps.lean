import SAL.Numeric.IntProofs
import SAL.Numeric.DecimalOps

namespace SAL.Numeric

def checkedNeg (a : FixedInt .i64) : Except ArithError (FixedInt .i64) :=
  FixedInt.mkChecked .i64 (-a.val) .overflow

theorem checkedNeg_iff (a r : FixedInt .i64) :
    checkedNeg a = .ok r ↔ inRange .i64 (-a.val) ∧ r.val = -a.val := mkChecked_iff

/-- Validate a scaled input without normalizing its stored scale. -/
def decFromScaled (m : Int) (s : Nat) : Except ArithError Decimal :=
  if s > decMaxScale then .error .scaleOverflow
  else if inDecRangeBool m then .ok ⟨m, s⟩
  else .error .overflow

theorem decFromScaled_iff (m : Int) (s : Nat) (d : Decimal) :
    decFromScaled m s = .ok d ↔ (⟨m, s⟩ : Decimal).Valid ∧ d = ⟨m, s⟩ := by
  simp only [decFromScaled]
  by_cases hs : s > decMaxScale
  · simp [hs, Decimal.Valid, Nat.not_le_of_gt hs]
  · by_cases hm : inDecRange m
    · simp [hs, hm, inDecRangeBool, Decimal.Valid, Nat.le_of_not_gt hs, eq_comm]
    · simp [hs, hm, inDecRangeBool, Decimal.Valid]

def decTruncI64 (d : Decimal) : Except ArithError (FixedInt .i64) :=
  FixedInt.ofInt .i64 (Int.tdiv d.mantissa (10 ^ d.scale))

theorem decTruncI64_iff (d : Decimal) (r : FixedInt .i64) :
    decTruncI64 d = .ok r ↔ inRange .i64 (Int.tdiv d.mantissa (10 ^ d.scale)) ∧
      r.val = Int.tdiv d.mantissa (10 ^ d.scale) := mkChecked_iff

def compareFixed {w : IntWidth} (a b : FixedInt w) : Ordering :=
  compare a.val b.val

theorem compareFixed_spec {w : IntWidth} (a b : FixedInt w) :
    (compareFixed a b = .eq ↔ a.val = b.val) ∧
    (compareFixed a b = .lt ↔ a.val < b.val) ∧
    (compareFixed a b = .gt ↔ b.val < a.val) :=
  ⟨Int.compare_eq_eq, Int.compare_eq_lt, Int.compare_eq_gt⟩

end SAL.Numeric
