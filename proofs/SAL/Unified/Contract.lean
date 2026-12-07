import SAL.Sace.Model
import SAL.HotSwap.State

namespace SAL.Unified

/-- Division-free bijective pairing on `Nat`, used to hash SACE contracts into
    `HotSwap.Contract` fields without collisions. -/
def pair (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) + 2 * b

private theorem pair_lt_of_sum_lt {a₁ b₁ a₂ b₂ : Nat} (h : a₁ + b₁ < a₂ + b₂) :
    pair a₁ b₁ < pair a₂ b₂ := by
  unfold pair
  let s := a₁ + b₁
  have h1 : s + 1 ≤ a₂ + b₂ := h
  have h2 : s + 2 ≤ a₂ + b₂ + 1 := by omega
  have hMul : (s + 1) * (s + 2) ≤ (a₂ + b₂) * (a₂ + b₂ + 1) := Nat.mul_le_mul h1 h2
  have hExpand : s * (s + 1) + 2 * s + 2 = (s + 1) * (s + 2) := by
    rw [Nat.mul_add s s 1, Nat.mul_one, Nat.add_mul s 1 (s + 2), Nat.one_mul, Nat.mul_add s s 2]
    omega
  change s * (s + 1) + 2 * b₁ < (a₂ + b₂) * (a₂ + b₂ + 1) + 2 * b₂
  omega

theorem pair_injective {a₁ b₁ a₂ b₂ : Nat} (h : pair a₁ b₁ = pair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  by_cases hlt : a₁ + b₁ < a₂ + b₂
  · exact False.elim (Nat.ne_of_lt (pair_lt_of_sum_lt hlt) h)
  · by_cases hgt : a₂ + b₂ < a₁ + b₁
    · exact False.elim (Nat.ne_of_lt (pair_lt_of_sum_lt hgt) h.symm)
    · have hSum : a₁ + b₁ = a₂ + b₂ := by omega
      unfold pair at h
      rw [hSum] at h
      omega

def encodeNats : List Nat → Nat
  | [] => 0
  | x :: xs => pair x (encodeNats xs) + 1

theorem encodeNats_injective : ∀ {xs ys : List Nat}, encodeNats xs = encodeNats ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [encodeNats] at h
  | _ :: _, [], h => by simp [encodeNats] at h
  | x :: xs, y :: ys, h => by
      simp only [encodeNats, Nat.add_right_cancel_iff] at h
      obtain ⟨hx, hxs⟩ := pair_injective h
      rw [hx, encodeNats_injective hxs]

def encodeMode : Sace.Mode → Nat
  | .read => 0
  | .edit => 1
  | .take => 2

theorem encodeMode_injective {m₁ m₂ : Sace.Mode} (h : encodeMode m₁ = encodeMode m₂) :
    m₁ = m₂ := by
  cases m₁ <;> cases m₂ <;> simp [encodeMode] at h ⊢

def encodeParam (p : Sace.Param) : Nat :=
  pair p.type (encodeMode p.mode)

theorem encodeParam_injective {p₁ p₂ : Sace.Param} (h : encodeParam p₁ = encodeParam p₂) :
    p₁ = p₂ := by
  cases p₁; cases p₂
  simp only [encodeParam] at h
  obtain ⟨hTy, hMode⟩ := pair_injective h
  rw [hTy, encodeMode_injective hMode]

def encodeParams (ps : List Sace.Param) : Nat :=
  encodeNats (ps.map encodeParam)

theorem encodeParams_injective : ∀ {ps qs : List Sace.Param},
    encodeParams ps = encodeParams qs → ps = qs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [encodeParams, encodeNats] at h
  | _ :: _, [], h => by simp [encodeParams, encodeNats] at h
  | p :: ps, q :: qs, h => by
      have hList := encodeNats_injective h
      simp only [List.map_cons, List.cons.injEq] at hList
      have hTail : encodeParams ps = encodeParams qs := by simp [encodeParams, hList.2]
      rw [encodeParam_injective hList.1, encodeParams_injective hTail]

/-- Canonical injective bridge from SACE symbol contracts to HotSwap runtime contracts. -/
def runtimeContract (c : Sace.Contract) : HotSwap.Contract :=
  ⟨encodeParams c.params, c.result, encodeNats c.effects⟩

theorem runtimeContract_injective {c₁ c₂ : Sace.Contract}
    (h : runtimeContract c₁ = runtimeContract c₂) : c₁ = c₂ := by
  cases c₁; cases c₂
  simp only [runtimeContract, HotSwap.Contract.mk.injEq] at h
  rw [encodeParams_injective h.1, h.2.1, encodeNats_injective h.2.2]

theorem runtimeContract_ne_of_ne {c₁ c₂ : Sace.Contract} (h : c₁ ≠ c₂) :
    runtimeContract c₁ ≠ runtimeContract c₂ :=
  fun eq => h (runtimeContract_injective eq)

end SAL.Unified
