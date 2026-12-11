/-!
# Phase 1.0.1: `Secret<T>` scrub-on-drop and post-quantum `CryptoPolicy`

Dropping (or collectively reclaiming) a `Secret` block zeroes every byte before release, and
`PostQuantumStrict` never admits a classical-only `compat` suite. Mirrors
`models/sal_crypto_*.qnt`.
-/

namespace SAL.Phase1

structure Block where
  base : Nat
  len : Nat
  secret : Bool
  deriving DecidableEq, Repr

def Block.Covers (b : Block) (addr : Nat) : Prop := b.base ≤ addr ∧ addr < b.base + b.len

structure Heap where
  mem : Nat → UInt8
  live : List Block
  freed : List Block

/-- Drop zeroes a `Secret` block's bytes, then releases it. -/
def drop (h : Heap) (b : Block) : Heap where
  mem addr := if b.secret ∧ b.base ≤ addr ∧ addr < b.base + b.len then 0 else h.mem addr
  live := h.live.erase b
  freed := b :: h.freed

/-- Collective reclamation drops every block of a scope in sequence. -/
def reclaimAll (h : Heap) (bs : List Block) : Heap := bs.foldl drop h

/-- No live secret byte survives `drop`. -/
theorem secret_scrubbed_on_drop (h : Heap) {b : Block} (hs : b.secret = true) {addr : Nat}
    (hc : b.Covers addr) : (drop h b).mem addr = 0 := by
  simp [drop, hs, hc.1, hc.2]

/-- Dropping only ever writes zeros: non-secret bytes are untouched, zeros stay zero. -/
theorem drop_mem (h : Heap) (b : Block) (addr : Nat) :
    (drop h b).mem addr = 0 ∨ (drop h b).mem addr = h.mem addr := by
  simp only [drop]
  split
  · exact .inl rfl
  · exact .inr rfl

theorem reclaimAll_keeps_zero (h : Heap) (bs : List Block) {addr : Nat} (hz : h.mem addr = 0) :
    (reclaimAll h bs).mem addr = 0 := by
  induction bs generalizing h with
  | nil => exact hz
  | cons b bs ih =>
    apply ih
    rcases drop_mem h b addr with e | e <;> rw [e]
    exact hz

/-- Reclaiming a scope scrubs every byte of every `Secret` block it releases. -/
theorem secret_scrubbed_on_reclaim (h : Heap) {bs : List Block} {b : Block} (mem : b ∈ bs)
    (hs : b.secret = true) {addr : Nat} (hc : b.Covers addr) : (reclaimAll h bs).mem addr = 0 := by
  induction bs generalizing h with
  | nil => cases mem
  | cons x bs ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact reclaimAll_keeps_zero _ bs (secret_scrubbed_on_drop h hs hc)
    · exact ih (drop h x) mem

inductive Kem where
  | mlKem768 | x25519MlKem768 | x25519
  deriving DecidableEq, Repr

inductive SigAlg where
  | mlDsa65 | slhDsa | ed25519
  deriving DecidableEq, Repr

/-- `X25519MLKEM768` is hybrid and carries ML-KEM; bare `X25519` is classical-only. -/
def Kem.postQuantum (k : Kem) : Bool := k != .x25519

def SigAlg.postQuantum (s : SigAlg) : Bool := s != .ed25519

structure Suite where
  kem : Kem
  sig : SigAlg
  deriving DecidableEq, Repr

/-- A suite with any classical-only primitive is a `compat` suite. -/
def Suite.compat (s : Suite) : Bool := !s.kem.postQuantum || !s.sig.postQuantum

inductive CryptoPolicy where
  | postQuantumStrict | hybridPreferred
  deriving DecidableEq, Repr

def CryptoPolicy.admits : CryptoPolicy → Suite → Bool
  | .postQuantumStrict, s => !s.compat
  | .hybridPreferred, _ => true

/-- Negotiation: try post-quantum offers first, then (if the policy allows) compat ones. -/
def negotiate (p : CryptoPolicy) (offers : List Suite) : Option Suite :=
  (offers.filter (!·.compat) ++ offers.filter (·.compat)).find? p.admits

/-- Under `PostQuantumStrict`, no classical-only suite or `compat` primitive is admitted. -/
theorem strict_policy_non_downgrade {offers : List Suite} {s : Suite}
    (h : negotiate .postQuantumStrict offers = some s) :
    s.kem.postQuantum = true ∧ s.sig.postQuantum = true := by
  have := List.find?_some h
  simp [CryptoPolicy.admits, Suite.compat] at this
  exact this

/-- `HybridPreferred` still picks a post-quantum suite whenever the peer offers one. -/
theorem hybrid_prefers_post_quantum {offers : List Suite} {pq : Suite} (mem : pq ∈ offers)
    (hpq : pq.compat = false) : ∃ s, negotiate .hybridPreferred offers = some s ∧ s.compat = false := by
  have inFirst : pq ∈ offers.filter (!·.compat) := List.mem_filter.mpr ⟨mem, by simp [hpq]⟩
  cases hA : offers.filter (!·.compat) with
  | nil => rw [hA] at inFirst; cases inFirst
  | cons x xs =>
    have hx : x ∈ offers.filter (!·.compat) := hA ▸ List.mem_cons_self
    refine ⟨x, by simp [negotiate, hA, CryptoPolicy.admits], ?_⟩
    simpa using (List.mem_filter.mp hx).2

end SAL.Phase1
