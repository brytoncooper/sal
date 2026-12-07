import SAL.Mvs.Eval

namespace SAL.Mvs

/-- Proof-only pairing of heap references and their mathematical values. -/
inductive Cell where
  | moved
  | scalar (value : Scalar)
  | buffer (id : Nat) (payload : Payload)
  | must (id : Nat) (payload : Payload)

def Cell.ref : Cell → Option Ref
  | .moved => none
  | .scalar value => some (.scalar value)
  | .buffer id _ => some (.buffer id)
  | .must id _ => some (.must id)

def Cell.value : Cell → Option Value
  | .moved => none
  | .scalar value => some (.scalar value)
  | .buffer _ payload => some (.buffer payload)
  | .must _ payload => some (.must payload)

def Cell.claim (key : Nat) : Cell → Option Value
  | .buffer id payload => if id = key then some (.buffer payload) else none
  | .must id payload => if id = key then some (.must payload) else none
  | _ => none

def claims (key : Nat) (slots : List Cell) : List Value :=
  slots.filterMap (Cell.claim key)

def Block.claims : Block → List Value
  | .buffer extra payload => List.replicate (extra + 1) (.buffer payload)
  | .must payload => [.must payload]

def blockClaims (block : Option Block) : List Value :=
  (block.map Block.claims).getD []

structure Accounts (heap : Heap) (slots : List Cell) : Prop where
  exactClaims : ∀ key, claims key slots = blockClaims heap.blocks[key]?
  fresh : ∀ key, heap.next ≤ key → heap.blocks[key]? = none

@[simp] theorem claims_cons (key : Nat) (cell : Cell) (slots : List Cell) :
    claims key (cell :: slots) = (cell.claim key).toList ++ claims key slots := by
  cases h : cell.claim key <;> simp [claims, h]

theorem Accounts.perm (h : Accounts heap slots) (p : slots.Perm other) :
    Accounts heap other := by
  refine ⟨fun key => ?_, h.fresh⟩
  have hp := (p.filterMap (Cell.claim key)).symm
  change (claims key other).Perm (claims key slots) at hp
  rw [h.exactClaims key] at hp
  cases hb : heap.blocks[key]? with
  | none => simpa [hb, blockClaims] using hp
  | some b => cases b <;> simpa [hb, blockClaims, Block.claims] using hp

@[simp] theorem Heap.get_put (h : Heap) (id key : Nat) (block : Option Block) :
    (h.put id block).blocks[key]? = if id = key then block else h.blocks[key]? := by
  cases block <;>
    simp [Heap.put, Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert]

@[simp] theorem Heap.get_allocate (h : Heap) (block : Block) (key : Nat) :
    (h.allocate block).blocks[key]? = if h.next = key then some block else h.blocks[key]? := by
  simp [Heap.allocate, Std.ExtTreeMap.getElem?_insert]

theorem Accounts.put {id : Nat} (h : Accounts heap slots) (live : id < heap.next)
    (atId : claims id result = blockClaims block)
    (other : ∀ key, id ≠ key → claims key result = claims key slots) :
    Accounts (heap.put id block) result := by
  refine ⟨fun key => ?_, fun key bound => ?_⟩
  · by_cases e : id = key
    · subst key
      simpa using atId
    · simp [e, other key e, h.exactClaims key]
  · change heap.next ≤ key at bound
    have e : id ≠ key := by omega
    simp [e, h.fresh key bound]

theorem Accounts.allocate (h : Accounts heap slots)
    (atId : claims heap.next result = block.claims)
    (other : ∀ key, heap.next ≠ key → claims key result = claims key slots) :
    Accounts (heap.allocate block) result := by
  refine ⟨fun key => ?_, fun key bound => ?_⟩
  · by_cases e : heap.next = key
    · subst key
      simpa [blockClaims] using atId
    · simp [e, other key e, h.exactClaims key]
  · change heap.next + 1 ≤ key at bound
    have e : heap.next ≠ key := by omega
    have le : heap.next ≤ key := by omega
    simp [e, h.fresh key le]

theorem Accounts.empty : Accounts Heap.empty [] := by
  constructor <;> simp [claims, blockClaims, Heap.empty]

end SAL.Mvs
