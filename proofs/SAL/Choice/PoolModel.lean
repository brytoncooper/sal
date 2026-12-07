import Std

namespace SAL.Choice

universe u

structure Slot (α : Type u) where
  generation : Nat
  occupant : Option α

structure Id (α : Type u) where
  index : Nat
  generation : Nat

structure Pool (α : Type u) where
  cap : Nat
  slots : List (Slot α)
  length_eq : slots.length = cap

inductive PoolFault where
  | outOfMemory | outOfBounds | staleHandle
  deriving DecidableEq

namespace Pool

def empty (cap : Nat) : Pool α :=
  ⟨cap, List.replicate cap ⟨0, none⟩, by simp⟩

def liveCount (pool : Pool α) : Nat :=
  pool.slots.countP (fun slot => slot.occupant.isSome)

def get (pool : Pool α) (id : Id α) : Except PoolFault α :=
  if id.index < pool.cap then
    match pool.slots[id.index]? with
    | some slot =>
        if slot.generation = id.generation then
          match slot.occupant with
          | some value => .ok value
          | none => .error .staleHandle
        else .error .staleHandle
    | none => .error .outOfBounds
  else .error .outOfBounds

def replace (pool : Pool α) (index : Nat) (slot : Slot α) : Pool α :=
  ⟨pool.cap, pool.slots.set index slot, by simpa using pool.length_eq⟩

def firstFree (pool : Pool α) : Option Nat :=
  pool.slots.findIdx? (fun slot => slot.occupant.isNone)

theorem firstFree_lt {pool : Pool α} {index : Nat} (found : pool.firstFree = some index) :
    index < pool.slots.length := by
  obtain ⟨bound, _, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  exact bound

def alloc (pool : Pool α) (value : α) : Except PoolFault (Pool α × Id α) :=
  match found : pool.firstFree with
  | none => .error .outOfMemory
  | some index =>
      let slot := pool.slots[index]'(firstFree_lt found)
      .ok (pool.replace index ⟨slot.generation, some value⟩, ⟨index, slot.generation⟩)

/-- Expose the state retained by a caller on allocation failure. -/
def allocState (pool : Pool α) (value : α) : Pool α × Except PoolFault (Id α) :=
  match pool.alloc value with
  | .error fault => (pool, .error fault)
  | .ok (next, id) => (next, .ok id)

def set (pool : Pool α) (id : Id α) (value : α) : Except PoolFault (Pool α) :=
  match pool.get id with
  | .error fault => .error fault
  | .ok _ => .ok (pool.replace id.index ⟨id.generation, some value⟩)

def free (pool : Pool α) (id : Id α) : Except PoolFault (Pool α) :=
  match pool.get id with
  | .error fault => .error fault
  | .ok _ => .ok (pool.replace id.index ⟨id.generation + 1, none⟩)

end Pool

/-- Successful mutations of a single pool. Reads and rejected operations leave it in place. -/
inductive PoolStep : Pool α → Pool α → Prop where
  | alloc : pool.alloc value = .ok (next, handle) → PoolStep pool next
  | set : pool.set handle value = .ok next → PoolStep pool next
  | free : pool.free handle = .ok next → PoolStep pool next

inductive PoolSteps : Pool α → Pool α → Prop where
  | refl : PoolSteps pool pool
  | tail : PoolSteps start pool → PoolStep pool next → PoolSteps start next

end SAL.Choice
