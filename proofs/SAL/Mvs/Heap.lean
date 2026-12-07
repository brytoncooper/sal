import SAL.Mvs.Syntax

namespace SAL.Mvs

inductive Ref where
  | scalar (value : Scalar)
  | buffer (id : Nat)
  | must (id : Nat)
  deriving DecidableEq, Repr

/-- A buffer stores the number of owners in excess of its first reference.
    A must block always has one owner. -/
inductive Block where
  | buffer (extra : Nat) (payload : Payload)
  | must (payload : Payload)
  deriving DecidableEq, Repr

def Block.rc : Block → Nat
  | .buffer extra _ => extra + 1
  | .must _ => 1

structure Heap where
  next : Nat
  blocks : Std.ExtTreeMap Nat Block

def Heap.empty : Heap := ⟨0, ∅⟩

def Heap.put (h : Heap) (id : Nat) (block : Option Block) : Heap :=
  ⟨h.next, match block with
    | none => h.blocks.erase id
    | some value => h.blocks.insert id value⟩

def Heap.allocate (h : Heap) (block : Block) : Heap :=
  ⟨h.next + 1, h.blocks.insert h.next block⟩

def Heap.observe (h : Heap) : Ref → Raises Value
  | .scalar value => .ok (.scalar value)
  | .buffer id => match h.blocks[id]? with
    | none => .error .useAfterFree
    | some (.buffer _ payload) => .ok (.buffer payload)
    | some (.must _) => .error .wrongType
  | .must id => match h.blocks[id]? with
    | none => .error .useAfterFree
    | some (.must payload) => .ok (.must payload)
    | some (.buffer _ _) => .error .wrongType

def Heap.releaseBuffer (h : Heap) (id : Nat) : Raises Heap :=
  match h.blocks[id]? with
  | none => .error .doubleFree
  | some (.must _) => .error .wrongType
  | some (.buffer 0 _) => .ok (h.put id none)
  | some (.buffer (extra + 1) payload) => .ok (h.put id (some (.buffer extra payload)))

def Heap.consume (h : Heap) (id : Nat) : Raises Heap :=
  match h.blocks[id]? with
  | none => .error .doubleFree
  | some (.must _) => .ok (h.put id none)
  | some (.buffer _ _) => .error .wrongType

def Heap.retain (h : Heap) (id : Nat) : Raises Heap :=
  match h.blocks[id]? with
  | none => .error .useAfterFree
  | some (.must _) => .error .wrongType
  | some (.buffer extra payload) => .ok (h.put id (some (.buffer (extra + 1) payload)))

/-- The physical mutable borrow begins after isolation. -/
def Heap.isolate (h : Heap) (id : Nat) : Raises (Heap × Nat) :=
  match h.blocks[id]? with
  | none => .error .useAfterFree
  | some (.must _) => .error .wrongType
  | some (.buffer 0 _) => .ok (h, id)
  | some (.buffer (extra + 1) payload) =>
    .ok ((h.put id (some (.buffer extra payload))).allocate (.buffer 0 payload), h.next)

def Heap.edit (h : Heap) (id : Nat) (payload : Payload) : Raises (Heap × Nat) := do
  let (isolated, target) ← h.isolate id
  pure (isolated.put target (some (.buffer 0 payload)), target)

def Heap.finish (h : Heap) : Raises Unit :=
  if h.blocks.isEmpty then .ok () else .error .leakedAllocation

end SAL.Mvs
