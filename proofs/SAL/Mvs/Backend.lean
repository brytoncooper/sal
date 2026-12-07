import SAL.Mvs.Heap

namespace SAL.Mvs

structure Backend (H α : Type) where
  literal : H → Literal → H × α
  slot : SlotOp → H → Option α → Raises (Change H α)
  boolean : H → α → Raises Bool

def heapLiteral (h : Heap) : Literal → Heap × Ref
  | .scalar value => (h, .scalar value)
  | .buffer payload => (h.allocate (.buffer 0 payload), .buffer h.next)
  | .must payload => (h.allocate (.must payload), .must h.next)

def heapDrop (h : Heap) : Option Ref → Raises (Change Heap Ref)
  | none | some (.scalar _) => .ok ⟨h, [], []⟩
  | some (.buffer id) => return ⟨← h.releaseBuffer id, [], []⟩
  | some (.must _) => .error .unconsumedMust

def heapSlot (op : SlotOp) (h : Heap) (cell : Option Ref) : Raises (Change Heap Ref) :=
  match op, cell with
  | .drop, cell => heapDrop h cell
  | _, none => .error .movedSlot
  | .take, some value => do
    let _ ← h.observe value
    pure ⟨h, [none], [some value]⟩
  | .copy, some (.scalar value) => .ok ⟨h, [cell], [some (.scalar value)]⟩
  | .copy, some (.buffer id) => return ⟨← h.retain id, [cell], [cell]⟩
  | .copy, some (.must _) => .error .wrongType
  | .action .read, some value => do
    let _ ← h.observe value
    pure ⟨h, [cell], []⟩
  | .action (.edit payload), some (.buffer id) => do
    let (heap, target) ← h.edit id payload
    pure ⟨heap, [some (.buffer target)], []⟩
  | .action .take, some (.scalar _) => .ok ⟨h, [none], []⟩
  | .action .take, some (.buffer id) => return ⟨← h.releaseBuffer id, [none], []⟩
  | .action .take, some (.must id) => return ⟨← h.consume id, [none], []⟩
  | .action _, some _ => .error .wrongType

def heapBackend : Backend Heap Ref where
  literal := heapLiteral
  slot := heapSlot
  boolean h ref := do
    let .scalar (.bool flag) ← h.observe ref | throw .wrongType
    pure flag

/-- Deep values carry their payload directly. The heap parameter is unit. -/
def valueSlot (op : SlotOp) (_ : Unit) (cell : Option Value) :
    Raises (Change Unit Value) :=
  match op, cell with
  | .drop, some (.must _) => .error .unconsumedMust
  | .drop, _ => .ok ⟨(), [], []⟩
  | _, none => .error .movedSlot
  | .take, some value => .ok ⟨(), [none], [some value]⟩
  | .copy, some (.must _) => .error .wrongType
  | .copy, some value => .ok ⟨(), [cell], [some value]⟩
  | .action .read, some _ => .ok ⟨(), [cell], []⟩
  | .action (.edit payload), some (.buffer _) => .ok ⟨(), [some (.buffer payload)], []⟩
  | .action .take, some _ => .ok ⟨(), [none], []⟩
  | .action _, some _ => .error .wrongType

def valueBackend : Backend Unit Value where
  literal _ init := ((), init.value)
  slot := valueSlot
  boolean _ value := match value with
    | .scalar (.bool flag) => .ok flag
    | _ => .error .wrongType

end SAL.Mvs
