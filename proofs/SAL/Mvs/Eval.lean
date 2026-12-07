import SAL.Mvs.Backend

namespace SAL.Mvs

def Backend.at (backend : Backend H α) (op : SlotOp) (root : Nat)
    (state : H × Store α) : Raises (H × Store α) :=
  atRoot state.1 state.2 root (backend.slot op)

def Backend.init (backend : Backend H α) (initial : Init)
    (state : H × Store α) : Raises (H × Store α) :=
  match initial with
  | .literal value =>
    let (heap, cell) := backend.literal state.1 value
    .ok (heap, some cell :: state.2)
  | .copy root => backend.at .copy root state
  | .take root => backend.at .take root state

def Backend.applyArgs (backend : Backend H α) :
    List Arg → H × Store α → Raises (H × Store α)
  | [], state => .ok state
  | arg :: rest, state => do
    let updated ← backend.at (.action arg.action) arg.root state
    backend.applyArgs rest updated

def Backend.args (backend : Backend H α) (args : List Arg)
    (state : H × Store α) : Raises (H × Store α) := do
  if !exclusive args then throw .aliasViolation
  backend.applyArgs args state

def Backend.condition (backend : Backend H α) (root : Nat)
    (state : H × Store α) : Raises Bool :=
  match state.2[root]? with
  | none => .error .unknownSlot
  | some none => .error .movedSlot
  | some (some cell) => backend.boolean state.1 cell

structure Outcome (H α : Type) where
  returned : Bool
  state : H × Store α

def cleanupRoot (returned : Bool) : Nat := if returned then 1 else 0

/-- On return, the transferred value is the new first slot. Unwind past
    that slot so each lexical frame drops its own local. -/
def Backend.eval (backend : Backend H α) (program : Program)
    (state : H × Store α) : Raises (Outcome H α) := do
  match program with
  | .done => pure ⟨false, state⟩
  | .bind initial body =>
    let entered ← backend.init initial state
    let result ← backend.eval body entered
    let exited ← backend.at .drop (cleanupRoot result.returned) result.state
    pure ⟨result.returned, exited⟩
  | .call args next =>
    let updated ← backend.args args state
    backend.eval next updated
  | .branch root yes no =>
    if ← backend.condition root state then backend.eval yes state else backend.eval no state
  | .ret root =>
    let moved ← backend.at .take root state
    pure ⟨true, moved⟩

def evalHeap := heapBackend.eval
def evalValue (program : Program) (store : Store Value) := valueBackend.eval program ((), store)

def evalClosedHeap (program : Program) (heap : Heap := .empty) :
    Raises (Outcome Heap Ref) := do
  let outcome ← evalHeap program (heap, [])
  outcome.state.1.finish
  pure outcome

end SAL.Mvs
