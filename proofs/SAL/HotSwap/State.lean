import Std

namespace SAL.HotSwap

abbrev SymId := Nat
abbrev Epoch := Nat
abbrev CodeId := Nat

/-- Already resolved boundary metadata supplied by SalStore v1. -/
structure Contract where
  signature : Nat
  abiLayoutHash : Nat
  effectBudget : Nat
  deriving DecidableEq, Repr

structure Entry where
  contract : Contract
  codeId : CodeId
  epoch : Epoch
  deriving DecidableEq, Repr

structure CodePage where
  epoch : Epoch
  symId : SymId
  contract : Contract
  deriving DecidableEq, Repr

structure ActiveCall where
  callId : Nat
  symId : SymId
  codeId : CodeId
  epoch : Epoch
  contract : Contract
  ownedMust : List Nat
  deriving DecidableEq, Repr

def Entry.page (entry : Entry) (symId : SymId) : CodePage :=
  ⟨entry.epoch, symId, entry.contract⟩

def ActiveCall.page (call : ActiveCall) : CodePage :=
  ⟨call.epoch, call.symId, call.contract⟩

structure SwapWork where
  pageAllocations : Nat := 0
  dispatchWrites : Nat := 0
  deriving DecidableEq, Repr

structure RuntimeState where
  dispatch : Std.TreeMap SymId Entry := {}
  codePages : Std.TreeMap CodeId CodePage := {}
  activeCalls : List ActiveCall := []
  epochPinCount : Epoch → Nat := fun _ => 0
  freedCodes : Std.TreeSet CodeId := {}
  nextEpoch : Epoch := 0
  mustStore : List Nat := []
  consumedMust : List Nat := []
  swapWork : SwapWork := {}
  deriving Inhabited

inductive SwapFault where
  | unknownSymbol | abiMismatch | codeUseAfterFree | prematureRetire
  | doubleFreeCode | oomCodeAlloc | unknownCall | leakedMustOnReturn | duplicateMust
  | codeIdInUse | unknownCode | duplicateCall | unknownMust
  deriving DecidableEq, Repr

def mustLedger (state : RuntimeState) : List Nat :=
  state.mustStore ++ state.activeCalls.flatMap ActiveCall.ownedMust ++ state.consumedMust

structure CodeSafe (state : RuntimeState) : Prop where
  dispatchLive : ∀ (symId : SymId) (entry : Entry), state.dispatch[symId]? = some entry →
    state.codePages[entry.codeId]? = some (entry.page symId)
  callsLive : ∀ call ∈ state.activeCalls, state.codePages[call.codeId]? = some call.page
  liveDisjointFreed : ∀ (codeId : CodeId) (page : CodePage), state.codePages[codeId]? = some page →
    codeId ∉ state.freedCodes

structure WellFormed (state : RuntimeState) : Prop where
  codeSafe : CodeSafe state
  pinsExact : ∀ epoch, state.epochPinCount epoch = (state.activeCalls.map ActiveCall.epoch).count epoch
  freshEpoch : ∀ (codeId : CodeId) (page : CodePage), state.codePages[codeId]? = some page → page.epoch < state.nextEpoch
  mustUnique : (mustLedger state).Nodup
  callIdsUnique : (state.activeCalls.map ActiveCall.callId).Nodup

end SAL.HotSwap
