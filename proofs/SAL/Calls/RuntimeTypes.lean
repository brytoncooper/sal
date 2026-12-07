import SAL.Calls.System
import SAL.Runtime

namespace SAL.Calls

/-- Runtime faults for `evalCall`; `.outOfFuel` is cleanly separated from safety faults. -/
inductive CallFault where
  | outOfFuel | movedParam | wrongType | wrongUnit | effectDenied (eff : Effect)
  | secretAtSink | unknownSymbol | unknownCode | freedCode
  | swapFault (fault : HotSwap.SwapFault) | unknownResource | doubleConsume | unconsumed
  deriving DecidableEq, Repr

structure CallResult where
  value : Value
  argAfter : Option Value
  ledger : Ledger
  audit : List Observation := []
  runtime : HotSwap.RuntimeState

def CallResult.trace (res : CallResult) : List Event :=
  res.audit.map Observation.event

def CallResult.prepend (prefixAudit : List Observation) (res : CallResult) : CallResult :=
  { res with audit := prefixAudit ++ res.audit }

/-- Deterministic fresh call ID strictly above every active call ID in `calls`. -/
def freshCallId (calls : List HotSwap.ActiveCall) : Nat :=
  calls.foldl (fun acc c => max acc (c.callId + 1)) 0

/-- Linear `must` resource IDs carried by a runtime `Value` (at most one). -/
def _root_.SAL.Value.mustIds : Value → List Nat
  | .resource _ id => [id]
  | .secret inner => inner.mustIds
  | _ => []

/-- All `must` resource IDs currently owned by active call frames in `rt`. -/
def activeOwnedMust (rt : HotSwap.RuntimeState) : List Nat :=
  rt.activeCalls.flatMap HotSwap.ActiveCall.ownedMust

def allocMustInRuntime (rt : HotSwap.RuntimeState) (tid : Nat) : HotSwap.RuntimeState :=
  { rt with mustStore := tid :: rt.mustStore }

def consumeMustInRuntime (rt : HotSwap.RuntimeState) (tid : Nat) : HotSwap.RuntimeState :=
  if rt.mustStore.contains tid then
    { rt with
      mustStore := rt.mustStore.filter (fun id => id != tid)
      consumedMust := tid :: rt.consumedMust }
  else rt

/-- IDs transferred into a `.callSym` frame: any `must` ID not already checked out to an
    enclosing active call, plus any spent ID so `HotSwap.enterCall` rejects reuse. -/
def callTransferMust (rt : HotSwap.RuntimeState) (ledger : Ledger) (val : Value) : List Nat :=
  val.mustIds.filter (fun id => !(activeOwnedMust rt).contains id || ledger.spent.contains id)

def readCallNumber (kind : NumberKind) : Value → Except CallFault Int64
  | .number actual val => if kind = actual then .ok val else .error .wrongUnit
  | _ => .error .wrongType

def mapLedgerFault : Except Fault Ledger → Except CallFault Ledger
  | .ok l => .ok l
  | .error .unknownResource => .error .unknownResource
  | .error .doubleConsume => .error .doubleConsume
  | .error _ => .error .wrongType

def checkParamReturned : Option Value → Except CallFault Unit
  | none => .ok ()
  | some v => if v.type.copyable then .ok () else .error .unconsumed

def mapSwapFault : Except HotSwap.SwapFault α → Except CallFault α
  | .ok x => .ok x
  | .error f => .error (.swapFault f)

def resolveDispatched (sys : CallSystem) (rt : HotSwap.RuntimeState) (symId : Sace.SymId) :
    Except CallFault (HotSwap.Entry × CallArtifact) := do
  let entry ← match rt.dispatch[symId]? with
    | none => .error .unknownSymbol
    | some e => .ok e
  let _ ← match HotSwap.executeCode rt entry.codeId with
    | .error _ => .error .freedCode
    | .ok p => .ok p
  let art ← match sys.codeStore[entry.codeId]? with
    | none => .error .unknownCode
    | some a => .ok a
  .ok (entry, art)

/-- Structural fields of `HotSwap.RuntimeState` preserved across `evalCall`/`evalSymbol`. -/
structure RuntimeFrameEq (before after : HotSwap.RuntimeState) : Prop where
  dispatch : after.dispatch = before.dispatch
  codePages : after.codePages = before.codePages
  activeCalls : after.activeCalls = before.activeCalls
  epochPinCount : after.epochPinCount = before.epochPinCount
  freedCodes : after.freedCodes = before.freedCodes
  nextEpoch : after.nextEpoch = before.nextEpoch
  swapWork : after.swapWork = before.swapWork

/-- Full synchronization between `HotSwap.RuntimeState` ownership accounting and `SAL.Ledger`. -/
structure LedgerSynced (rt : HotSwap.RuntimeState) (ledger : Ledger) : Prop where
  ledgerCount : ∀ id, (HotSwap.mustLedger rt).count id = if id < ledger.next then 1 else 0
  consumedEq : ∀ id, id ∈ rt.consumedMust ↔ id ∈ ledger.spent

/-- Mid-call synchronization invariant maintained at every `evalCall` step; upgrades to
    `LedgerSynced` whenever active call frames hold no spent IDs. -/
structure CallLedgerSync (rt : HotSwap.RuntimeState) (ledger : Ledger) : Prop where
  ledgerCount : ∀ id, (HotSwap.mustLedger rt).count id = if id < ledger.next then 1 else 0
  consumedSub : ∀ id, id ∈ rt.consumedMust → id ∈ ledger.spent
  spentNotStored : ∀ id, id ∈ ledger.spent → id ∉ rt.mustStore

end SAL.Calls
