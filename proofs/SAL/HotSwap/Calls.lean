import SAL.HotSwap.State

namespace SAL.HotSwap

/-- The live-page check also applies to direct, untyped execution by code ID. -/
def executeCode (state : RuntimeState) (codeId : CodeId) : Except SwapFault CodePage :=
  if codeId ∈ state.freedCodes then .error .codeUseAfterFree
  else match state.codePages[codeId]? with
    | none => .error .codeUseAfterFree
    | some page => .ok page

def enterCall (state : RuntimeState) (symId : SymId) (callId : Nat) (mustIds : List Nat) :
    Except SwapFault RuntimeState :=
  match state.dispatch[symId]? with
  | none => .error .unknownSymbol
  | some entry =>
    match executeCode state entry.codeId with
    | .error fault => .error fault
    | .ok _ =>
      let remaining := state.mustStore.filter (fun id => !mustIds.contains id)
      if state.activeCalls.any (fun call => call.callId == callId) then .error .duplicateCall
      else if ¬ mustIds.Nodup then .error .duplicateMust
      else if (mustIds ++ remaining).isPerm state.mustStore then
        let call : ActiveCall := ⟨callId, symId, entry.codeId, entry.epoch, entry.contract, mustIds⟩
        .ok { state with
          activeCalls := call :: state.activeCalls
          epochPinCount := fun epoch =>
            state.epochPinCount epoch + if entry.epoch = epoch then 1 else 0
          mustStore := remaining }
      else .error .unknownMust

def finishCallReturning (state : RuntimeState) (callId : Nat)
    (consumedMustIds returnedMustIds : List Nat) : Except SwapFault RuntimeState :=
  match state.activeCalls.find? (fun call => call.callId == callId) with
  | none => .error .unknownCall
  | some call =>
    let accounted := consumedMustIds ++ returnedMustIds
    if ¬ accounted.Nodup then .error .duplicateMust
    else if accounted.isPerm call.ownedMust then
      .ok { state with
        activeCalls := state.activeCalls.erase call
        epochPinCount := fun epoch =>
          state.epochPinCount epoch - if call.epoch = epoch then 1 else 0
        mustStore := returnedMustIds ++ state.mustStore
        consumedMust := consumedMustIds ++ state.consumedMust }
    else .error .leakedMustOnReturn

def finishCall (state : RuntimeState) (callId : Nat) (consumedMustIds : List Nat) :
    Except SwapFault RuntimeState :=
  finishCallReturning state callId consumedMustIds []

end SAL.HotSwap
