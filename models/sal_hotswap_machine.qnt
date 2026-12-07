module sal_hotswap_machine {
  import sal_hotswap_types.* from "./sal_hotswap_types"

  var store: Store
  var before: Store
  var outcome: Outcome

  action init = all { store' = initialStore, before' = initialStore, outcome' = Ok }

  action recordSwapState(nextState: Store, result: Outcome): bool =
    all { store' = nextState, before' = store, outcome' = result }

  action enterCall(sym: int): bool = {
    val entry = store.dispatch.get(sym)
    val callId = store.nextCallId
    recordSwapState({
      ...store,
      epochPins: store.epochPins.setBy(entry.epoch, n => n + 1),
      activeCalls: store.activeCalls.put(callId, { sym: sym, codeId: entry.codeId, epoch: entry.epoch, mustId: callId }),
      liveMusts: store.liveMusts.union(Set(callId)),
      nextCallId: callId + 1,
    }, Ok)
  }

  action finishCall(callId: int, skipPinDecBug: bool): bool = {
    val call = store.activeCalls.get(callId)
    val remaining = store.activeCalls.keys().exclude(Set(callId))
    recordSwapState({
      ...store,
      epochPins: if (skipPinDecBug) store.epochPins else store.epochPins.setBy(call.epoch, n => n - 1),
      activeCalls: remaining.mapBy(id => store.activeCalls.get(id)),
      liveMusts: store.liveMusts.exclude(Set(call.mustId)),
      spentMusts: store.spentMusts.union(Set(call.mustId)),
    }, Ok)
  }

  action stageSwap(sym: int, abiHash: int): bool =
    if (store.staged != None) all { false, recordSwapState(store, Ok) }
    else if (store.liveCodes.keys().size() >= store.codeCap) recordSwapState(store, OutOfMemory)
    else {
      val codeId = store.nextCodeId
      val epoch = store.nextEpoch
      recordSwapState({
        ...store,
        liveCodes: store.liveCodes.put(codeId, { sym: sym, abiHash: abiHash, epoch: epoch }),
        epochPins: store.epochPins.put(epoch, 0),
        staged: Some({ sym: sym, codeId: codeId, abiHash: abiHash, epoch: epoch }),
        nextCodeId: codeId + 1, nextEpoch: epoch + 1,
      }, Staged)
    }

  action tryCommitStaged: bool = match store.staged {
    | None => all { false, recordSwapState(store, Ok) }
    | Some(s) =>
        if (s.abiHash != store.dispatch.get(s.sym).abiHash) all { false, recordSwapState(store, Ok) }
        else recordSwapState({
          ...store,
          dispatch: store.dispatch.set(s.sym, { codeId: s.codeId, abiHash: s.abiHash, epoch: s.epoch }),
          staged: None,
        }, Ok)
  }

  action rollbackStaged(rollbackBug: bool): bool = match store.staged {
    | None => all { false, recordSwapState(store, Ok) }
    | Some(s) =>
        if (s.abiHash == store.dispatch.get(s.sym).abiHash) all { false, recordSwapState(store, Ok) }
        else if (rollbackBug) recordSwapState({ ...store, staged: None }, AbiMismatch)
        else {
          val remCodes = store.liveCodes.keys().exclude(Set(s.codeId))
          val remEpochs = store.epochPins.keys().exclude(Set(s.epoch))
          recordSwapState({
            ...store,
            liveCodes: remCodes.mapBy(id => store.liveCodes.get(id)),
            epochPins: remEpochs.mapBy(ep => store.epochPins.get(ep)),
            staged: None, nextCodeId: store.nextCodeId - 1, nextEpoch: store.nextEpoch - 1,
          }, AbiMismatch)
        }
  }

  action retireCode(codeId: int, prematureBug: bool): bool =
    if (not(codeId.in(undispatchedCodes(store)))) recordSwapState(store, RetireBlocked)
    else if (not(prematureBug) and store.epochPins.get(store.liveCodes.get(codeId).epoch) != 0) recordSwapState(store, RetireBlocked)
    else {
      val remaining = store.liveCodes.keys().exclude(Set(codeId))
      recordSwapState({
        ...store,
        liveCodes: remaining.mapBy(id => store.liveCodes.get(id)),
        freedCodes: store.freedCodes.union(Set(codeId)),
      }, Ok)
    }

  action chooseEnter = { nondet sym = store.dispatch.keys().oneOf(); enterCall(sym) }

  action chooseFinish(skipPinDecBug: bool): bool =
    if (store.activeCalls.keys() == Set()) all { false, recordSwapState(store, Ok) }
    else { nondet callId = store.activeCalls.keys().oneOf(); finishCall(callId, skipPinDecBug) }

  action chooseStageSwap = {
    nondet sym = store.dispatch.keys().oneOf()
    val currentAbi = store.dispatch.get(sym).abiHash
    nondet abiHash = Set(currentAbi, currentAbi + 1).oneOf()
    stageSwap(sym, abiHash)
  }

  action chooseRetire(prematureBug: bool): bool = {
    nondet codeId = store.liveCodes.keys().union(store.freedCodes).oneOf()
    retireCode(codeId, prematureBug)
  }

  action stepHotSwapWith(prematureBug: bool, rollbackBug: bool, skipPinDecBug: bool): bool = any {
    chooseEnter, chooseFinish(skipPinDecBug), chooseStageSwap,
    tryCommitStaged, rollbackStaged(rollbackBug), chooseRetire(prematureBug),
  }
}
