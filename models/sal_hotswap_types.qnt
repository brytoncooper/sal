module sal_hotswap_types {
  type Dispatch = { codeId: int, abiHash: int, epoch: int }
  type CodePage = { sym: int, abiHash: int, epoch: int }
  type ActiveCall = { sym: int, codeId: int, epoch: int, mustId: int }
  type StagedSwap = { sym: int, codeId: int, abiHash: int, epoch: int }
  type StagedOption = None | Some(StagedSwap)
  type Outcome = Ok | Staged | AbiMismatch | OutOfMemory | RetireBlocked
  type Store = {
    dispatch: int -> Dispatch,
    liveCodes: int -> CodePage,
    freedCodes: Set[int],
    activeCalls: int -> ActiveCall,
    epochPins: int -> int,
    staged: StagedOption,
    liveMusts: Set[int],
    spentMusts: Set[int],
    nextCodeId: int,
    nextEpoch: int,
    nextCallId: int,
    codeCap: int,
  }

  pure val initialStore: Store = {
    dispatch: Map(
      0 -> { codeId: 0, abiHash: 10, epoch: 0 },
      1 -> { codeId: 1, abiHash: 20, epoch: 1 }
    ),
    liveCodes: Map(
      0 -> { sym: 0, abiHash: 10, epoch: 0 },
      1 -> { sym: 1, abiHash: 20, epoch: 1 }
    ),
    freedCodes: Set(),
    activeCalls: Map(),
    epochPins: Map(0 -> 0, 1 -> 0),
    staged: None,
    liveMusts: Set(),
    spentMusts: Set(),
    nextCodeId: 2,
    nextEpoch: 2,
    nextCallId: 0,
    codeCap: 3,
  }

  pure def stagedCodeIds(state: Store): Set[int] = match state.staged {
    | None => Set()
    | Some(s) => Set(s.codeId)
  }

  pure def undispatchedCodes(state: Store): Set[int] =
    state.liveCodes.keys()
      .exclude(state.dispatch.keys().map(sym => state.dispatch.get(sym).codeId))
      .exclude(stagedCodeIds(state))

  pure def countEpochPins(state: Store, epoch: int): int =
    state.activeCalls.keys()
      .filter(callId => state.activeCalls.get(callId).epoch == epoch)
      .size()
}
