module sal_hotswap {
  import sal_hotswap_types.* from "./sal_hotswap_types"
  import sal_hotswap_machine.* from "./sal_hotswap_machine"
  import sal_hotswap_invariants.* from "./sal_hotswap_invariants"

  action step = stepHotSwapWith(false, false, false)

  run pinnedConcurrentCallsTest = init
    .then(enterCall(0))
    .then(enterCall(0))
    .then(stageSwap(0, 10))
    .expect(InvAll and outcome == Staged and store.staged != None)
    .then(tryCommitStaged)
    .expect(and {
      InvAll,
      outcome == Ok,
      store.staged == None,
      store.dispatch == before.dispatch.set(0, { codeId: 2, abiHash: 10, epoch: 2 }),
      store.activeCalls == before.activeCalls,
      store.epochPins.get(0) == 2,
    })
    .then(enterCall(0))
    .expect(InvAll and store.activeCalls.get(2).codeId == 2 and store.epochPins.get(2) == 1)
    .then(retireCode(0, false))
    .expect(InvAll and outcome == RetireBlocked and store == before)
    .then(finishCall(0, false))
    .then(retireCode(0, false))
    .expect(InvAll and outcome == RetireBlocked and store == before)
    .then(finishCall(1, false))
    .then(retireCode(0, false))
    .expect(and {
      InvAll,
      outcome == Ok,
      store.freedCodes == Set(0),
      store.epochPins.get(0) == 0,
      store.liveMusts == Set(2),
      store.spentMusts == Set(0, 1),
    })

  run abiMismatchRollbackTest = init
    .then(stageSwap(0, 11))
    .expect(InvAll and outcome == Staged and store.liveCodes.keys() == Set(0, 1, 2))
    .then(rollbackStaged(false))
    .expect(InvAll and outcome == AbiMismatch and store == initialStore)

  run abiMismatchWithActiveCallTest = init
    .then(enterCall(0))
    .then(stageSwap(0, 11))
    .expect(InvAll and outcome == Staged)
    .then(rollbackStaged(false))
    .expect(and {
      InvAll,
      outcome == AbiMismatch,
      store.staged == None,
      store.liveCodes.keys() == Set(0, 1),
      store.epochPins.get(0) == 1,
    })

  run budgetRollbackAndRecoveryTest = init
    .then(stageSwap(0, 10))
    .then(tryCommitStaged)
    .then(stageSwap(1, 20))
    .expect(InvAll and outcome == OutOfMemory and store == before)
    .then(retireCode(0, false))
    .then(stageSwap(1, 20))
    .then(tryCommitStaged)
    .expect(and {
      InvAll,
      outcome == Ok,
      store.dispatch == before.dispatch.set(1, { codeId: 3, abiHash: 20, epoch: 3 }),
      store.freedCodes == Set(0),
    })

  run dispatchedCodeCannotRetireTest = init
    .then(retireCode(0, false))
    .expect(InvAll and outcome == RetireBlocked and store == initialStore)
}
