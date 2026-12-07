module sal_compiler_scheduler {
  import sal_compiler_types.* from "./sal_compiler_types"
  import sal_compiler_machine.* from "./sal_compiler_machine"
  import sal_compiler_invariants.* from "./sal_compiler_invariants"

  action step = stepSchedulerWith(false, false)

  run bodyEditO1InvalidationTest = init
    .then(workerClaim(W0, S2)).then(workerFinish(W0, false))
    .then(workerClaim(W0, S1)).then(workerFinish(W0, false))
    .then(workerClaim(W0, S0)).then(workerFinish(W0, false))
    .expect(InvAll and sched.pendingWork == Set() and sched.compileCount == 3)
    .then(submitBodyEdit(S2))
    .expect(and {
      InvAll,
      sched.pendingWork == Set(S2),
      sched.invalidatedCount == 1,
      sched.published == before.published,
    })
    .then(workerClaim(W1, S2)).then(workerFinish(W1, false))
    .expect(and {
      InvAll,
      sched.pendingWork == Set(),
      sched.compileCount == 4,
      sched.published.get(S2).rev == 1,
      sched.published.get(S0).rev == 0,
    })

  run contractEditCallerPropagationTest = init
    .then(workerClaim(W0, S2)).then(workerFinish(W0, false))
    .then(workerClaim(W0, S1)).then(workerFinish(W0, false))
    .then(workerClaim(W0, S0)).then(workerFinish(W0, false))
    .then(submitContractEdit(S2, Set(), false))
    .expect(and {
      InvAll,
      sched.pendingWork == Set(S2, S1),
      sched.invalidatedCount == 2,
      not(S0.in(sched.pendingWork)),
    })

  run cacheHitZeroReworkTest = init
    .then(workerClaim(W0, S2)).then(workerFinish(W0, false))
    .expect(InvAll and sched.compileCount == 1 and sched.cacheHitCount == 0)
    .then(submitBodyEdit(S2))
    .then(revertBodyEdit(S2))
    .then(workerClaim(W1, S2))
    .expect(and {
      InvAll,
      lastAction == WorkerCacheHit((W1, S2)),
      sched.workers.get(W1) == Idle,
      sched.compileCount == 1,
      sched.cacheHitCount == 1,
      sched.cache.keys().size() == 1,
      not(S2.in(sched.pendingWork)),
      sched.published.get(S2).rev == sched.rev,
    })

  run singleflightRejectsDuplicateClaimTest = init
    .then(workerClaim(W0, S2))
    .then(workerClaim(W1, S2).fail())

  run staleInFlightDiscardTest = init
    .then(workerClaim(W0, S2))
    .then(submitBodyEdit(S2))
    .then(workerFinish(W0, false))
    .expect(and {
      InvAll,
      lastAction == WorkerDiscard((W0, S2)),
      not(S2.in(sched.published.keys())),
      S2.in(sched.pendingWork),
    })
    .then(workerClaim(W1, S2)).then(workerFinish(W1, false))
    .expect(and {
      InvAll,
      sched.published.get(S2).rev == 1,
      sched.published.get(S2).key == currentContentKey(sched.symbols, S2),
      sched.pendingWork == Set(S0, S1),
    })

  run cycleRejectionTest = init
    .then(submitContractEdit(S2, Set(S0), false))
    .expect(and {
      InvAll,
      sched.cycleRejected,
      lastAction == ContractRejected(S2),
      sched.symbols == before.symbols,
      sched.rev == before.rev,
    })
    .then(submitContractEdit(S1, Set(S1), false))
    .expect(InvAll and sched.cycleRejected and sched.symbols == before.symbols)

  action compileLeaf = workerClaim(W0, S2).then(workerFinish(W0, false))
  action advanceLeafContract = submitContractEdit(S2, Set(), false)

  run claimsAfterSixCachedRevisionsTest = init
    .then(compileLeaf).then(advanceLeafContract).then(compileLeaf).then(advanceLeafContract)
    .then(compileLeaf).then(advanceLeafContract).then(compileLeaf).then(advanceLeafContract)
    .then(compileLeaf).then(advanceLeafContract).then(compileLeaf).then(advanceLeafContract)
    .expect(InvAll and sched.cache.keys().size() == 6 and readySymbols(sched) == Set(S2))
    .then(compileLeaf)
    .expect(InvAll and sched.compileCount == 7 and not(S2.in(sched.pendingWork)))
}
