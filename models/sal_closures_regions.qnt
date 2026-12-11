module sal_closures_regions {
  import sal_closures_types.* from "./sal_closures_types"
  import sal_closures_machine.* from "./sal_closures_machine"
  import sal_closures_must.* from "./sal_closures_must"
  import sal_closures_scopes.* from "./sal_closures_scopes"
  import sal_closures_suspend.* from "./sal_closures_suspend"
  import sal_closures_step.* from "./sal_closures_step"
  import sal_closures_invariants.* from "./sal_closures_invariants"

  action step = stepClosures

  action check(condition: bool): bool = all { assert(condition), world' = world }

  pure def heldBy(w: World, t: int): Set[int] = w.held.filter(h => h.task == t).map(h => h.res)

  run captureExclusivityTest =
    init.then(newClosure(0)).then(newClosure(0))
      .then(captureLoc(0, 0, Read, noBugs)).then(captureLoc(1, 0, Read, noBugs))
      .then(check(not(canCaptureLoc(world, 1, 0, Edit, noBugs))))
      .then(captureLoc(0, 1, Edit, noBugs))
      .then(check(not(canCaptureLoc(world, 1, 1, Read, noBugs))))
      .then(check(not(canCaptureLoc(world, 1, 1, Edit, noBugs))))
      .then(captureLoc(1, 2, Take, noBugs))
      .then(check(not(canCaptureLoc(world, 0, 2, Read, noBugs))))
      .then(check(InvAll and world.captures.size() == 4))
      .then(dropClosure(1)).then(captureLoc(0, 2, Edit, noBugs))
      .then(check(InvAll and world.captures.size() == 3))

  run closureMustConsumedOnceTest =
    init.then(newClosure(1)).then(mintMust(1)).then(captureMust(0, 1))
      .then(check(and {
        InvAll, heldBy(world, 1) == Set(), world.captured.size() == 1,
        not(canDropClosure(world, 0)), not(canConsumeMust(world, 1, 1)),
      }))
      .then(invokeClosure(0))
      .then(check(and {
        InvAll, world.consumed == [1], world.closures == Set(),
        not(canInvokeClosure(world, 0)), not(canConsumeMust(world, 1, 1)),
      }))

  run cancelDuringTransferTest =
    init.then(mintMust(1)).then(mintMust(2)).then(mintMust(3))
      .then(sendMust(1, 2, 1)).then(sendMust(2, 3, 2))
      .then(newClosure(3)).then(captureMust(0, 3))
      .then(check(InvAll and world.inTransit.size() == 2 and world.captured.size() == 1))
      .then(cancelTask(1, noBugs))
      .then(check(and {
        InvAll,
        world.status.get(1) == Cancelled, world.status.get(3) == Cancelled,
        heldBy(world, 2) == Set(1, 2), heldBy(world, 0) == Set(3),
        world.inTransit == Set(), world.captured == Set(), world.closures == Set(),
        not(canSendMust(world, 2, 3, 1)),
      }))
      .then(consumeMust(2, 1)).then(consumeMust(2, 2)).then(consumeMust(0, 3))
      .then(check(InvAll and world.consumed == [1, 2, 3] and world.held == Set()))

  run cancelReturnsToSenderTest =
    init.then(mintMust(3)).then(sendMust(3, 2, 1))
      .then(cancelTask(2, noBugs))
      .then(check(and {
        InvAll, heldBy(world, 3) == Set(1), world.status.get(2) == Cancelled,
        not(canFinishTask(world, 3)),
      }))
      .then(consumeMust(3, 1)).then(finishTask(3)).then(finishTask(1))
      .then(check(InvAll and world.status.get(1) == Done and world.consumed == [1]))

  run suspendPolymorphismTest =
    init.then(enterEntry("syncMain"))
      .then(check(and {
        not(canCallFn(world, "map", "asyncCb", noBugs)),
        not(canCallFn(world, "fetch", NO_CB, noBugs)),
      }))
      .then(callFn("sort", "logCb", noBugs))
      .then(check(world.stack[1] ==
        { fn: "sort", cb: "logCb", effects: Set("alloc", "log"), maySuspend: false }))
      .then(invokeCallback(noBugs))
      .then(check(not(canSuspend(world))))
      .then(performEffect("log"))
      .then(returnTop).then(returnTop).then(returnTop)
      .then(enterEntry("asyncMain")).then(callFn("filter", "asyncCb", noBugs))
      .then(check(world.stack[1].maySuspend and world.stack[1].effects == Set("net")))
      .then(invokeCallback(noBugs)).then(suspendTop).then(performEffect("net"))
      .then(check(InvAll and world.suspensions.length() == 1 and world.effectLog.length() == 2))

  run effectPolymorphismTest =
    init.then(enterEntry("asyncMain")).then(callFn("pureCb", NO_CB, noBugs))
      .then(check(and {
        not(canCallFn(world, "filter", "logCb", noBugs)),
        not(canCallFn(world, "map", "asyncCb", noBugs)),
      }))
      .then(callFn("filter", "pureCb", noBugs))
      .then(invokeCallback(noBugs))
      .then(check(and {
        InvAll, world.stack.length() == 4, world.stack[2].effects == Set(),
        not(canPerform(world, "log")), not(canSuspend(world)),
      }))

  run regionReclaimTest =
    init.then(allocate(3, Scratch)).then(allocate(3, CallerResult)).then(allocate(1, TaskScope))
      .then(shareRef(3, 1, 1, noBugs))
      .then(check(and {
        not(canShareRef(world, 3, 1, 0, noBugs)),
        not(canShareRef(world, 3, 0, 1, noBugs)),
      }))
      .then(shareRef(1, 0, 2, noBugs))
      .then(cancelTask(1, noBugs))
      .then(check(InvAll and not(canReclaimTask(world, 1))))
      .then(reclaimTask(3, noBugs))
      .then(check(InvAll and world.liveAllocs == Set(1, 2) and world.refs.size() == 3))
      .then(reclaimTask(1, noBugs))
      .then(check(and {
        InvAll, world.liveAllocs == Set(2), world.refs == Set({ holder: 0, alloc: 2 }),
        not(canReclaimTask(world, 0)),
      }))
}
