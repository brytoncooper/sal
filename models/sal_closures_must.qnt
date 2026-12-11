module sal_closures_must {
  import sal_closures_types.* from "./sal_closures_types"
  import sal_closures_machine.* from "./sal_closures_machine"

  // ---- Linear `must` resources: mint / send / deliver / consume ----

  action mintMust(t: int): bool = all {
    running(world, t), world.nextRes <= MAX_RES,
    world' = {
      ...world,
      nextRes: world.nextRes + 1,
      minted: world.minted.union(Set(world.nextRes)),
      held: world.held.union(Set({ task: t, res: world.nextRes })),
    },
  }

  pure def canSendMust(w: World, src: int, dst: int, r: int): bool = and {
    running(w, src), running(w, dst), src != dst, { task: src, res: r }.in(w.held),
  }

  action sendMust(src: int, dst: int, r: int): bool = all {
    canSendMust(world, src, dst, r),
    world' = {
      ...world,
      held: world.held.exclude(Set({ task: src, res: r })),
      inTransit: world.inTransit.union(Set({ res: r, src: src, dst: dst })),
    },
  }

  action deliverMust(r: int): bool = {
    val trs = world.inTransit.filter(tr => tr.res == r and running(world, tr.dst))
    all {
      trs != Set(),
      world' = {
        ...world,
        inTransit: world.inTransit.exclude(trs),
        held: world.held.union(trs.map(tr => { task: tr.dst, res: tr.res })),
      },
    }
  }

  pure def canConsumeMust(w: World, t: int, r: int): bool =
    running(w, t) and { task: t, res: r }.in(w.held)

  action consumeMust(t: int, r: int): bool = all {
    canConsumeMust(world, t, r),
    world' = {
      ...world,
      held: world.held.exclude(Set({ task: t, res: r })),
      consumed: world.consumed.append(r),
    },
  }

  // ---- Structured cancellation as an atomic ownership transition ----

  // Cancelling `t` cancels its whole subtree in one step. Each `must` it touched is
  // delivered to a surviving receiver, returned to a surviving sender, or reclaimed
  // by the parent scope (finalized if the parent is gone): never lost or duplicated.
  action cancelTask(t: int, bugs: Bugs): bool = {
    val doomed = descendantsOrSelf(t)
    val heir = parentOf.get(t)
    val doomedClosures = world.closures.filter(cl => cl.task.in(doomed)).map(cl => cl.id)
    val touching = world.inTransit.filter(tr => tr.src.in(doomed) or tr.dst.in(doomed))
    // Planted bug: in-flight transfers touching the cancelled subtree simply vanish.
    val resolved = if (bugs.leakOnCancel) Set() else touching
    val delivered = resolved.filter(tr => not(tr.dst.in(doomed)) and running(world, tr.dst))
    val returned = resolved.exclude(delivered)
      .filter(tr => not(tr.src.in(doomed)) and running(world, tr.src))
    val stranded = resolved.exclude(delivered).exclude(returned).map(tr => tr.res)
    val orphaned = world.held.filter(h => h.task.in(doomed)).map(h => h.res)
      .union(world.captured.filter(m => m.closure.in(doomedClosures)).map(m => m.res))
      .union(stranded)
    val heirLive = running(world, heir)
    all {
      t != ROOT, running(world, t),
      world' = {
        ...world,
        status: world.status.keys().mapBy(d =>
          if (d.in(doomed) and world.status.get(d) == Running) Cancelled else world.status.get(d)),
        closures: world.closures.filter(cl => not(cl.task.in(doomed))),
        captures: world.captures.filter(cp => not(cp.closure.in(doomedClosures))),
        captured: world.captured.filter(m => not(m.closure.in(doomedClosures))),
        inTransit: world.inTransit.exclude(touching),
        held: world.held.filter(h => not(h.task.in(doomed)))
          .union(delivered.map(tr => { task: tr.dst, res: tr.res }))
          .union(returned.map(tr => { task: tr.src, res: tr.res }))
          .union(if (heirLive) orphaned.map(r => { task: heir, res: r }) else Set()),
        finalized: if (heirLive) world.finalized else world.finalized.concat(toList(orphaned)),
      },
    }
  }

}
