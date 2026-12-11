module sal_closures_invariants {
  import sal_closures_types.* from "./sal_closures_types"
  import sal_closures_machine.* from "./sal_closures_machine"

  pure def allFrames(frames: List[Frame], p: Frame => bool): bool =
    frames.foldl(true, (acc, f) => acc and p(f))

  // MVS exclusivity: an `edit`/`take` capture of a location is the only live capture of it.
  val InvCaptureExclusivity = and {
    world.captures.forall(cp => closureLive(world, cp.closure)),
    locs.forall(l => {
      val onLoc = world.captures.filter(cp => cp.loc == l)
      onLoc.exists(cp => isWriteMode(cp.mode)) implies onLoc.size() == 1
    }),
  }

  // Linear `must` conservation: every minted resource has exactly one accountable owner
  // (held by a live task, captured by a live closure, in flight, consumed, or finalized).
  pure def accounted(w: World, r: int): int =
    w.held.filter(h => h.res == r).size()
      + w.captured.filter(m => m.res == r).size()
      + w.inTransit.filter(tr => tr.res == r).size()
      + countIn(w.consumed, r) + countIn(w.finalized, r)

  val InvMustConservation = and {
    world.minted.forall(r => accounted(world, r) == 1),
    world.held.forall(h => h.res.in(world.minted) and running(world, h.task)),
    world.captured.forall(m => m.res.in(world.minted) and closureLive(world, m.closure)),
    world.inTransit.forall(tr => and {
      tr.res.in(world.minted), running(world, tr.src), running(world, tr.dst),
    }),
    world.minted == 1.to(world.nextRes - 1),
  }

  // A `may_suspend = false` frame never sits on a stack that executes a suspension.
  val InvNonSuspendingNeverSuspends =
    world.suspensions.foldl(true, (acc, ev) => acc and allFrames(ev.frames, f => f.maySuspend))

  // Every performed effect is declared by every active frame, including the
  // higher-order frame whose signature was instantiated with the effectful callback.
  val InvEffectPolymorphism =
    world.effectLog.foldl(true, (acc, ev) => acc and allFrames(ev.frames, f => ev.effect.in(f.effects)))

  // Non-escape: no live reference outlives its region, so none can dangle.
  val InvRegionNonEscape = world.refs.forall(rf => and {
    rf.alloc.in(world.liveAllocs),
    not(rf.holder.in(world.reclaimed)),
    world.allocs.exists(al => al.id == rf.alloc and isAncestorOrSelf(regionOwner(al.region), rf.holder)),
  })

  // Collective reclamation frees exactly the regions owned by reclaimed task scopes,
  // in child-before-parent order, leaving every surviving parent/result region live.
  val InvCollectiveReclaim = and {
    world.liveAllocs == world.allocs.filter(al => not(regionOwner(al.region).in(world.reclaimed)))
      .map(al => al.id),
    world.reclaimed.forall(t => not(running(world, t)) and childrenOf(t).subseteq(world.reclaimed)),
    tasks.forall(t => t == ROOT or depthOf.get(t) > depthOf.get(parentOf.get(t))),
  }

  val InvAll = and {
    InvCaptureExclusivity, InvMustConservation, InvNonSuspendingNeverSuspends,
    InvEffectPolymorphism, InvRegionNonEscape, InvCollectiveReclaim,
  }
}
