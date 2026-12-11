module sal_closures_scopes {
  import sal_closures_types.* from "./sal_closures_types"
  import sal_closures_machine.* from "./sal_closures_machine"

  // ---- Task completion and task-scoped symbolic regions ----

  // A task may only complete once its children finished and it owes no `must` obligations.
  pure def canFinishTask(w: World, t: int): bool = {
    val mine = w.closures.filter(cl => cl.task == t).map(cl => cl.id)
    and {
      t != ROOT, running(w, t),
      childrenOf(t).forall(c => not(running(w, c))),
      not(w.held.exists(h => h.task == t)),
      not(w.captured.exists(m => m.closure.in(mine))),
      not(w.inTransit.exists(tr => tr.src == t or tr.dst == t)),
    }
  }

  action finishTask(t: int): bool = {
    val mine = world.closures.filter(cl => cl.task == t).map(cl => cl.id)
    all {
      canFinishTask(world, t),
      world' = {
        ...world,
        status: world.status.set(t, Done),
        closures: world.closures.filter(cl => cl.task != t),
        captures: world.captures.filter(cp => not(cp.closure.in(mine))),
      },
    }
  }

  action allocate(t: int, kind: RegionKind): bool = all {
    running(world, t), world.nextAlloc < MAX_ALLOCS,
    world' = {
      ...world,
      nextAlloc: world.nextAlloc + 1,
      allocs: world.allocs.union(Set({ id: world.nextAlloc, region: { task: t, kind: kind } })),
      liveAllocs: world.liveAllocs.union(Set(world.nextAlloc)),
      refs: world.refs.union(Set({ holder: t, alloc: world.nextAlloc })),
    },
  }

  // Region escape check: a reference may only flow to a task its region outlives.
  pure def canShareRef(w: World, src: int, dst: int, a: int, bugs: Bugs): bool = {
    val owners = w.allocs.filter(al => al.id == a).map(al => regionOwner(al.region))
    and {
      running(w, dst), { holder: src, alloc: a }.in(w.refs), owners != Set(),
      bugs.regionEscape or owners.forall(o => isAncestorOrSelf(o, dst)),
    }
  }

  action shareRef(src: int, dst: int, a: int, bugs: Bugs): bool = all {
    canShareRef(world, src, dst, a, bugs),
    world' = { ...world, refs: world.refs.union(Set({ holder: dst, alloc: a })) },
  }

  pure def canReclaimTask(w: World, t: int): bool = and {
    t != ROOT, not(running(w, t)), not(t.in(w.reclaimed)), childrenOf(t).subseteq(w.reclaimed),
  }

  // O(1) collective reclamation of a finished/cancelled child task scope: one step frees
  // every region the scope owns (its scratch plus its children's result/task_scope regions).
  action reclaimTask(t: int, bugs: Bugs): bool = {
    val freed = world.allocs.filter(al =>
      if (bugs.reclaimByCreator) al.region.task == t else regionOwner(al.region) == t
    ).map(al => al.id)
    all {
      canReclaimTask(world, t),
      world' = {
        ...world,
        reclaimed: world.reclaimed.union(Set(t)),
        liveAllocs: world.liveAllocs.exclude(freed),
        refs: world.refs.filter(rf => rf.holder != t),
      },
    }
  }
}
