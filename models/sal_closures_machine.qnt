module sal_closures_machine {
  import sal_closures_types.* from "./sal_closures_types"

  var world: World

  pure val initialWorld: World = {
    status: tasks.mapBy(_ => Running),
    reclaimed: Set(),
    nextClosure: 0, closures: Set(), captures: Set(),
    nextRes: 1, minted: Set(), held: Set(), captured: Set(), inTransit: Set(),
    consumed: [], finalized: [],
    stack: [], suspensions: [], effectLog: [],
    nextAlloc: 0, allocs: Set(), liveAllocs: Set(), refs: Set(),
  }

  action init = world' = initialWorld

  pure def running(w: World, t: int): bool = t != NO_TASK and w.status.get(t) == Running
  pure def closureLive(w: World, c: int): bool = w.closures.exists(cl => cl.id == c)
  pure def closureTask(w: World, c: int): int =
    w.closures.fold(NO_TASK, (acc, cl) => if (cl.id == c) cl.task else acc)
  pure def toList(s: Set[int]): List[int] = s.fold([], (acc, x) => acc.append(x))

  // ---- Closures: read / edit / take captures over MVS locations ----

  action newClosure(t: int): bool = all {
    running(world, t), world.nextClosure < MAX_CLOSURES,
    world' = {
      ...world,
      nextClosure: world.nextClosure + 1,
      closures: world.closures.union(Set({ id: world.nextClosure, task: t })),
    },
  }

  pure def canCaptureLoc(w: World, c: int, loc: int, mode: Mode, bugs: Bugs): bool =
    closureLive(w, c) and canCapture(w.captures, loc, mode, bugs)

  action captureLoc(c: int, loc: int, mode: Mode, bugs: Bugs): bool = all {
    canCaptureLoc(world, c, loc, mode, bugs),
    world' = { ...world, captures: world.captures.union(Set({ closure: c, loc: loc, mode: mode })) },
  }

  // `take` capture of a linear `must` resource moves accountability into the closure.
  action captureMust(c: int, r: int): bool = {
    val h = { task: closureTask(world, c), res: r }
    all {
      closureLive(world, c), h.in(world.held),
      world' = {
        ...world,
        held: world.held.exclude(Set(h)),
        captured: world.captured.union(Set({ closure: c, res: r })),
      },
    }
  }

  pure def canInvokeClosure(w: World, c: int): bool =
    closureLive(w, c) and running(w, closureTask(w, c))

  // Calling a once-closure consumes every captured `must` exactly once.
  action invokeClosure(c: int): bool = {
    val mine = world.captured.filter(m => m.closure == c)
    all {
      canInvokeClosure(world, c),
      world' = {
        ...world,
        closures: world.closures.filter(cl => cl.id != c),
        captures: world.captures.filter(cp => cp.closure != c),
        captured: world.captured.exclude(mine),
        consumed: world.consumed.concat(toList(mine.map(m => m.res))),
      },
    }
  }

  // A closure still owning a `must` cannot be silently dropped.
  pure def canDropClosure(w: World, c: int): bool =
    closureLive(w, c) and not(w.captured.exists(m => m.closure == c))

  action dropClosure(c: int): bool = all {
    canDropClosure(world, c),
    world' = {
      ...world,
      closures: world.closures.filter(cl => cl.id != c),
      captures: world.captures.filter(cp => cp.closure != c),
    },
  }
}
