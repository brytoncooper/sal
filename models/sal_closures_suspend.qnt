module sal_closures_suspend {
  import sal_closures_types.* from "./sal_closures_types"
  import sal_closures_machine.* from "./sal_closures_machine"

  // ---- may_suspend and higher-order effect polymorphism ----

  pure val allEffects = Set("io", "log", "net", "alloc")
  pure val fnSpecs: str -> FnSpec = Map(
    "syncMain" -> { effects: allEffects, suspends: false, higherOrder: false },
    "asyncMain" -> { effects: allEffects, suspends: true, higherOrder: false },
    "map" -> { effects: Set(), suspends: false, higherOrder: true },
    "filter" -> { effects: Set(), suspends: false, higherOrder: true },
    "sort" -> { effects: Set("alloc"), suspends: false, higherOrder: true },
    "pureCb" -> { effects: Set(), suspends: false, higherOrder: false },
    "logCb" -> { effects: Set("log"), suspends: false, higherOrder: false },
    "asyncCb" -> { effects: Set("net"), suspends: true, higherOrder: false },
    "fetch" -> { effects: Set("net", "io"), suspends: true, higherOrder: false },
  )
  pure val entryFns = Set("syncMain", "asyncMain")
  pure val callableFns = Set("map", "filter", "sort", "pureCb", "logCb", "asyncCb", "fetch")
  pure val callbackFns = Set("pureCb", "logCb", "asyncCb")
  pure val NO_CB = ""

  // Compiler-derived signature of `fn` instantiated with callback `cb`:
  //   eff(ho(cb)) = eff(ho) ∪ eff(cb), maySuspend(ho(cb)) = maySuspend(ho) || maySuspend(cb).
  pure def deriveFrame(fn: str, cb: str, bugs: Bugs): Frame = {
    val base = fnSpecs.get(fn)
    if (cb == NO_CB) {
      { fn: fn, cb: cb, effects: base.effects, maySuspend: base.suspends }
    } else {
      val cbSpec = fnSpecs.get(cb)
      {
        fn: fn, cb: cb,
        effects: if (bugs.dropCbEffects) base.effects else base.effects.union(cbSpec.effects),
        maySuspend: if (bugs.dropCbSuspend) base.suspends else base.suspends or cbSpec.suspends,
      }
    }
  }

  action enterEntry(fn: str): bool = all {
    world.stack == [],
    world' = { ...world, stack: [deriveFrame(fn, NO_CB, noBugs)] },
  }

  pure def calleeFrame(fn: str, cb: str, bugs: Bugs): Frame =
    deriveFrame(fn, if (fnSpecs.get(fn).higherOrder) cb else NO_CB, bugs)

  // Direct calls are checked against the caller's derived signature.
  pure def canCallFn(w: World, fn: str, cb: str, bugs: Bugs): bool = {
    val n = w.stack.length()
    val callee = calleeFrame(fn, cb, bugs)
    and {
      n > 0, n < MAX_STACK,
      not(fnSpecs.get(w.stack[n - 1].fn).higherOrder),
      callee.maySuspend implies w.stack[n - 1].maySuspend,
      callee.effects.subseteq(w.stack[n - 1].effects),
    }
  }

  action callFn(fn: str, cb: str, bugs: Bugs): bool = all {
    canCallFn(world, fn, cb, bugs),
    world' = { ...world, stack: world.stack.append(calleeFrame(fn, cb, bugs)) },
  }

  // A polymorphic higher-order body invokes its callback without re-checking it.
  action invokeCallback(bugs: Bugs): bool = {
    val n = world.stack.length()
    all {
      n > 0, n < MAX_STACK, world.stack[n - 1].cb != NO_CB,
      world' = { ...world, stack: world.stack.append(deriveFrame(world.stack[n - 1].cb, NO_CB, bugs)) },
    }
  }

  // Only a function whose own body awaits executes a suspension transition.
  pure def canSuspend(w: World): bool = {
    val n = w.stack.length()
    n > 0 and fnSpecs.get(w.stack[n - 1].fn).suspends and w.suspensions.length() < MAX_EVENTS
  }

  pure def canPerform(w: World, e: str): bool = {
    val n = w.stack.length()
    n > 0 and e.in(fnSpecs.get(w.stack[n - 1].fn).effects) and w.effectLog.length() < MAX_EVENTS
  }

  action suspendTop: bool = all {
    canSuspend(world),
    world' = { ...world, suspensions: world.suspensions.append({ frames: world.stack }) },
  }

  action performEffect(e: str): bool = all {
    canPerform(world, e),
    world' = { ...world, effectLog: world.effectLog.append({ effect: e, frames: world.stack }) },
  }

  action returnTop: bool = all {
    world.stack.length() > 0,
    world' = { ...world, stack: world.stack.slice(0, world.stack.length() - 1) },
  }
}
