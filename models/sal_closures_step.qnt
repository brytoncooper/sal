module sal_closures_step {
  import sal_closures_types.* from "./sal_closures_types"
  import sal_closures_machine.* from "./sal_closures_machine"
  import sal_closures_must.* from "./sal_closures_must"
  import sal_closures_scopes.* from "./sal_closures_scopes"
  import sal_closures_suspend.* from "./sal_closures_suspend"

  // Nondeterministic transition relation; each planted bug flips exactly one flag in `bugs`.
  action stepWith(bugs: Bugs): bool = {
    nondet t = tasks.oneOf()
    nondet u = tasks.oneOf()
    nondet loc = locs.oneOf()
    nondet mode = modes.oneOf()
    nondet c = 0.to(MAX_CLOSURES - 1).oneOf()
    nondet r = 1.to(MAX_RES).oneOf()
    nondet a = 0.to(MAX_ALLOCS - 1).oneOf()
    nondet kind = Set(Scratch, CallerResult, TaskScope).oneOf()
    nondet fn = callableFns.oneOf()
    nondet cb = callbackFns.oneOf()
    nondet entry = entryFns.oneOf()
    nondet e = allEffects.oneOf()
    any {
      newClosure(t), captureLoc(c, loc, mode, bugs), captureMust(c, r),
      invokeClosure(c), dropClosure(c),
      mintMust(t), sendMust(t, u, r), deliverMust(r), consumeMust(t, r),
      cancelTask(t, bugs), finishTask(t),
      allocate(t, kind), shareRef(t, u, a, bugs), reclaimTask(t, bugs),
      enterEntry(entry), callFn(fn, cb, bugs), invokeCallback(bugs),
      suspendTop, performEffect(e), returnTop,
    }
  }

  action stepClosures = stepWith(noBugs)
}
