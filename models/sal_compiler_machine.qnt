module sal_compiler_machine {
  import sal_compiler_types.* from "./sal_compiler_types"

  import sal_compiler_graph.* from "./sal_compiler_graph"

  var sched: Scheduler
  var before: Scheduler
  var lastAction: ActionKind

  action init = all { sched' = initialScheduler, before' = initialScheduler, lastAction' = Init }

  action recordState(nextState: Scheduler, act: ActionKind): bool =
    all { sched' = nextState, before' = sched, lastAction' = act }

  action disabled = all { false, recordState(sched, Init) }

  action applyBodyEdit(sym: SymId, nextVer: int): bool = {
    val nextSyms = sched.symbols.setBy(sym, d => { ...d, bodyVer: nextVer })
    recordState({
      ...sched, rev: sched.rev + 1, symbols: nextSyms,
      pendingWork: sched.pendingWork.union(Set(sym)),
      cycleRejected: false, invalidatedCount: 1,
    }, BodyEdit(sym))
  }

  action submitBodyEdit(sym: SymId): bool = applyBodyEdit(sym, sched.symbols.get(sym).bodyVer + 1)

  action revertBodyEdit(sym: SymId): bool =
    if (sched.symbols.get(sym).bodyVer <= 0) disabled
    else applyBodyEdit(sym, sched.symbols.get(sym).bodyVer - 1)

  action submitContractEdit(sym: SymId, newRefs: Refs, skipCycleBug: bool): bool = {
    val nextSyms = sched.symbols.setBy(sym, d => { ...d, contractVer: d.contractVer + 1, refs: newRefs })
    val cyclic = hasCycle(nextSyms)
    if (not(skipCycleBug) and cyclic) {
      recordState({ ...sched, cycleRejected: true, invalidatedCount: 0 }, ContractRejected(sym))
    } else {
      val base = Set(sym).union(directCallers(nextSyms, sym))
      val affected = if (cyclic) base.union(reachableFrom(nextSyms, sym)) else base
      recordState({
        ...sched, rev: sched.rev + 1, symbols: nextSyms,
        pendingWork: sched.pendingWork.union(affected),
        cycleRejected: false, invalidatedCount: affected.size(),
      }, ContractEdit(sym))
    }
  }

  action workerClaimWith(w: WorkerId, sym: SymId, skipCacheHitBug: bool): bool =
    if (sched.workers.get(w) != Idle or not(sym.in(readySymbols(sched))) or sym.in(inFlightSyms(sched))) disabled
    else {
      val key = currentContentKey(sched.symbols, sym)
      val slot = cacheSlot(sched, key)
      if (not(skipCacheHitBug) and slot >= 0) {
        val art = sched.cache.get(slot)
        recordState({ ...sched, published: sched.published.set(sym, { ...art, rev: sched.rev }),
          pendingWork: sched.pendingWork.exclude(Set(sym)), cacheHitCount: sched.cacheHitCount + 1,
          cycleRejected: false, invalidatedCount: 0 }, WorkerCacheHit((w, sym)))
      } else if (slot < 0 and sched.cacheSize + inFlightSyms(sched).size() >= CACHE_CAPACITY) disabled
      else {
        val job = { symId: sym, key: key, startedRev: sched.rev }
        recordState({ ...sched, workers: sched.workers.set(w, Compiling(job)),
          cycleRejected: false, invalidatedCount: 0 }, WorkerClaim((w, sym)))
      }
    }
  action workerClaim(w: WorkerId, sym: SymId): bool = workerClaimWith(w, sym, false)

  action workerFinish(w: WorkerId, staleCacheBug: bool): bool =
    match sched.workers.get(w) {
      | Idle => disabled
      | Compiling(job) => {
        val baseArt = buildArtifact(job.key)
        val fresh = job.key == currentContentKey(sched.symbols, job.symId)
        val doPublish = fresh or staleCacheBug
        val pubRev = if (fresh) sched.rev else job.startedRev
        val act = if (doPublish) WorkerPublish((w, job.symId)) else WorkerDiscard((w, job.symId))
        recordState({
          ...storeArtifact(sched, baseArt),
          published: if (doPublish) sched.published.set(job.symId, { ...baseArt, rev: pubRev }) else sched.published,
          workers: sched.workers.set(w, Idle),
          pendingWork: if (doPublish) sched.pendingWork.exclude(Set(job.symId)) else sched.pendingWork,
          compileCount: sched.compileCount + 1, cycleRejected: false, invalidatedCount: 0,
        }, act)
      }
    }

  action chooseBodyEdit = {
    nondet sym = ALL_SYMS.oneOf()
    any { if (sched.symbols.get(sym).bodyVer < 2) submitBodyEdit(sym) else disabled, revertBodyEdit(sym) }
  }

  action chooseContractEdit(skipCycleBug: bool): bool = {
    nondet sym = ALL_SYMS.oneOf()
    nondet s0 = Set(false, true).oneOf()
    nondet s1 = Set(false, true).oneOf()
    nondet s2 = Set(false, true).oneOf()
    submitContractEdit(sym, { s0: s0, s1: s1, s2: s2 }, skipCycleBug)
  }

  action chooseWorkerClaim(skipCacheHitBug: bool): bool = {
    val idleW = WORKERS.filter(w => sched.workers.get(w) == Idle)
    val claimable = readySymbols(sched).exclude(inFlightSyms(sched))
    if (idleW == Set() or claimable == Set()) disabled else {
      nondet w = idleW.oneOf()
      nondet sym = claimable.oneOf()
      workerClaimWith(w, sym, skipCacheHitBug)
    }
  }

  action chooseWorkerFinish(staleCacheBug: bool): bool = {
    val busyW = WORKERS.filter(w => sched.workers.get(w) != Idle)
    if (busyW == Set()) disabled else { nondet w = busyW.oneOf() workerFinish(w, staleCacheBug) }
  }

  action stepScheduler(staleCacheBug: bool, skipCycleBug: bool, skipCacheHitBug: bool): bool =
    any { chooseBodyEdit, chooseContractEdit(skipCycleBug), chooseWorkerClaim(skipCacheHitBug), chooseWorkerFinish(staleCacheBug) }
  action stepSchedulerWith(staleCacheBug: bool, skipCycleBug: bool): bool = stepScheduler(staleCacheBug, skipCycleBug, false)
}
