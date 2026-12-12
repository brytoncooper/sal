module sal_proof_cache {
  import sal_proof_cache_types.* from "./sal_proof_cache_types"
  import sal_proof_cache_machine.* from "./sal_proof_cache_machine"
  import sal_proof_cache_invariants.* from "./sal_proof_cache_invariants"

  action step = stepWith(noBugs)

  action check(condition: bool): bool = all { assert(condition), pc' = pc }

  run cacheHitReusesProofTest =
    init.then(prove(noBugs)).then(lookup(noBugs))
      .then(check(InvAll and pc.lastUse.proved and pc.cache.keys().size() == 1))

  run bodyEditMissesTest =
    init.then(prove(noBugs)).then(editBody(1)).then(lookup(noBugs))
      .then(check(InvAll and not(pc.lastUse.proved) and pc.cache.keys().size() == 2))

  run helperEditMissesTest =
    init.then(prove(noBugs)).then(editHelper(1)).then(lookup(noBugs))
      .then(check(InvAll and not(pc.lastUse.proved) and pc.cache.keys().size() == 2))

  // Opaque callee bodies are outside the key: a modular proof survives their edits.
  run calleeBodyEditStillHitsTest =
    init.then(prove(noBugs)).then(editCalleeBody(1)).then(lookup(noBugs))
      .then(check(InvAll and pc.lastUse.proved and pc.cache.keys().size() == 1))

  run forgedEntryRejectedTest =
    init.then(editBody(1)).then(forge(noBugs)).then(lookup(noBugs))
      .then(check(InvAll and pc.lastUse.authentic and not(pc.lastUse.proved)))

  run internalRequiresElidedTest =
    init.then(proveCallSites).then(build(noBugs))
      .then(check(InvAll and pc.elided))

  run exportKeepsRequiresTest =
    init.then(proveCallSites).then(setExport(true)).then(build(noBugs)).then(badCall)
      .then(check(InvAll and not(pc.elided)))

  run timeoutRestartsWorkerTest =
    init.then(ask(true)).then(timeout(noBugs)).then(ask(false)).then(solverReply(1))
      .then(check(pc.pending == Set() and pc.pipe.length() == 1))
      .then(read(noBugs))
      .then(check(InvAll and pc.accepted.valid and not(pc.accepted.proved)))

  run staleMarkerDiscardedTest =
    init.then(ask(true)).then(solverReply(0)).then(read(noBugs))
      .then(check(InvAll and pc.accepted.proved and pc.cur == NONE))
}
