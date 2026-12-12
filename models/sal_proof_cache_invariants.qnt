module sal_proof_cache_invariants {
  import sal_proof_cache_types.* from "./sal_proof_cache_types"
  import sal_proof_cache_machine.* from "./sal_proof_cache_machine"

  // Every cache-served "proved" verdict is true of the program it was used for.
  val InvNoStaleProof = pc.lastUse.valid and pc.lastUse.proved implies pc.lastUse.truth

  // Every verdict used carries a valid HMAC tag (was produced by this machine's prover).
  val InvNoForgedProof = pc.lastUse.valid implies pc.lastUse.authentic

  // A `requires` violation never reaches a body whose check was elided.
  val InvElidedRequiresHold = not(pc.faultReached)

  // A verdict read from the worker answers the query it was accepted for.
  val InvNoDesyncedVerdict = pc.accepted.valid and pc.accepted.proved implies pc.accepted.truth

  val InvAll = and { InvNoStaleProof, InvNoForgedProof, InvElidedRequiresHold, InvNoDesyncedVerdict }

  action stepWith(bugs: Bugs): bool = {
    nondet v = VERSIONS.oneOf()
    nondet t = Bool.oneOf()
    nondet e = Bool.oneOf()
    nondet id = IDS.oneOf()
    any {
      editBody(v), editCalleeBody(v), editCalleeContract(v), editHelper(v),
      prove(bugs), lookup(bugs), forge(bugs),
      setExport(e), proveCallSites, build(bugs), badCall,
      ask(t), solverReply(id), timeout(bugs), read(bugs),
    }
  }
}
