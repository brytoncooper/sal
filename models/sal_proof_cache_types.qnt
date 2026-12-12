module sal_proof_cache_types {
  // Phase 3: the `sal prove` proof cache (content keys + HMAC), proved contract-check
  // elision, and the framed solver-worker protocol.

  // Each flag disables exactly one safety mechanism; only planted bug models set them.
  type Bugs = {
    keyOmitsBody: bool,   // the cache key forgets the function's own FIR
    keyOmitsCallee: bool, // ... forgets a transparent callee / spec helper's full FIR
    elideExported: bool,  // `requires` of an `--entry` export is dropped on internal proofs
    trustUnframed: bool,  // no worker restart on timeout and no `(echo marker)` check
    acceptForged: bool,   // cache entries are used without verifying their HMAC tag
  }
  pure val noBugs: Bugs = {
    keyOmitsBody: false, keyOmitsCallee: false, elideExported: false,
    trustUnframed: false, acceptForged: false,
  }

  pure val VERSIONS = Set(0, 1, 2)
  pure val NONE = -1
  pure val MAX_IDS = 3
  pure val IDS = 0.to(MAX_IDS - 1)

  // What a verdict reads: the owner's body, the opaque callee's *contract* (its body is
  // deliberately absent: modular proofs hold for any body meeting the contract) and the full
  // FIR of a transparent spec helper.
  type Key = { body: int, contract: int, helper: int }
  type Entry = { proved: bool, authentic: bool }
  type Use = { valid: bool, proved: bool, truth: bool, authentic: bool }
  type Verdict = { valid: bool, proved: bool, truth: bool }
  type Response = { id: int, unsat: bool }

  type ProofCache = {
    body: int, calleeBody: int, calleeContract: int, helper: int,
    cache: Key -> Entry, lastUse: Use,
    exported: bool, internalProved: bool, elided: bool, faultReached: bool,
    nextId: int, cur: int, queries: int -> bool, pending: Set[int], pipe: List[Response],
    accepted: Verdict,
  }

  // Whether the obligation actually holds for a program version. It reads the callee's
  // contract and the helper, never the opaque callee's body.
  pure def truthOf(body: int, contract: int, helper: int): bool = (body + contract + helper) % 2 == 0

  pure def keyOf(s: ProofCache, bugs: Bugs): Key = {
    body: if (bugs.keyOmitsBody) 0 else s.body,
    contract: s.calleeContract,
    helper: if (bugs.keyOmitsCallee) 0 else s.helper,
  }

  pure def truthNow(s: ProofCache): bool = truthOf(s.body, s.calleeContract, s.helper)
}
