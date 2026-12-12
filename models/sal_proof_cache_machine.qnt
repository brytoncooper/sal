module sal_proof_cache_machine {
  import sal_proof_cache_types.* from "./sal_proof_cache_types"

  var pc: ProofCache

  pure val noUse: Use = { valid: false, proved: false, truth: false, authentic: false }

  action init = pc' = {
    body: 0, calleeBody: 0, calleeContract: 0, helper: 0, cache: Map(), lastUse: noUse,
    exported: false, internalProved: false, elided: false, faultReached: false,
    nextId: 0, cur: NONE, queries: Map(), pending: Set(), pipe: [],
    accepted: { valid: false, proved: false, truth: false },
  }

  // ---- Edits (each one a new program version) ----
  action editBody(v: int): bool = pc' = { ...pc, body: v }
  action editCalleeBody(v: int): bool = pc' = { ...pc, calleeBody: v }
  action editCalleeContract(v: int): bool = pc' = { ...pc, calleeContract: v }
  action editHelper(v: int): bool = pc' = { ...pc, helper: v }

  // ---- Proof cache ----

  // A fresh proof: the verdict is the truth, stored under the key with a valid HMAC tag.
  action prove(bugs: Bugs): bool = pc' = {
    ...pc,
    cache: pc.cache.put(keyOf(pc, bugs), { proved: truthNow(pc), authentic: true }),
    lastUse: { valid: true, proved: truthNow(pc), truth: truthNow(pc), authentic: true },
  }

  pure def usable(s: ProofCache, bugs: Bugs): bool =
    keyOf(s, bugs).in(s.cache.keys()) and (s.cache.get(keyOf(s, bugs)).authentic or bugs.acceptForged)

  // A hit is reused; a miss or a rejected (bad tag) entry is re-proved.
  action lookup(bugs: Bugs): bool =
    if (usable(pc, bugs)) pc' = {
      ...pc,
      lastUse: {
        valid: true, proved: pc.cache.get(keyOf(pc, bugs)).proved, truth: truthNow(pc),
        authentic: pc.cache.get(keyOf(pc, bugs)).authentic,
      },
    }
    else prove(bugs)

  // Anyone with write access to the cache directory plants a "proved" entry (no valid tag).
  action forge(bugs: Bugs): bool = pc' = {
    ...pc, cache: pc.cache.put(keyOf(pc, bugs), { proved: true, authentic: false }),
  }

  // ---- Contract-check elision ----

  // Changing the `--entry` set invalidates the previous artifact.
  action setExport(e: bool): bool = pc' = { ...pc, exported: e, elided: false }
  action proveCallSites: bool = pc' = { ...pc, internalProved: true }
  action build(bugs: Bugs): bool = all {
    pc.internalProved,
    pc' = { ...pc, elided: not(pc.exported) or bugs.elideExported },
  }
  // An external caller of an export passes an argument violating `requires`: the checked build
  // traps cleanly, an elided one runs the body on it.
  action badCall: bool = all {
    pc.exported,
    pc' = { ...pc, faultReached: pc.faultReached or pc.elided },
  }

  // ---- Solver worker protocol ----

  action ask(t: bool): bool = all {
    pc.cur == NONE, pc.nextId < MAX_IDS,
    pc' = {
      ...pc, cur: pc.nextId, nextId: pc.nextId + 1,
      queries: pc.queries.put(pc.nextId, t), pending: pc.pending.union(Set(pc.nextId)),
    },
  }
  // The solver answers some outstanding query (possibly one we already gave up on).
  action solverReply(id: int): bool = all {
    id.in(pc.pending),
    pc' = {
      ...pc, pending: pc.pending.exclude(Set(id)),
      pipe: pc.pipe.append({ id: id, unsat: pc.queries.get(id) }),
    },
  }
  // A timed-out query kills and restarts the worker (its late answer can never be read).
  action timeout(bugs: Bugs): bool = all {
    pc.cur != NONE,
    pc' = if (bugs.trustUnframed) { ...pc, cur: NONE }
      else { ...pc, cur: NONE, pending: Set(), pipe: [] },
  }
  action readHead(bugs: Bugs): bool =
    if (pc.pipe[0].id == pc.cur or bugs.trustUnframed) pc' = {
      ...pc, pipe: pc.pipe.tail(), cur: NONE,
      accepted: { valid: true, proved: pc.pipe[0].unsat, truth: pc.queries.get(pc.cur) },
    }
    else pc' = { ...pc, pipe: pc.pipe.tail() }
  action read(bugs: Bugs): bool = all { pc.cur != NONE, pc.pipe.length() > 0, readHead(bugs) }
}
