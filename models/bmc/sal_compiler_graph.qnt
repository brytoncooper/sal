module sal_compiler_graph {
  import sal_compiler_types.* from "./sal_compiler_types"

  pure def refBits(refs: Set[SymId]): Refs =
    { s0: S0.in(refs), s1: S1.in(refs), s2: S2.in(refs) }

  pure def hasRef(refs: Refs, target: SymId): bool = match target {
    | S0 => refs.s0
    | S1 => refs.s1
    | S2 => refs.s2
  }

  pure def hasCycle(syms: SymId -> SymbolDef): bool = {
    val a = syms.get(S0).refs
    val b = syms.get(S1).refs
    val c = syms.get(S2).refs
    or {
      a.s0, b.s1, c.s2,
      a.s1 and b.s0, a.s2 and c.s0, b.s2 and c.s1,
      a.s1 and b.s2 and c.s0, a.s2 and c.s1 and b.s0,
    }
  }

  // A path to another vertex can drop cycles and use at most one intermediate.
  // A positive-length path back to the start is a cycle of length 1, 2, or 3.
  pure def reachableFrom(syms: SymId -> SymbolDef, start: SymId): Set[SymId] = {
    val a = syms.get(S0).refs
    val b = syms.get(S1).refs
    val c = syms.get(S2).refs
    val reached = match start {
      | S0 => {
        s0: a.s0 or (a.s1 and b.s0) or (a.s2 and c.s0)
          or (a.s1 and b.s2 and c.s0) or (a.s2 and c.s1 and b.s0),
        s1: a.s1 or (a.s2 and c.s1),
        s2: a.s2 or (a.s1 and b.s2),
      }
      | S1 => {
        s0: b.s0 or (b.s2 and c.s0),
        s1: b.s1 or (b.s0 and a.s1) or (b.s2 and c.s1)
          or (b.s0 and a.s2 and c.s1) or (b.s2 and c.s0 and a.s1),
        s2: b.s2 or (b.s0 and a.s2),
      }
      | S2 => {
        s0: c.s0 or (c.s1 and b.s0),
        s1: c.s1 or (c.s0 and a.s1),
        s2: c.s2 or (c.s0 and a.s2) or (c.s1 and b.s2)
          or (c.s0 and a.s1 and b.s2) or (c.s1 and b.s0 and a.s2),
      }
    }
    ALL_SYMS.filter(s => hasRef(reached, s))
  }

  pure def directCallers(syms: SymId -> SymbolDef, target: SymId): Set[SymId] =
    ALL_SYMS.filter(caller => hasRef(syms.get(caller).refs, target))

  pure def readySymbols(state: Scheduler): Set[SymId] =
    state.pendingWork.filter(s => {
      val refs = state.symbols.get(s).refs
      not(or {
        refs.s0 and S0.in(state.pendingWork),
        refs.s1 and S1.in(state.pendingWork),
        refs.s2 and S2.in(state.pendingWork),
      })
    })
  pure def publishedSymbols(state: Scheduler): Set[SymId] =
    ALL_SYMS.filter(s => state.published.get(s).rev >= 0)

  pure def occupiedCacheSlots(state: Scheduler): Set[int] =
    CACHE_SLOTS.filter(i => i < state.cacheSize)

  pure def cacheSlot(state: Scheduler, key: ContentKey): int =
    CACHE_SLOTS.fold(-1, (found, i) =>
      if (i < state.cacheSize and state.cache.get(i).key == key) i else found)

  pure def storeArtifact(state: Scheduler, art: Artifact): Scheduler = {
    val found = cacheSlot(state, art.key)
    if (found >= 0) state.with("cache", state.cache.set(found, art))
    else { ...state, cache: state.cache.set(state.cacheSize, art), cacheSize: state.cacheSize + 1 }
  }
}
