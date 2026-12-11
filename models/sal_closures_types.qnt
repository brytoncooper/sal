module sal_closures_types {
  // Phase 1.0.1: closures, structured cancellation of linear `must` resources,
  // compiler-derived `may_suspend` / higher-order effect polymorphism, and
  // task-scoped symbolic memory regions.

  type Mode = Read | Edit | Take
  type TaskStatus = Running | Done | Cancelled
  type RegionKind = Scratch | CallerResult | TaskScope

  type Closure = { id: int, task: int }
  type Capture = { closure: int, loc: int, mode: Mode }
  type Holding = { task: int, res: int }
  type MustCapture = { closure: int, res: int }
  type Transfer = { res: int, src: int, dst: int }

  type Region = { task: int, kind: RegionKind }
  type Alloc = { id: int, region: Region }
  type Ref = { holder: int, alloc: int }

  type FnSpec = { effects: Set[str], suspends: bool, higherOrder: bool }
  type Frame = { fn: str, cb: str, effects: Set[str], maySuspend: bool }
  type SuspendEvent = { frames: List[Frame] }
  type EffectEvent = { effect: str, frames: List[Frame] }

  // Each flag disables exactly one safety mechanism; only planted bug models set them.
  type Bugs = {
    aliasEdit: bool,
    leakOnCancel: bool,
    dropCbSuspend: bool,
    dropCbEffects: bool,
    regionEscape: bool,
    reclaimByCreator: bool,
  }

  pure val noBugs: Bugs = {
    aliasEdit: false, leakOnCancel: false, dropCbSuspend: false,
    dropCbEffects: false, regionEscape: false, reclaimByCreator: false,
  }

  type World = {
    status: int -> TaskStatus,
    reclaimed: Set[int],
    nextClosure: int,
    closures: Set[Closure],
    captures: Set[Capture],
    nextRes: int,
    minted: Set[int],
    held: Set[Holding],
    captured: Set[MustCapture],
    inTransit: Set[Transfer],
    consumed: List[int],
    finalized: List[int],
    stack: List[Frame],
    suspensions: List[SuspendEvent],
    effectLog: List[EffectEvent],
    nextAlloc: int,
    allocs: Set[Alloc],
    liveAllocs: Set[int],
    refs: Set[Ref],
  }

  // Static structured-concurrency task tree: 0 is the root task.
  pure val ROOT = 0
  pure val NO_TASK = -1
  pure val tasks = Set(0, 1, 2, 3)
  pure val parentOf: int -> int = Map(0 -> NO_TASK, 1 -> 0, 2 -> 0, 3 -> 1)
  pure val depthOf: int -> int = Map(0 -> 0, 1 -> 1, 2 -> 1, 3 -> 2)
  pure val locs = Set(0, 1, 2)
  pure val modes = Set(Read, Edit, Take)
  pure val MAX_CLOSURES = 6
  pure val MAX_RES = 5
  pure val MAX_ALLOCS = 7
  pure val MAX_STACK = 4
  pure val MAX_EVENTS = 4

  pure def childrenOf(t: int): Set[int] = tasks.filter(c => parentOf.get(c) == t)

  // Depth is bounded by the static tree height, so two unrolled hops suffice.
  pure def isAncestorOrSelf(a: int, t: int): bool = or {
    a == NO_TASK,
    a == t,
    parentOf.get(t) == a,
    parentOf.get(t) != NO_TASK and parentOf.get(parentOf.get(t)) == a,
  }

  pure def descendantsOrSelf(t: int): Set[int] = tasks.filter(d => d != NO_TASK and isAncestorOrSelf(t, d))

  // `scratch` is temporary (owned by the task itself); `result` is caller-owned and
  // `task_scope` is parent-owned, so both outlive the creating child task.
  pure def regionOwner(r: Region): int = match r.kind {
    | Scratch => r.task
    | CallerResult => parentOf.get(r.task)
    | TaskScope => parentOf.get(r.task)
  }


  pure def isWriteMode(m: Mode): bool = m == Edit or m == Take

  // MVS exclusivity over live captures of one location: shared `read`s, or one `edit`/`take`.
  pure def canCapture(existing: Set[Capture], loc: int, mode: Mode, bugs: Bugs): bool = {
    val onLoc = existing.filter(c => c.loc == loc)
    if (mode == Read) onLoc.forall(c => c.mode == Read)
    else if (mode == Edit and bugs.aliasEdit) true
    else onLoc == Set()
  }

  pure def countIn(xs: List[int], r: int): int = xs.select(x => x == r).length()
}
