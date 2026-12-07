module sal_allocator_types {
  pure val MAX_BLOCKS = 3
  pure val MAX_SCOPES = 4
  pure val MAX_BORROWS = 6

  type Block = { rc: int, value: int }
  type Local = { root: int, block: int, mustConsume: bool }
  type Frame = List[Local]
  type Slot = { frame: int, index: int }
  type Mode = Read | Edit
  type Borrow = { root: int, mode: Mode }
  type Outcome = Ok | OutOfMemory | AliasedBorrow

  type Budget = {
    liveBlocks: int -> Block,
    freedIds: Set[int],
    nextBlockId: int,
    nextRoot: int,
    frames: List[Frame],
    borrows: List[Borrow],
    oomCount: int,
    doubleFreeCount: int,
  }

  pure val emptyBudget: Budget = {
    liveBlocks: Map(), freedIds: Set(), nextBlockId: 0, nextRoot: 0,
    frames: [], borrows: [], oomCount: 0, doubleFreeCount: 0,
  }

  pure def localAt(budget: Budget, slot: Slot): Local =
    budget.frames[slot.frame][slot.index]

  pure def allLocals(budget: Budget): List[Local] =
    budget.frames.foldl([], (locals, frame) => locals.concat(frame))

  pure def visibleSlots(budget: Budget): Set[Slot] =
    budget.frames.indices().map(frame =>
      budget.frames[frame].indices().map(index => { frame: frame, index: index })
    ).flatten()

  pure def top(budget: Budget): int = budget.frames.length() - 1

  pure def appendLocal(budget: Budget, local: Local): Budget = {
    val index = top(budget)
    budget.with("frames", budget.frames.replaceAt(index, budget.frames[index].append(local)))
  }

  pure def replaceLocal(budget: Budget, slot: Slot, local: Local): Budget =
    budget.with("frames", budget.frames.replaceAt(slot.frame,
      budget.frames[slot.frame].replaceAt(slot.index, local)))

  pure def removeLocal(budget: Budget, slot: Slot): Budget = {
    val frame = budget.frames[slot.frame]
    val remaining = frame.slice(0, slot.index).concat(frame.slice(slot.index + 1, frame.length()))
    budget.with("frames", budget.frames.replaceAt(slot.frame, remaining))
  }

  pure def disjointBorrows(borrows: List[Borrow]): bool =
    borrows.indices().forall(left => borrows.indices().forall(right =>
      left < right implies (
        borrows[left].root != borrows[right].root or
        (borrows[left].mode == Read and borrows[right].mode == Read)
      )
    ))

  pure def borrowedRoots(budget: Budget): Set[int] =
    budget.borrows.foldl(Set(), (roots, borrow) => roots.union(Set(borrow.root)))

  pure def isReadBorrowed(budget: Budget, root: int): bool =
    budget.borrows.select(borrow => borrow.root == root and borrow.mode == Read).length() > 0
}
