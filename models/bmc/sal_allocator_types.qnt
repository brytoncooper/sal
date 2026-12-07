module sal_allocator_types {
  pure val MAX_BLOCKS = 3
  pure val MAX_SCOPES = 4
  pure val MAX_BORROWS = 6
  // At most one local is added per step, so this also covers every depth-5 trace.
  pure val MAX_LOCALS = 5
  pure val LOCAL_SLOTS = Set(0, 1, 2, 3, 4)
  pure val REVERSE_LOCAL_SLOTS = [4, 3, 2, 1, 0]
  pure val BLOCK_SLOTS = Set(0, 1, 2)
  pure val BORROW_SLOTS = Set(0, 1, 2, 3, 4, 5)

  type Block = { live: bool, id: int, rc: int, value: int }
  // block stores a physical block slot. The block's id is its logical generation.
  type Local = { frame: int, root: int, block: int, mustConsume: bool }
  type Mode = Read | Edit
  type Borrow = { root: int, mode: Mode }
  type Outcome = Ok | OutOfMemory | AliasedBorrow

  type Budget = {
    blocks: int -> Block,
    freedIds: Set[int],
    nextBlockId: int,
    nextRoot: int,
    scopeCount: int,
    locals: int -> Local,
    localCount: int,
    borrows: int -> Borrow,
    borrowCount: int,
    oomCount: int,
    doubleFreeCount: int,
  }

  pure val emptyBlock: Block = { live: false, id: 0, rc: 0, value: 0 }
  pure val emptyLocal: Local = { frame: 0, root: 0, block: 0, mustConsume: false }
  pure val emptyBorrow: Borrow = { root: 0, mode: Read }
  pure val emptyBudget: Budget = {
    blocks: BLOCK_SLOTS.mapBy(_ => emptyBlock),
    freedIds: Set(), nextBlockId: 0, nextRoot: 0,
    scopeCount: 0, locals: LOCAL_SLOTS.mapBy(_ => emptyLocal), localCount: 0,
    borrows: BORROW_SLOTS.mapBy(_ => emptyBorrow), borrowCount: 0,
    oomCount: 0, doubleFreeCount: 0,
  }

  pure def liveSlots(budget: Budget): Set[int] =
    BLOCK_SLOTS.filter(i => budget.blocks.get(i).live)

  pure def liveIds(budget: Budget): Set[int] =
    liveSlots(budget).map(i => budget.blocks.get(i).id)

  pure def visibleSlots(budget: Budget): Set[int] =
    LOCAL_SLOTS.filter(i => i < budget.localCount)

  pure def localAt(budget: Budget, slot: int): Local = budget.locals.get(slot)

  // The occupied prefix is in frame/declaration order, including after a move.
  pure def appendLocal(budget: Budget, local: Local): Budget = {
    ...budget,
    locals: budget.locals.set(budget.localCount, local.with("frame", budget.scopeCount - 1)),
    localCount: budget.localCount + 1,
  }

  pure def replaceLocal(budget: Budget, slot: int, local: Local): Budget =
    budget.with("locals", budget.locals.set(slot, local))

  pure def removeLocal(budget: Budget, slot: int): Budget = {
    ...budget,
    locals: LOCAL_SLOTS.mapBy(i =>
      if (i >= budget.localCount - 1) emptyLocal
      else if (i >= slot) localAt(budget, i + 1)
      else localAt(budget, i)
    ),
    localCount: budget.localCount - 1,
  }

  pure def borrowConflict(first: Borrow, second: Borrow): bool =
    first.root == second.root and (first.mode == Edit or second.mode == Edit)

  pure def isBorrowed(budget: Budget, root: int): bool =
    BORROW_SLOTS.exists(i => i < budget.borrowCount and budget.borrows.get(i).root == root)

  pure def isReadBorrowed(budget: Budget, root: int): bool =
    BORROW_SLOTS.exists(i => {
      val borrow = budget.borrows.get(i)
      i < budget.borrowCount and borrow.root == root and borrow.mode == Read
    })
  pure def compatibleBorrows(budget: Budget, first: Borrow, second: Borrow): bool =
    not(borrowConflict(first, second)) and BORROW_SLOTS.forall(i => {
      val active = budget.borrows.get(i)
      i < budget.borrowCount implies not(borrowConflict(active, first) or borrowConflict(active, second))
    })

  pure def pushBorrows(budget: Budget, first: Borrow, second: Borrow): Budget = {
    val count = budget.borrowCount
    { ...budget, borrows: budget.borrows.set(count, first).set(count + 1, second), borrowCount: count + 2 }
  }

  pure def popBorrows(budget: Budget): Budget = {
    val keep = budget.borrowCount - 2
    { ...budget, borrows: budget.borrows.set(keep, emptyBorrow).set(keep + 1, emptyBorrow), borrowCount: keep }
  }
}
