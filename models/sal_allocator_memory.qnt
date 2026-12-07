module sal_allocator_memory {
  import sal_allocator_types.* from "./sal_allocator_types"

  pure def newBlock(budget: Budget, value: int): Budget = {
    // Each fresh ID is the logical generation of an allocation, even after release.
    { ...budget,
      liveBlocks: budget.liveBlocks.put(budget.nextBlockId, { rc: 1, value: value }),
      nextBlockId: budget.nextBlockId + 1,
    }
  }

  pure def newLocal(budget: Budget, block: int, mustConsume: bool): Budget =
    appendLocal(budget.with("nextRoot", budget.nextRoot + 1),
      { root: budget.nextRoot, block: block, mustConsume: mustConsume })

  pure def allocate(budget: Budget, mustConsume: bool): Budget =
    newLocal(newBlock(budget, 0), budget.nextBlockId, mustConsume)

  pure def cloneIntoTop(budget: Budget, local: Local): Budget = {
    val block = budget.liveBlocks.get(local.block)
    val shared = budget.liveBlocks.set(local.block, block.with("rc", block.rc + 1))
    newLocal(budget.with("liveBlocks", shared), local.block, false)
  }

  pure def release(budget: Budget, id: int): Budget = {
    val blocks = budget.liveBlocks
    if (not(blocks.keys().contains(id)))
      budget.with("doubleFreeCount", budget.doubleFreeCount + 1)
    else {
      val block = blocks.get(id)
      if (block.rc > 1)
        budget.with("liveBlocks", blocks.set(id, block.with("rc", block.rc - 1)))
      else
        { ...budget,
          liveBlocks: blocks.keys().exclude(Set(id)).mapBy(remaining => blocks.get(remaining)),
          freedIds: budget.freedIds.union(Set(id)),
        }
    }
  }

  pure def mutate(budget: Budget, slot: Slot): Budget = {
    val local = localAt(budget, slot)
    val block = budget.liveBlocks.get(local.block)
    val updatedValue = block.value + 1
    if (block.rc == 1)
      budget.with("liveBlocks", budget.liveBlocks.set(local.block, block.with("value", updatedValue)))
    else {
      val copied = newBlock(budget, updatedValue)
      replaceLocal(release(copied, local.block), slot, local.with("block", budget.nextBlockId))
    }
  }

  pure def exitingLocals(budget: Budget, depth: int): List[Local] =
    budget.frames.slice(budget.frames.length() - depth, budget.frames.length())
      .foldl([], (locals, frame) => locals.concat(frame))

  pure def canUnwind(budget: Budget, depth: int): bool = {
    val active = borrowedRoots(budget)
    exitingLocals(budget, depth).select(local =>
      local.mustConsume or local.root.in(active)
    ).length() == 0
  }

  pure def unwind(budget: Budget, depth: int): Budget = {
    val keep = budget.frames.length() - depth
    val popped = budget.with("frames", budget.frames.slice(0, keep))
    // Visit the innermost frame and its last-declared local first.
    val locals = exitingLocals(budget, depth)
    range(0, locals.length()).foldl(popped, (remaining, offset) =>
      release(remaining, locals[locals.length() - 1 - offset].block))
  }
}
