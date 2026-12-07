module sal_allocator_invariants {
  import sal_allocator_types.* from "./sal_allocator_types"
  import sal_allocator_machine.* from "./sal_allocator_machine"

  val InvBoundedCapacity = and {
    liveSlots(budget).size() <= MAX_BLOCKS,
    if (outcome == OutOfMemory) and {
      liveSlots(before).size() == MAX_BLOCKS,
      budget == before.with("oomCount", before.oomCount + 1),
    } else budget.oomCount == before.oomCount,
  }

  val InvExactRefcounts =
    BLOCK_SLOTS.forall(block => budget.blocks.get(block).live implies {
      val count = LOCAL_SLOTS.fold(0, (sum, i) =>
        sum + (if (i < budget.localCount and localAt(budget, i).block == block) 1 else 0))
      count > 0 and budget.blocks.get(block).rc == count
    })

  val InvNoUseAfterFreeNoDoubleFree = {
    val live = liveSlots(budget)
    and {
      live.size() + budget.freedIds.size() == budget.nextBlockId,
      budget.freedIds.forall(id => 0 <= id and id < budget.nextBlockId),
      BLOCK_SLOTS.forall(i => {
        val block = budget.blocks.get(i)
        block.live implies and {
          0 <= block.id and block.id < budget.nextBlockId,
          not(block.id.in(budget.freedIds)),
          BLOCK_SLOTS.forall(j => {
            val other = budget.blocks.get(j)
            (j > i and other.live) implies block.id != other.id
          }),
        }
      }),
      LOCAL_SLOTS.forall(i => {
        val local = localAt(budget, i)
        i < budget.localCount implies and {
          budget.blocks.get(local.block).live,
          0 <= local.root and local.root < budget.nextRoot,
          LOCAL_SLOTS.forall(j =>
            (j > i and j < budget.localCount) implies local.root != localAt(budget, j).root),
        }
      }),
      budget.doubleFreeCount == 0,
    }
  }

  val InvZeroLeaksAtTopLevel =
    budget.scopeCount == 0 implies liveSlots(budget).size() == 0

  val InvNoAliasedEdit = {
    val roots = visibleSlots(budget).map(i => localAt(budget, i).root)
    and {
      BORROW_SLOTS.forall(i => i < budget.borrowCount implies {
        val first = budget.borrows.get(i)
        and {
          roots.contains(first.root),
          BORROW_SLOTS.forall(j => (i < j and j < budget.borrowCount) implies {
            val second = budget.borrows.get(j)
            first.root != second.root or (first.mode == Read and second.mode == Read)
          }),
        }
      }),
      outcome == AliasedBorrow implies budget == before,
    }
  }

  val InvCowValueIsolation =
    BLOCK_SLOTS.forall(i => {
      val old = before.blocks.get(i)
      val current = budget.blocks.get(i)
      (old.live and current.live and old.id == current.id and old.rc > 1) implies
        current.value == old.value
    })

  val InvMustUnique =
    visibleSlots(budget).forall(i => {
      val local = localAt(budget, i)
      val block = budget.blocks.get(local.block)
      local.mustConsume implies (block.live and block.rc == 1)
    })

  val InvAll = and {
    InvBoundedCapacity, InvExactRefcounts, InvNoUseAfterFreeNoDoubleFree,
    InvZeroLeaksAtTopLevel, InvNoAliasedEdit, InvCowValueIsolation, InvMustUnique,
  }
}
