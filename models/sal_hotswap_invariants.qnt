module sal_hotswap_invariants {
  import sal_hotswap_machine.* from "./sal_hotswap_machine"
  import sal_hotswap_types.* from "./sal_hotswap_types"

  val InvNoCodeUseAfterFree = store.activeCalls.keys().forall(callId => {
    val call = store.activeCalls.get(callId)
    if (call.codeId.in(store.liveCodes.keys())) {
      val page = store.liveCodes.get(call.codeId)
      not(call.codeId.in(store.freedCodes)) and page.epoch == call.epoch and page.sym == call.sym
    } else false
  })

  val InvDispatchAlwaysLive = and {
    store.liveCodes.keys().intersect(store.freedCodes) == Set(),
    store.dispatch.keys().forall(sym => {
      val entry = store.dispatch.get(sym)
      if (entry.codeId.in(store.liveCodes.keys())) {
        val page = store.liveCodes.get(entry.codeId)
        page.sym == sym and page.abiHash == entry.abiHash and page.epoch == entry.epoch
      } else false
    }),
  }

  val InvEpochPinsExact = and {
    store.liveCodes.keys().forall(codeId =>
      store.liveCodes.get(codeId).epoch.in(store.epochPins.keys())
    ),
    store.activeCalls.keys().forall(callId =>
      store.activeCalls.get(callId).epoch.in(store.epochPins.keys())
    ),
    store.epochPins.keys().forall(epoch =>
      store.epochPins.get(epoch) == countEpochPins(store, epoch)
    ),
  }

  val InvStagedRollbackClean = and {
    store.liveCodes.keys().exclude(stagedCodeIds(store)).forall(codeId => {
      val page = store.liveCodes.get(codeId)
      page.abiHash == store.dispatch.get(page.sym).abiHash
    }),
    match before.staged {
      | None => true
      | Some(s) => outcome == AbiMismatch implies and {
          store.staged == None,
          not(s.codeId.in(store.liveCodes.keys())),
          not(s.epoch.in(store.epochPins.keys())),
          store.epochPins == before.epochPins.keys().exclude(Set(s.epoch))
            .mapBy(ep => before.epochPins.get(ep)),
          store.nextCodeId == before.nextCodeId - 1,
          store.nextCodeId == s.codeId,
          store.nextEpoch == before.nextEpoch - 1,
          store.nextEpoch == s.epoch,
        }
    },
    match store.staged {
      | None => true
      | Some(s) =>
          if (s.codeId.in(store.liveCodes.keys())) {
            not(s.codeId.in(store.freedCodes)) and
            store.liveCodes.get(s.codeId) == { sym: s.sym, abiHash: s.abiHash, epoch: s.epoch }
          } else false
    },
  }

  val InvAtomicRollback =
    (outcome == OutOfMemory or outcome == RetireBlocked) implies store == before

  val InvLinearMustConserved = {
    val activeMusts = store.activeCalls.keys().map(callId => store.activeCalls.get(callId).mustId)
    val allMusts = store.liveMusts.union(store.spentMusts)
    and {
      store.liveMusts == activeMusts,
      activeMusts.size() == store.activeCalls.keys().size(),
      store.liveMusts.intersect(store.spentMusts) == Set(),
      allMusts.size() == store.nextCallId,
      allMusts.forall(id => 0 <= id and id < store.nextCallId),
    }
  }

  val InvAbiPreserved = store.dispatch.keys().forall(sym =>
    store.dispatch.get(sym).abiHash == initialStore.dispatch.get(sym).abiHash
  )

  val InvCodeCapacityBound = store.liveCodes.keys().size() <= store.codeCap

  val InvMonotonicFreedCodes = before.freedCodes.subseteq(store.freedCodes)

  val InvAll = and {
    InvNoCodeUseAfterFree, InvDispatchAlwaysLive, InvEpochPinsExact,
    InvStagedRollbackClean, InvAtomicRollback, InvLinearMustConserved,
    InvAbiPreserved, InvCodeCapacityBound, InvMonotonicFreedCodes,
  }
}
