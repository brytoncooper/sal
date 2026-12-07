module sal_dst_machine {
  import sal_dst_types.* from "./sal_dst_types"

  var dst: Dst
  var before: Dst
  var delivery: Delivery

  action init = all { dst' = initialDst, before' = initialDst, delivery' = NoDelivery }

  action recordDstState(nextState: Dst, received: Delivery): bool =
    all { dst' = nextState, before' = dst, delivery' = received }

  action disabled = all { false, recordDstState(dst, NoDelivery) }

  action sendRequest(sender: int, receiver: int): bool =
    if (sender == receiver or dst.actors.get(sender).crashed) disabled else {
      val txId = dst.nextTxId
      val ticket = { txId: txId, receiver: receiver }
      val sentClock = dst.actors.get(sender).clock + 1
      val message = { txId: txId, sender: sender, receiver: receiver, sentClock: sentClock, mustTicket: ticket }
      // The destination inbox owns the pending ticket. Envelope copies carry its ID.
      val actors = dst.actors.setBy(sender, actor => { ...actor, clock: sentClock })
        .setBy(receiver, actor => { ...actor, inbox: actor.inbox.union(Set(ticket)) })
      recordDstState(enqueue({
        ...dst, actors: actors, mintedTickets: dst.mintedTickets.union(Set(ticket)), nextTxId: txId + 1,
      }, message), NoDelivery)
    }

  action deliverMessage(id: int, skipDedupBug: bool): bool = {
    val message = dst.network.get(id)
    val receiver = dst.actors.get(message.receiver)
    if (receiver.crashed) disabled else {
      val ticket = message.mustTicket
      val alreadyProcessed = message.txId.in(receiver.processed)
      val execute = if (alreadyProcessed) skipDedupBug else ticket.in(receiver.inbox)
      val updated = { ...receiver, clock: receivedClock(receiver.clock, message.sentClock) }
      val received = if (execute) {
        ...updated, processed: receiver.processed.union(Set(message.txId)),
        inbox: receiver.inbox.exclude(Set(ticket)),
      } else updated
      recordDstState({
        ...dst,
        actors: dst.actors.set(message.receiver, received),
        network: removeEnvelope(dst, id),
        executedLog: if (execute) dst.executedLog.append({ actor: message.receiver, txId: message.txId })
          else dst.executedLog,
        spentTickets: if (execute) dst.spentTickets.union(Set(ticket)) else dst.spentTickets,
      }, Delivered(message))
    }
  }

  action duplicateMessage(id: int): bool = recordDstState(enqueue(dst, dst.network.get(id)), NoDelivery)

  action dropMessage(id: int): bool =
    recordDstState({ ...dst, network: removeEnvelope(dst, id) }, NoDelivery)

  action setCrashed(id: int, crashed: bool): bool =
    if (dst.actors.get(id).crashed == crashed) disabled else {
      val actors = dst.actors.setBy(id, actor => { ...actor, crashed: crashed })
      recordDstState({ ...dst, actors: actors }, NoDelivery)
    }

  action crashActor(id: int): bool = setCrashed(id, true)
  action restartActor(id: int): bool = setCrashed(id, false)

  action skewClock(id: int, offset: int): bool =
    if (offset <= 0 or dst.actors.get(id).crashed) disabled else {
      val actors = dst.actors.setBy(id, actor => { ...actor, clock: actor.clock + offset })
      recordDstState({ ...dst, actors: actors }, NoDelivery)
    }

  action chooseSend =
    if (liveActors(dst) == Set()) disabled else {
      nondet sender = liveActors(dst).oneOf()
      nondet receiver = dst.actors.keys().exclude(Set(sender)).oneOf()
      sendRequest(sender, receiver)
    }

  action chooseNetworkFault(skipDedupBug: bool): bool =
    if (dst.network.keys() == Set()) disabled else {
      // Arbitrary envelope selection permits reordering.
      nondet id = dst.network.keys().oneOf()
      any { deliverMessage(id, skipDedupBug), duplicateMessage(id), dropMessage(id) }
    }

  action chooseActorFault = {
    nondet id = dst.actors.keys().oneOf()
    nondet offset = Set(1, 3).oneOf()
    any { crashActor(id), restartActor(id), skewClock(id, offset) }
  }

  action stepDstWith(skipDedupBug: bool): bool = any {
    chooseSend, chooseNetworkFault(skipDedupBug), chooseActorFault,
  }
}
