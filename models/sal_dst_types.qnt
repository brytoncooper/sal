module sal_dst_types {
  type Ticket = { txId: int, receiver: int }
  type Actor = { clock: int, crashed: bool, processed: Set[int], inbox: Set[Ticket] }
  type Message = { txId: int, sender: int, receiver: int, sentClock: int, mustTicket: Ticket }
  type Execution = { actor: int, txId: int }
  type Delivery = NoDelivery | Delivered(Message)
  type Dst = {
    actors: int -> Actor,
    network: int -> Message,
    executedLog: List[Execution],
    mintedTickets: Set[Ticket],
    spentTickets: Set[Ticket],
    nextTxId: int,
    nextEnvelopeId: int,
  }

  pure val idleActor: Actor = { clock: 0, crashed: false, processed: Set(), inbox: Set() }

  pure val initialDst: Dst = {
    actors: Set(0, 1, 2).mapBy(_ => idleActor),
    network: Map(),
    executedLog: [],
    mintedTickets: Set(),
    spentTickets: Set(),
    nextTxId: 0,
    nextEnvelopeId: 0,
  }

  pure def liveActors(state: Dst): Set[int] =
    state.actors.keys().filter(id => not(state.actors.get(id).crashed))

  pure def enqueue(state: Dst, message: Message): Dst = {
    ...state,
    network: state.network.put(state.nextEnvelopeId, message),
    nextEnvelopeId: state.nextEnvelopeId + 1,
  }

  pure def removeEnvelope(state: Dst, id: int): int -> Message =
    state.network.keys().exclude(Set(id)).mapBy(other => state.network.get(other))

  pure def receivedClock(oldClock: int, sentClock: int): int =
    (if (oldClock >= sentClock) oldClock else sentClock) + 1
}
