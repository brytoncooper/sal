module sal_dst_invariants {
  import sal_dst_types.* from "./sal_dst_types"
  import sal_dst_machine.* from "./sal_dst_machine"

  val executions = dst.executedLog.indices().map(index => dst.executedLog[index])

  val InvNoDuplicateExecution = executions.map(event => event.txId).size() == dst.executedLog.length()

  val InvMonotonicClock = and {
    dst.actors.keys().forall(id => dst.actors.get(id).clock >= before.actors.get(id).clock),
    match delivery {
      | NoDelivery => true
      | Delivered(message) =>
        dst.actors.get(message.receiver).clock >=
          receivedClock(before.actors.get(message.receiver).clock, message.sentClock)
    },
  }

  val InvMustNoDoubleSpend = {
    val executedTickets = executions.map(event => { txId: event.txId, receiver: event.actor })
    val pendingTickets = dst.actors.keys().map(id => dst.actors.get(id).inbox).flatten()
    and {
      executedTickets == dst.spentTickets,
      dst.spentTickets.size() == dst.executedLog.length(),
      executedTickets.forall(ticket =>
        ticket.txId >= 0 and ticket.txId < dst.nextTxId and ticket.in(dst.mintedTickets)
      ),
      pendingTickets == dst.mintedTickets.exclude(dst.spentTickets),
      dst.actors.keys().forall(id => dst.actors.get(id).inbox.forall(ticket => ticket.receiver == id)),
    }
  }

  val InvCrashPreservesDurableState = dst.actors.keys().forall(id => {
    val committed = executions.filter(event => event.actor == id).map(event => event.txId)
    val processed = dst.actors.get(id).processed
    before.actors.get(id).processed.subseteq(processed) and processed == committed
  })

  val InvCrashedActorSilent = and {
    match delivery {
      | NoDelivery => true
      | Delivered(m) =>
        not(before.actors.get(m.receiver).crashed) and not(dst.actors.get(m.receiver).crashed)
    },
    dst.actors.keys().forall(id =>
      (before.actors.get(id).crashed and dst.actors.get(id).crashed) implies and {
        dst.actors.get(id).clock == before.actors.get(id).clock,
        dst.actors.get(id).processed == before.actors.get(id).processed,
      }
    ),
  }

  val InvAll = and {
    InvNoDuplicateExecution, InvMonotonicClock, InvMustNoDoubleSpend,
    InvCrashPreservesDurableState, InvCrashedActorSilent,
  }
}
