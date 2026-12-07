module sal_dst_interleaving {
  import sal_dst_machine.* from "./sal_dst_machine"
  import sal_dst_invariants.* from "./sal_dst_invariants"

  action step = stepDstWith(false)

  run duplicateDeliveryAndRestartTest = init
    .then(sendRequest(0, 1))
    .then(duplicateMessage(0))
    .then(deliverMessage(0, false))
    .expect(and {
      InvAll,
      dst.actors.get(1).clock == 2,
      dst.executedLog == [{ actor: 1, txId: 0 }],
      dst.spentTickets == Set({ txId: 0, receiver: 1 }),
      dst.actors.get(1).inbox == Set(),
    })
    .then(crashActor(1))
    .expect(InvAll and dst.actors.get(1).crashed and dst.actors.get(1).processed == Set(0))
    .then(restartActor(1))
    .expect(InvAll and not(dst.actors.get(1).crashed) and dst.actors.get(1).clock == 2)
    .then(deliverMessage(1, false))
    .expect(and {
      InvAll,
      dst.actors.get(1).clock == 3,
      dst.actors.get(1).processed == Set(0),
      dst.executedLog == before.executedLog,
      dst.spentTickets == before.spentTickets,
      dst.network == Map(),
    })

  run reorderedMessagesAndClockSkewTest = init
    .then(sendRequest(0, 1))
    .then(skewClock(0, 3))
    .then(sendRequest(0, 1))
    .then(deliverMessage(1, false))
    .expect(InvAll and dst.actors.get(1).clock == 6)
    .then(skewClock(1, 3))
    .then(deliverMessage(0, false))
    .expect(and {
      InvAll,
      dst.actors.get(1).clock == 10,
      dst.executedLog == [{ actor: 1, txId: 1 }, { actor: 1, txId: 0 }],
    })

  run droppedEnvelopeKeepsTicketPendingTest = init
    .then(sendRequest(0, 1))
    .then(duplicateMessage(0))
    .then(dropMessage(0))
    .expect(and {
      InvAll,
      dst.network.keys() == Set(1),
      dst.actors.get(1).inbox == dst.mintedTickets,
      dst.spentTickets == Set(),
    })
    .then(deliverMessage(1, false))
    .expect(InvAll and dst.mintedTickets == dst.spentTickets and dst.network == Map())

  run pendingRequestSurvivesReceiverCrashTest = init
    .then(crashActor(1))
    .then(sendRequest(0, 1))
    .expect(InvAll and dst.actors.get(1).crashed and dst.actors.get(1).inbox == dst.mintedTickets)
    .then(restartActor(1))
    .then(deliverMessage(0, false))
    .expect(InvAll and dst.executedLog == [{ actor: 1, txId: 0 }])
}
