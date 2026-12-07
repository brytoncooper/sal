module sal_capability_invariants {
  import sal_capability_types.* from "./sal_capability_types"
  import sal_capability_machine.* from "./sal_capability_machine"

  val InvPureIsolation = sandbox.emittedLog.indices().forall(index => {
    val request = sandbox.emittedLog.nth(index).request
    effectBudgets.get(request.moduleId) != Set()
  })

  val InvManifestAuthority = and {
    moduleIds.forall(m => sandbox.manifests.get(m).subseteq(initialManifests.get(m))),
    sandbox.emittedLog.indices().forall(index => {
      val event = sandbox.emittedLog.nth(index)
      val request = event.request
      and {
        request.capability.effect.in(effectBudgets.get(request.moduleId)),
        request.capability.in(event.manifestAtInvocation),
        event.manifestAtInvocation.subseteq(initialManifests.get(request.moduleId)),
        sandbox.manifests.get(request.moduleId).subseteq(event.manifestAtInvocation),
      }
    }),
  }

  val InvLinearTokenNoReplay = {
    val privilegedIndices = sandbox.emittedLog.indices()
      .filter(index => requiresToken(sandbox.emittedLog.nth(index).request))
    val usedTokens = privilegedIndices.map(index => tokenFor(sandbox.emittedLog.nth(index).request))
    val usedIds = usedTokens.map(token => token.tokenId)
    val liveIds = sandbox.liveTokens.map(token => token.tokenId)
    val spentIds = sandbox.spentTokens.map(token => token.tokenId)
    and {
      usedTokens == sandbox.spentTokens,
      usedIds.size() == privilegedIndices.size(),
      usedTokens.forall(token =>
        token.tokenId > noToken and token.tokenId < sandbox.nextTokenId and token.in(sandbox.mintedTokens)),
      sandbox.liveTokens.subseteq(sandbox.mintedTokens),
      liveIds.intersect(spentIds) == Set(),
    }
  }

  val InvSecretNonFlow = sandbox.emittedLog.indices().forall(index => {
    val request = sandbox.emittedLog.nth(index).request
    not(request.capability.effect.in(sinkEffects) and request.payload == Secret)
  })

  val InvAll = and {
    InvPureIsolation, InvManifestAuthority, InvLinearTokenNoReplay, InvSecretNonFlow,
  }
}
