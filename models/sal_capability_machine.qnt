module sal_capability_machine {
  import sal_capability_types.* from "./sal_capability_types"

  var sandbox: Sandbox

  pure val initialSandbox: Sandbox = {
    manifests: initialManifests,
    nextTokenId: 1,
    mintedTokens: Set(),
    liveTokens: Set(),
    spentTokens: Set(),
    emittedLog: [],
  }

  action init = sandbox' = initialSandbox

  action mintToken(moduleId: str, capability: Capability): bool = {
    val token = { tokenId: sandbox.nextTokenId, moduleId: moduleId, capability: capability }
    sandbox' = {
      ...sandbox,
      nextTokenId: sandbox.nextTokenId + 1,
      mintedTokens: sandbox.mintedTokens.union(Set(token)),
      liveTokens: sandbox.liveTokens.union(Set(token)),
    }
  }

  action runPureCompute(moduleId: str): bool = all {
    effectBudgets.get(moduleId) == Set(),
    sandbox' = sandbox,
  }

  pure def decideHostCall(state: Sandbox, request: CallRequest): Decision = {
    val capability = request.capability
    if (and {
      capability.effect.in(effectBudgets.get(request.moduleId)),
      capability.in(state.manifests.get(request.moduleId)),
      not(capability.effect.in(sinkEffects) and request.payload == Secret),
      not(requiresToken(request)) or tokenFor(request).in(state.liveTokens),
    }) Allowed else Denied
  }

  action attemptHostCall(request: CallRequest): bool = hostCallWithRemoval(request, true)

  // Only the negative model disables removal from the live set.
  action hostCallWithRemoval(request: CallRequest, removeUsedToken: bool): bool =
    if (decideHostCall(sandbox, request) == Denied) {
      sandbox' = sandbox
    } else {
      val token = Set(tokenFor(request))
      val event = { request: request, manifestAtInvocation: sandbox.manifests.get(request.moduleId) }
      sandbox' = {
        ...sandbox,
        liveTokens: if (requiresToken(request) and removeUsedToken)
          sandbox.liveTokens.exclude(token) else sandbox.liveTokens,
        spentTokens: if (requiresToken(request))
          sandbox.spentTokens.union(token) else sandbox.spentTokens,
        emittedLog: sandbox.emittedLog.append(event),
      }
    }

  action revokeManifest(moduleId: str, capability: Capability): bool =
    sandbox' = {
      ...sandbox,
      manifests: sandbox.manifests.setBy(moduleId, manifest => manifest.exclude(Set(capability))),
    }

  action expireToken(tokenId: int): bool = sandbox' = {
    ...sandbox,
    liveTokens: sandbox.liveTokens.filter(token => token.tokenId != tokenId),
  }

  action chooseHostCallWith(removeUsedToken: bool): bool = {
    nondet moduleId = moduleIds.oneOf()
    nondet capability = capabilities.union(Set(unlistedLogAction)).oneOf()
    nondet payload = heldPayloads.oneOf()
    nondet tokenId = 0.to(sandbox.nextTokenId).oneOf()
    hostCallWithRemoval(
      { moduleId: moduleId, capability: capability, payload: payload, maybeTokenId: tokenId },
      removeUsedToken
    )
  }

  action chooseMint = {
    nondet moduleId = moduleIds.oneOf()
    nondet capability = privilegedCapabilities.oneOf()
    mintToken(moduleId, capability)
  }

  action chooseRevocation = {
    nondet moduleId = moduleIds.oneOf()
    nondet capability = capabilities.oneOf()
    revokeManifest(moduleId, capability)
  }

  action chooseExpiration = {
    nondet tokenId = 0.to(sandbox.nextTokenId).oneOf()
    expireToken(tokenId)
  }

  action stepSandboxWith(removeUsedToken: bool): bool = any {
    chooseHostCallWith(removeUsedToken),
    chooseMint,
    chooseRevocation,
    chooseExpiration,
    runPureCompute("pure"),
  }

  action stepSandbox = stepSandboxWith(true)
}
