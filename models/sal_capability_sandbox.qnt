module sal_capability_sandbox {
  import sal_capability_types.* from "./sal_capability_types"
  import sal_capability_machine.* from "./sal_capability_machine"
  import sal_capability_invariants.* from "./sal_capability_invariants"

  action step = stepSandbox

  pure def publicCall(moduleId: str, capability: Capability): CallRequest = {
    moduleId: moduleId, capability: capability, payload: Public, maybeTokenId: noToken,
  }

  pure val privilegedCall = { ...publicCall("worker", protectedAction), maybeTokenId: 1 }
  pure val spentToken = tokenFor(privilegedCall)
  pure val afterConsumption = {
    ...initialSandbox, nextTokenId: 2, mintedTokens: Set(spentToken), spentTokens: Set(spentToken),
    emittedLog: [{ request: privilegedCall, manifestAtInvocation: capabilities }],
  }

  action checkState(expected: Sandbox): bool = all { assert(InvAll and sandbox == expected), sandbox' = sandbox }
  action checkDenial(request: CallRequest): bool = all { assert(decideHostCall(sandbox, request) == Denied), attemptHostCall(request) }

  run pureRejectionTest =
    init.then(runPureCompute("pure"))
      .then(checkDenial(publicCall("pure", logMessage)))
      .then(checkState(initialSandbox))

  run manifestRejectionTest =
    init.then(checkDenial(publicCall("restricted", sendMessage)))
      .then(checkDenial(publicCall("worker", unlistedLogAction)))
      .then(checkState(initialSandbox))

  run effectBudgetRejectionTest =
    init.then(mintToken("restricted", protectedAction))
      .then(checkDenial({ ...privilegedCall, moduleId: "restricted" }))
      .then(checkState({
        ...initialSandbox, nextTokenId: 2,
        mintedTokens: Set({ ...spentToken, moduleId: "restricted" }),
        liveTokens: Set({ ...spentToken, moduleId: "restricted" }),
      }))

  run secretSinkRejectionTest =
    init.then(mintToken("worker", protectedAction))
      .then(mintToken("worker", otherProtectedAction))
      .then(checkDenial({ ...publicCall("worker", logMessage), payload: Secret }))
      .then(checkDenial({ ...publicCall("worker", sendMessage), payload: Secret }))
      .then(checkDenial({ ...publicCall("worker", writeOutput), payload: Secret }))
      .then(checkDenial({ ...privilegedCall, payload: Secret }))
      .then(checkDenial({ ...publicCall("worker", otherProtectedAction), maybeTokenId: 2, payload: Secret }))
      .then(checkState({
        ...initialSandbox, nextTokenId: 3,
        mintedTokens: Set(spentToken, { ...spentToken, tokenId: 2, capability: otherProtectedAction }),
        liveTokens: Set(spentToken, { ...spentToken, tokenId: 2, capability: otherProtectedAction }),
      }))

  run singleUseTokenTest =
    init.then(mintToken("worker", protectedAction))
      .then(attemptHostCall(privilegedCall))
      .then(checkState(afterConsumption))

  run secretNonSinkTest = {
    val request = { ...publicCall("worker", allocBuffer), payload: Secret }
    init.then(attemptHostCall(request))
      .then(checkState({
        ...initialSandbox, emittedLog: [{ request: request, manifestAtInvocation: capabilities }],
      }))
  }

  run replayRejectionTest =
    init.then(mintToken("worker", protectedAction))
      .then(attemptHostCall(privilegedCall)).then(checkDenial(privilegedCall))
      .then(checkState(afterConsumption))

  run forgedTokenRejectionTest =
    init.then(checkDenial(privilegedCall)).then(checkState(initialSandbox))

  run mismatchedTokenRejectionTest = {
    val wrongOwner = { ...spentToken, moduleId: "restricted" }
    val wrongAction = { ...spentToken, tokenId: 2, capability: otherProtectedAction }
    val wrongEffectCap = { ...protectedAction, effect: "hw" }
    val wrongEffect = { ...spentToken, tokenId: 3, capability: wrongEffectCap }
    init.then(mintToken("restricted", protectedAction))
      .then(mintToken("worker", otherProtectedAction))
      .then(mintToken("worker", wrongEffectCap))
      .then(checkDenial(privilegedCall))
      .then(checkDenial({ ...privilegedCall, maybeTokenId: 2 }))
      .then(checkDenial({ ...privilegedCall, maybeTokenId: 3 }))
      .then(checkState({
        ...initialSandbox, nextTokenId: 4,
        mintedTokens: Set(wrongOwner, wrongAction, wrongEffect),
        liveTokens: Set(wrongOwner, wrongAction, wrongEffect),
      }))
  }

  run expiredTokenRejectionTest =
    init.then(mintToken("worker", protectedAction))
      .then(expireToken(1)).then(checkDenial(privilegedCall))
      .then(checkState({ ...initialSandbox, nextTokenId: 2, mintedTokens: Set(spentToken) }))

  run revocationPreservesPriorAuthorityTest = {
    val request = publicCall("worker", logMessage)
    init.then(attemptHostCall(request))
      .then(revokeManifest("worker", logMessage)).then(checkDenial(request))
      .then(checkState({
        ...initialSandbox,
        manifests: initialManifests.setBy("worker", manifest => manifest.exclude(Set(logMessage))),
        emittedLog: [{ request: request, manifestAtInvocation: capabilities }],
      }))
  }
}
