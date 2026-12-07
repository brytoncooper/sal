module sal_capability_types {
  type Capability = { effect: str, actionId: str }
  type Payload = Public | Secret
  type Decision = Allowed | Denied
  type MustToken = { tokenId: int, moduleId: str, capability: Capability }
  type CallRequest = {
    moduleId: str, capability: Capability, payload: Payload, maybeTokenId: int,
  }
  type HostCall = { request: CallRequest, manifestAtInvocation: Set[Capability] }
  type Sandbox = {
    manifests: str -> Set[Capability],
    nextTokenId: int,
    mintedTokens: Set[MustToken],
    liveTokens: Set[MustToken],
    spentTokens: Set[MustToken],
    emittedLog: List[HostCall],
  }

  pure val moduleIds = Set("pure", "worker", "restricted")
  // Each module holds one abstract value of each taint class.
  pure val heldPayloads = Set(Public, Secret)
  pure val effectBudgets = Map(
    "pure" -> Set(),
    "worker" -> Set("io", "log", "net", "hw", "ffi", "alloc"),
    "restricted" -> Set("log", "net"),
  )
  pure val logMessage = { effect: "log", actionId: "message" }
  pure val sendMessage = { effect: "net", actionId: "send" }
  pure val writeOutput = { effect: "io", actionId: "write" }
  pure val protectedAction = { effect: "ffi", actionId: "execute" }
  pure val otherProtectedAction = { effect: "hw", actionId: "control" }
  pure val allocBuffer = { effect: "alloc", actionId: "buffer" }
  pure val capabilities = Set(
    logMessage, sendMessage, writeOutput, protectedAction, otherProtectedAction, allocBuffer,
  )
  pure val unlistedLogAction = { ...logMessage, actionId: sendMessage.actionId }
  pure val privilegedCapabilities = Set(protectedAction, otherProtectedAction)
  pure val sinkEffects = Set("log", "net", "io", "ffi", "hw")

  // The trusted host has already approved these manifest entries.
  pure val initialManifests = Map(
    "pure" -> Set(),
    "worker" -> capabilities,
    "restricted" -> Set(logMessage, protectedAction),
  )

  // Minted IDs start at 1, leaving 0 to represent an absent token.
  pure val noToken = 0

  pure def tokenFor(request: CallRequest): MustToken = {
    tokenId: request.maybeTokenId,
    moduleId: request.moduleId,
    capability: request.capability,
  }

  pure def requiresToken(request: CallRequest): bool =
    request.capability.in(privilegedCapabilities)
}
