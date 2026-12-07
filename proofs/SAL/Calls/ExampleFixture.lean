import SAL.Calls.ImpactBridge

namespace SAL.Calls.Examples

abbrev codec : Unified.ContractCodec := Unified.canonicalCodec

def psiTy : Ty := .unitTy "Psi" .i64
def ticketTy : Ty := .mustTy "Ticket"

def psiContract : SymContract := ⟨psiTy, psiTy, []⟩
def ticketContract : SymContract := ⟨ticketTy, .unit, []⟩
def breakingContract : SymContract := ⟨.i64, .i64, []⟩
def logPsiContract : SymContract := ⟨psiTy, .unit, [.log]⟩

/-- Symbol 0 (v1): pure `Psi → Psi` adding `10 Psi`. -/
def calleeBodyV1 : CallExpr := .add (.nominal "Psi") .param (.number (.nominal "Psi") 10)
/-- Symbol 0 (v2): contract-preserving body swap adding `100 Psi`. -/
def calleeBodyV2 : CallExpr := .add (.nominal "Psi") .param (.number (.nominal "Psi") 100)
/-- Symbol 1: unmodified caller invoking Symbol 0 via live `.callSym 0 .param`. -/
def callerBody : CallExpr := .callSym 0 .param
/-- Symbol 2: linear `must Ticket → unit` consumer. -/
def ticketConsumerBody : CallExpr := .consume .param
/-- Symbol 3: linear `must Ticket → unit` caller transferring ownership to Symbol 2. -/
def ticketCallerBody : CallExpr := .callSym 2 .param
/-- Adversarial leaking body attempting to emit `Secret Psi` to `.log`. -/
def evilLeakBody : CallExpr := .emit .log (.secret .param)

def art0V1 : CallArtifact := ⟨psiContract, calleeBodyV1⟩
def art0V2 : CallArtifact := ⟨psiContract, calleeBodyV2⟩
def art1 : CallArtifact := ⟨psiContract, callerBody⟩
def art2 : CallArtifact := ⟨ticketContract, ticketConsumerBody⟩
def art3 : CallArtifact := ⟨ticketContract, ticketCallerBody⟩
def evilLeakArt : CallArtifact := ⟨logPsiContract, evilLeakBody⟩

def psiSaceContract : Sace.Contract := psiContract.toSace codec
def ticketSaceContract : Sace.Contract := ticketContract.toSace codec
def breakingSaceContract : Sace.Contract := breakingContract.toSace codec

def sym0BodyV1 : Sace.Body := ⟨codec.tyId psiTy, [], [], [1]⟩
def sym0BodyV2 : Sace.Body := ⟨codec.tyId psiTy, [], [], [2]⟩
def sym1Body : Sace.Body :=
  ⟨codec.tyId psiTy, [], [⟨0, psiSaceContract.params, psiSaceContract.result⟩], [10]⟩
def sym2Body : Sace.Body := ⟨codec.tyId .unit, [], [], [20]⟩
def sym3Body : Sace.Body :=
  ⟨codec.tyId .unit, [], [⟨2, ticketSaceContract.params, ticketSaceContract.result⟩], [30]⟩

def sym0V1 : Sace.Symbol := ⟨0, psiSaceContract, sym0BodyV1, []⟩
def sym0V2 : Sace.Symbol := { sym0V1 with body := sym0BodyV2, refs := sym0BodyV2.refs }
def sym1 : Sace.Symbol := ⟨1, psiSaceContract, sym1Body, [0]⟩
def sym2 : Sace.Symbol := ⟨2, ticketSaceContract, sym2Body, []⟩
def sym3 : Sace.Symbol := ⟨3, ticketSaceContract, sym3Body, [2]⟩
def sym0Breaking : Sace.Symbol :=
  ⟨0, breakingSaceContract, ⟨codec.tyId .i64, [], [], [99]⟩, []⟩

def initialCallRepo : Sace.Repo := Sace.Repo.fromSymbols [sym0V1, sym1, sym2, sym3]

def entry0 : HotSwap.Entry := ⟨psiContract.toRuntime codec, 10, 0⟩
def entry1 : HotSwap.Entry := ⟨psiContract.toRuntime codec, 11, 1⟩
def entry2 : HotSwap.Entry := ⟨ticketContract.toRuntime codec, 12, 2⟩
def entry3 : HotSwap.Entry := ⟨ticketContract.toRuntime codec, 13, 3⟩

def initialCallRuntime : HotSwap.RuntimeState := {
  dispatch := ((((∅ : Std.TreeMap HotSwap.SymId HotSwap.Entry).insert 0 entry0).insert
    1 entry1).insert 2 entry2).insert 3 entry3
  codePages := ((((∅ : Std.TreeMap HotSwap.CodeId HotSwap.CodePage).insert
    10 (entry0.page 0)).insert 11 (entry1.page 1)).insert
    12 (entry2.page 2)).insert 13 (entry3.page 3)
  nextEpoch := 4
}

def initialCallCodeStore : Std.TreeMap HotSwap.CodeId CallArtifact :=
  ((((∅ : Std.TreeMap HotSwap.CodeId CallArtifact).insert 10 art0V1).insert
    11 art1).insert 12 art2).insert 13 art3

def initialCallSys : CallSystem :=
  ⟨initialCallRepo, initialCallRuntime, initialCallCodeStore⟩

/-- System with live `Ticket #0` registered in `mustStore` (synced with ledger `⟨1, []⟩`). -/
def ticketCallRuntime : HotSwap.RuntimeState :=
  { initialCallRuntime with mustStore := [0] }
def ticketCallSys : CallSystem :=
  { initialCallSys with runtime := ticketCallRuntime }
/-- Post-consumption runtime after `Ticket #0` has been moved from `mustStore` to `consumedMust`. -/
def consumedTicketRuntime : HotSwap.RuntimeState :=
  { initialCallRuntime with mustStore := [], consumedMust := [0] }

def swappedCallRepo : Sace.Repo := initialCallRepo.applyEdit 0 (some sym0V2)
def swappedCallRuntime : HotSwap.RuntimeState :=
  HotSwap.applySwapState initialCallRuntime 0 20 (psiContract.toRuntime codec) true
def swappedCallSys : CallSystem :=
  ⟨swappedCallRepo, swappedCallRuntime, initialCallCodeStore.insert 20 art0V2⟩

/-- Unchecked system installing `evilLeakArt` at symbol 4 to exercise runtime `.secretAtSink`. -/
def entryEvil : HotSwap.Entry := ⟨logPsiContract.toRuntime codec, 14, 4⟩
def evilLeakSys : CallSystem :=
  ⟨initialCallRepo,
    { initialCallRuntime with
      dispatch := initialCallRuntime.dispatch.insert 4 entryEvil
      codePages := initialCallRuntime.codePages.insert 14 (entryEvil.page 4)
      nextEpoch := 5 },
    initialCallCodeStore.insert 14 evilLeakArt⟩

end SAL.Calls.Examples
