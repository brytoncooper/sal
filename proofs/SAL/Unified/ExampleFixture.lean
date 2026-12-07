import SAL.Unified.Codec
import SAL.Unified.BodyEdit
import SAL.Unified.ContractEdit
import SAL.Unified.CallLifecycle

namespace SAL.Unified.Examples

/-- Symbol 0 (v1): pure nominal arithmetic `10 Psi + 32 Psi`. -/
def expr0V1 : Expr :=
  .budget [] (.add (.nominal "Psi") (.number (.nominal "Psi") 10) (.number (.nominal "Psi") 32))

/-- Symbol 0 (v2): contract-preserving body edit using `letIn` + `read 0` (`peakDepth = 1`). -/
def expr0V2 : Expr :=
  .letIn (.number (.nominal "Psi") 20)
    (.add (.nominal "Psi") (.read 0) (.number (.nominal "Psi") 22))

/-- Symbol 1: effectful linear `must` ticket consumer emitting `.log`. -/
def expr1 : Expr :=
  .letIn (.newMust "Ticket") (.letIn (.consume (.take 0)) (.emit .log (.number .plain 7)))

theorem expr0V1_compiled :
    SAL.compileClosed [] expr0V1 = .ok (.unitTy "Psi" .i64, SAL.erase expr0V1) := rfl
theorem expr0V2_compiled :
    SAL.compileClosed [] expr0V2 = .ok (.unitTy "Psi" .i64, SAL.erase expr0V2) := rfl
theorem expr1_compiled :
    SAL.compileClosed [.log] expr1 = .ok (.unit, SAL.erase expr1) := rfl

/-- Canonical injective codec over all SAL types and effects. -/
def sampleCodec : ContractCodec := canonicalCodec

def sampleExprOf (b : Sace.Body) : Budget × Expr :=
  match b.code with
  | [1] => ([], expr0V1)
  | [2] => ([], expr0V2)
  | [10] => ([.log], expr1)
  | _ => ([], .unit)

def sym0Contract : Sace.Contract := ⟨[], sampleCodec.tyId (.unitTy "Psi" .i64), []⟩
def sym1Contract : Sace.Contract := ⟨[], sampleCodec.tyId .unit, [sampleCodec.effId .log]⟩
def sym0BreakingContract : Sace.Contract := ⟨[], sampleCodec.tyId .bool, []⟩
def sym0BodyV1 : Sace.Body := ⟨sampleCodec.tyId (.unitTy "Psi" .i64), [], [], [1]⟩
def sym0BodyV2 : Sace.Body := ⟨sampleCodec.tyId (.unitTy "Psi" .i64), [], [], [2]⟩
def sym1Body : Sace.Body :=
  ⟨sampleCodec.tyId .unit, [sampleCodec.effId .log],
    [⟨0, [], sampleCodec.tyId (.unitTy "Psi" .i64)⟩], [10]⟩

/-- Adversarial body claiming `sym0Contract`'s metadata while smuggling `expr1`
    (which compiles to `.unit` with undeclared effect `[.log]`). -/
def evilBody : Sace.Body := ⟨sampleCodec.tyId (.unitTy "Psi" .i64), [], [], [10]⟩

def sym0V1 : Sace.Symbol := ⟨0, sym0Contract, sym0BodyV1, []⟩
def sym0V2 : Sace.Symbol := { sym0V1 with body := sym0BodyV2, refs := sym0BodyV2.refs }
def sym1 : Sace.Symbol := ⟨1, sym1Contract, sym1Body, [0]⟩
def sym0Breaking : Sace.Symbol :=
  ⟨0, sym0BreakingContract, ⟨sampleCodec.tyId .bool, [], [], [3]⟩, []⟩
def evilSym : Sace.Symbol := { sym0V1 with body := evilBody, refs := evilBody.refs }
def sym0Misaligned : Sace.Symbol := { sym0Breaking with id := 99 }

def initialRepo : Sace.Repo := Sace.Repo.fromSymbols [sym0V1, sym1]

def art0V1 : CompiledArtifact :=
  ⟨[], expr0V1, .unitTy "Psi" .i64, SAL.erase expr0V1,
    Codegen.compileWasm (SAL.erase expr0V1), Codegen.frameDepth (SAL.erase expr0V1)⟩
def art0V2 : CompiledArtifact :=
  ⟨[], expr0V2, .unitTy "Psi" .i64, SAL.erase expr0V2,
    Codegen.compileWasm (SAL.erase expr0V2), Codegen.frameDepth (SAL.erase expr0V2)⟩
def art1 : CompiledArtifact :=
  ⟨[.log], expr1, .unit, SAL.erase expr1,
    Codegen.compileWasm (SAL.erase expr1), Codegen.frameDepth (SAL.erase expr1)⟩

def entry0 : HotSwap.Entry := ⟨runtimeContract sym0Contract, 10, 0⟩
def entry1 : HotSwap.Entry := ⟨runtimeContract sym1Contract, 11, 1⟩

def initialRuntime : HotSwap.RuntimeState := {
  dispatch := ((∅ : Std.TreeMap HotSwap.SymId HotSwap.Entry).insert 0 entry0).insert 1 entry1
  codePages := ((∅ : Std.TreeMap HotSwap.CodeId HotSwap.CodePage).insert 10 (entry0.page 0)).insert
    11 (entry1.page 1)
  nextEpoch := 2
  mustStore := [100, 101]
}

def initialCodeStore : Std.TreeMap HotSwap.CodeId CompiledArtifact :=
  ((∅ : Std.TreeMap HotSwap.CodeId CompiledArtifact).insert 10 art0V1).insert 11 art1

def initialCache : Sace.Cache (Option CompiledArtifact) :=
  Sace.Cache.insert (fun _ => none) (Sace.contentKey initialRepo.contracts sym0V1)
    (some (some art0V1))

def initialUnified : UnifiedSystem :=
  ⟨initialRepo, initialCache, initialRuntime, initialCodeStore⟩

end SAL.Unified.Examples
