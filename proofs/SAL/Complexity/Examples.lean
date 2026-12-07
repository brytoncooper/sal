import SAL.Complexity.CheckCost
import SAL.Complexity.Lowering

namespace SAL.Complexity

open SAL.Codegen

private def psi : NumberKind := .nominal "Psi"
private def finishTicket : Expr := .consume (.take 0)

-- Nominal arithmetic wrapped in a budget: 4 AST nodes, 4 check visits, 3 erased nodes, 3 WASM instrs.
private def nominalAdd : Expr :=
  .budget [] (.add psi (.number psi 1) (.number psi 2))

example : nominalAdd.size = 4 := rfl
example : checkCosted [] [] nominalAdd = (.ok (.unitTy "Psi" .i64, []), 4) := rfl
example : (SAL.erase nominalAdd).size = 3 := rfl
example : (compileWasm (SAL.erase nominalAdd)).length = 3 := rfl
example : wasmProgramSize (compileWasm (SAL.erase nominalAdd)) = 3 := rfl
example : frameDepth (SAL.erase nominalAdd) = 0 := rfl

-- Linear `must` ticket with branching: 8 AST nodes, 8 check visits, 8 erased nodes.
private def ticketBranch : Expr :=
  .letIn (.newMust "Ticket") (.ite (.bool false) finishTicket finishTicket)

example : ticketBranch.size = 8 := rfl
example : checkCosted [] [] ticketBranch = (.ok (.unit, []), 8) := rfl
example : (SAL.erase ticketBranch).size = 8 := rfl
example : (compileWasm (SAL.erase ticketBranch)).length = 5 := rfl
example : wasmProgramSize (compileWasm (SAL.erase ticketBranch)) = 11 := rfl
example : frameDepth (SAL.erase ticketBranch) = 1 := rfl

-- Secret wrapper erases completely: 2 AST nodes -> 1 erased node -> 1 WASM instruction.
private def secretBool : Expr := .secret (.bool true)

example : secretBool.size = 2 := rfl
example : checkCosted [] [] secretBool = (.ok (.secretTy .bool, []), 2) := rfl
example : (SAL.erase secretBool).size = 1 := rfl
example : (compileWasm (SAL.erase secretBool)).length = 1 := rfl
example : wasmProgramSize (compileWasm (SAL.erase secretBool)) = 1 := rfl

-- Effectful `emit` under nested `letIn`: exact visit, erase, WASM, and frame depth counts.
private def effectLet : Expr :=
  .letIn (.emit .io (.bool true)) (.emit .log (.number .plain 12))

example : effectLet.size = 5 := rfl
example : checkCosted [.io, .log] [] effectLet = (.ok (.unit, []), 5) := rfl
example : (SAL.erase effectLet).size = 5 := rfl
example : (compileWasm (SAL.erase effectLet)).length = 8 := rfl
example : wasmProgramSize (compileWasm (SAL.erase effectLet)) = 8 := rfl
example : frameDepth (SAL.erase effectLet) = 1 := rfl

-- Early error exit on `letIn` rhs: stops after 2 visits instead of visiting the 5-node body.
private def earlyLetFail : Expr :=
  .letIn (.read 0) (.add .plain (.number .plain 1) (.add .plain (.number .plain 2) (.number .plain 3)))

example : earlyLetFail.size = 7 := rfl
example : checkCosted [] [] earlyLetFail = (.error (.unknownSlot 0), 2) := rfl

-- Early error exit on `budget`: rejects at root in 1 visit without descending into body.
private def earlyBudgetFail : Expr :=
  .budget [.io] (.ite (.bool true) (.number .plain 1) (.number .plain 2))

example : earlyBudgetFail.size = 5 := rfl
example : checkCosted [.log] [] earlyBudgetFail = (.error (.budgetExceedsCaller [.io] [.log]), 1) := rfl

end SAL.Complexity
