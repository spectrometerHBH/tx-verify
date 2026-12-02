-- SPDX-License-Identifier: Apache-2.0
module

public import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Reduce
public import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard0
public import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard1
public import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard2
public import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard3
public import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard4
public import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard5
public import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard6
public import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard7
public import Lemmas.V5.Cert.ShardLookup

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup
open Lean

private meta def codeSliceTerm (pc : Nat) : MacroM (TSyntax `term) := do
  let shard := Name.mkSimple s!"Shard{pc / 512}"
  let cert := mkIdent (`PTX.Kernels.FlashMlaSparseDecodeH64.Proof ++ shard ++ `shardCode_ok)
  let index := Syntax.mkNumLit (toString pc)
  `(PTX.V5.Cert.shard_code $cert (pc := $index) (by rfl))

/-- Look up a literal PC in its independently checked code shard. -/
macro "mla_code% " pc:num : term => codeSliceTerm pc.getNat

open Lean Meta Elab Tactic

/-- Evaluate an instruction address or register number in a checked goal. -/
meta def decodedNat (e : Expr) : MetaM Nat := do
  let val ← whnfD (← instantiateMVars e)
  if let some n := val.nat? <|> val.rawNatLit? then return n
  let val ← reduce val (explicitOnly := false) (skipTypes := true) (skipProofs := true)
  if let some n := val.nat? <|> val.rawNatLit? then return n
  throwError "expected a literal instruction address or register, got {e}"

/-- Read the closed register lists supplied by V5's instruction footprint. -/
meta def decodedRegs (e : Expr) : MetaM (Array Nat) := do
  let mut rest := e
  let mut regs := #[]
  repeat
    let cell ← whnfD rest
    if cell.isAppOfArity ``List.nil 1 then return regs
    unless cell.isAppOfArity ``List.cons 3 do throwError "expected a register list, got {cell}"
    regs := regs.push (← decodedNat (cell.getArg! 1))
    rest := cell.getArg! 2
  unreachable!

/-- Locate a live register in a decoded checkpoint. -/
elab "cert_reg_mem" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity ``Membership.mem 5 do
    throwError "expected membership in a register list"
  let keys ← decodedRegs (target.getArg! 3)
  let r ← decodedNat (target.getArg! 4)
  let some i := keys.idxOf? r | throwError "register {r} is absent from the checkpoint"
  let nat := mkConst ``Nat
  let tail ← mkListLit nat ((keys.toList.drop (i + 1)).map mkNatLit)
  let key := mkNatLit r
  let mut proof := mkApp3 (mkConst ``List.Mem.head [0]) nat key tail
  let cons := mkApp (mkConst ``List.cons [0]) nat
  let mut known := mkApp2 cons key tail
  for q in (keys.toList.take i).reverse do
    proof := mkApp5 (mkConst ``List.Mem.tail [0]) nat key (mkNatLit q) known proof
    known := mkApp2 cons (mkNatLit q) known
  goal.assign (← mkExpectedTypeHint proof target)
  replaceMainGoal []

/-- Resolve a computed program counter to the kernel's checked instruction shard. -/
elab "cert_code" : tactic => withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  let some (_, lhs, _) := goal.eq? | throwError "expected a code lookup equality"
  unless lhs.isAppOfArity ``GetElem?.getElem? 7 do throwError "expected an instruction lookup"
  let code := lhs.getArg! 5
  unless code.isAppOfArity ``PTX.Kernel.code 1 do throwError "expected a program instruction"
  let kernel := code.appArg!
  unless kernel.isConstOf `PTX.Kernels.FlashMlaSparseDecodeH64.kernel ||
      kernel.isConstOf `PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel do
    throwError "the lookup must use the FlashMLA kernel"
  let n := Syntax.mkNumLit (toString (← decodedNat (lhs.getArg! 6)))
  evalTactic (← `(tactic| exact (mla_code% $n)))

/-- Evaluate the register IDs without unfolding the table's symbolic values. -/
elab "register_absent" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  unless target.isAppOfArity ``Not 1 do throwError "expected a register absence"
  let membership := target.appArg!.consumeMData
  unless membership.isAppOfArity ``Membership.mem 5 do throwError "expected register membership"
  let id := quote (← decodedNat membership.getAppArgs[4]!)
  let live := quote (← decodedRegs membership.getAppArgs[3]!).toList
  evalTactic (← `(tactic| (change $id ∉ $live; decide +kernel)))

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup
