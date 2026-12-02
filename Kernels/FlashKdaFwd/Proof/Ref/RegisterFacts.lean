-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashKdaFwd.Data.Decoded
import Kernels.FlashKdaFwd.Proof.Cert.Regs
import Kernels.FlashKdaFwd.Proof.Cert.Shard0
import Kernels.FlashKdaFwd.Proof.Cert.Shard2
import Kernels.FlashKdaFwd.Proof.Cert.Shard3
import Kernels.FlashKdaFwd.Proof.Cert.Shard4
import Kernels.FlashKdaFwd.Proof.Cert.Shard5
import Core.Assembly.PollShape
import Lemmas.Hw.Register.RegisterFrame
import Std.Data.HashSet
public import Lean.Elab.Command
meta import Lean

/-! # Register facts for the decoded program

Compute live-in registers by backward dataflow. A conditional write keeps the old value live
when the register is live at a successor. The proof-facing lookup uses balanced branches so that
kernel reduction only reaches the requested row. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX

private def liveDsts : Op → List Nat
  | .matrix i => i.dsts
  | .mbarWait p .. => [p]
  | .mbarArrive _ _ _ _ _ _ _ dst => dst.toList
  | op => Proof.writesRegs op

private def successors (pc : Nat) (ins : Instr) : List Nat :=
  match ins.op with
  | .ret | .exit | .trap => []
  | .bra dest _ => if ins.guard.isSome then [dest, pc + 1] else [dest]
  | _ => [pc + 1]

private structure LivenessNode where
  reads : List Nat
  kills : List Nat
  successors : List Nat

-- The PTX wait hint reads a timeout operand that the event semantics omit.
private def pollTimeouts : List (Nat × Nat) :=
  [(Shard0.pc_mbarWait_0, Regs.reg_mbarWait_0_src1),
   (Shard2.pc_mbarWait_1, Regs.reg_mbarWait_1_src1),
   (Shard3.pc_mbarWait_2, Regs.reg_mbarWait_2_src1),
   (Shard3.pc_mbarWait_3, Regs.reg_mbarWait_3_src1),
   (Shard4.pc_mbarWait_4, Regs.reg_mbarWait_4_src1),
   (Shard4.pc_mbarWait_5, Regs.reg_mbarWait_5_src1),
   (Shard4.pc_mbarWait_6, Regs.reg_mbarWait_6_src1),
   (Shard4.pc_mbarWait_7, Regs.reg_mbarWait_7_src1),
   (Shard4.pc_mbarWait_8, Regs.reg_mbarWait_8_src1),
   (Shard5.pc_mbarWait_9, Regs.reg_mbarWait_9_src1)]

private def readRegisters (pc : Nat) (ins : Instr) : List Nat :=
  let timeouts := match ins.op with
    | .mbarWait .. => (pollTimeouts.lookup pc).toList
    | _ => []
  (ins.guard.map Prod.fst).toList ++ ins.op.readRegs.getD [] ++ timeouts

private def node (pc : Nat) (ins : Instr) : LivenessNode where
  reads := readRegisters pc ins
  kills := if ins.guard.isSome then [] else liveDsts ins.op
  successors := successors pc ins

private meta def liveness (nodes : Array LivenessNode) : Array (List Nat) := Id.run do
  let mut rows := Array.replicate nodes.size []
  for _ in [:nodes.size + 1] do
    let mut changed := false
    for revPc in [:nodes.size] do
      let pc := nodes.size - 1 - revPc
      let n := nodes[pc]?.getD ⟨[], [], []⟩
      let live := n.successors.foldl (fun s dest =>
        (rows[dest]?.getD []).foldl Std.HashSet.insert s) ({} : Std.HashSet Nat)
      let live := n.kills.foldl Std.HashSet.erase live
      let live := n.reads.foldl Std.HashSet.insert live
      let row := live.toArray.qsort (· < ·) |>.toList
      if row != rows[pc]! then
        rows := rows.set! pc row
        changed := true
    if !changed then break
  return rows


open Lean Meta Elab Command

private meta partial def readNatList (e : Expr) (ns : Array Nat := #[]) : MetaM (List Nat) := do
  let e ← whnfD e
  if e.isAppOfArity ``List.nil 1 then return ns.toList
  unless e.isAppOfArity ``List.cons 3 do throwError "Expected register list: {e}"
  let head ← whnfD (e.getArg! 1)
  let some n := head.rawNatLit? <|> head.nat? | throwError "Expected register number: {head}"
  readNatList (e.getArg! 2) (ns.push n)

private meta partial def readNodes (e : Expr) (nodes : Array LivenessNode := #[]) :
    MetaM (Array LivenessNode) := do
  let e ← whnfD e
  if e.isAppOfArity ``List.nil 1 then return nodes
  unless e.isAppOfArity ``List.cons 3 do throwError "Expected code list: {e}"
  let ins := e.getArg! 1
  let op ← whnfD (mkApp (mkConst ``Instr.op) ins)
  if op.isAppOf ``Op.unmodeled then
    throwError "Cannot compute register facts for instruction {nodes.size}"
  let transfer ← whnfD (mkApp2 (mkConst ``node) (mkNatLit nodes.size) ins)
  unless transfer.isAppOfArity ``LivenessNode.mk 3 do
    throwError "Expected register transfer: {transfer}"
  let n := ⟨← readNatList (transfer.getArg! 0), ← readNatList (transfer.getArg! 1),
    ← readNatList (transfer.getArg! 2)⟩
  readNodes (e.getArg! 2) (nodes.push n)


private meta def listNat : Expr := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)

private meta def selectRow (pc : Expr) (bound : Nat) (left right : Expr) : Expr :=
  mkApp4 (mkConst ``cond [.succ .zero]) listNat
    (mkApp2 (mkConst ``Nat.blt) pc (mkNatLit bound)) left right

private meta partial def balancedLookup (lo hi : Nat) (getRow : Nat → MetaM Expr)
    (bound : Nat → Nat := id) :
    MetaM Expr := do
  if hi ≤ lo + 1 then return ← getRow lo
  let mid := (lo + hi) / 2
  return selectRow (mkBVar 0) (bound mid) (← balancedLookup lo mid getRow bound)
    (← balancedLookup mid hi getRow bound)

private meta def addLookup (name : Name) (body : Expr) : CoreM Unit :=
  addDecl (.defnDecl {
    name
    levelParams := []
    type := Lean.mkForall `pc .default (mkConst ``Nat) listNat
    value := Lean.mkLambda `pc .default (mkConst ``Nat) body
    hints := .regular 1
    safety := .safe
  }) (forceExpose := true)

-- Reify small branches independently to keep reduction at literal PCs inexpensive.
local elab "define_register_facts" : command =>
  liftTermElabM do
    let code := mkApp (mkConst ``Kernel.code)
      (mkConst ``PTX.Kernels.FlashKdaFwd.Decoded.kernel)
    let rows := liveness (← withoutExporting (readNodes code))
    let width := 64
    let chunks := (rows.size + width - 1) / width
    let chunkName (i : Nat) := Name.num `PTX.Kernels.FlashKdaFwd.Proof.Ref.registerFacts i
    for i in [:chunks] do
      let lookup ← balancedLookup (i * width) (min ((i + 1) * width) rows.size) fun pc =>
        mkListLit (mkConst ``Nat) (rows[pc]!.map mkNatLit)
      addLookup (chunkName i) lookup
    let lookup ← balancedLookup 0 chunks
      (fun i => pure (mkApp (mkConst (chunkName i)) (mkBVar 0))) (width * ·)
    addLookup `PTX.Kernels.FlashKdaFwd.Proof.Ref.live
      (selectRow (mkBVar 0) rows.size lookup (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)))

set_option maxRecDepth 100000 in
define_register_facts

end PTX.Kernels.FlashKdaFwd.Proof.Ref
