-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5

public section

/-! # The bias-word path checker -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (EvPost Plain writesOf insAt hooks)

noncomputable section

/-! ## The table of a path -/

/-- The values of the table at a position: the loop's words are zero from pc 1123. -/
@[expose] def wVal (ws : Nat → Value) (pc : Nat) : Nat → Value :=
  if wPost pc then wV2 ws else wV1 ws

/-- **The table holds at a state**: every register of its position has its value. -/
@[expose] def TabW (k : WK) (ws : Nat → Value) (t : TState) : Prop :=
  ∀ r ∈ wKeys k t.pc, t.regs r = some (wVal ws t.pc r)

/-- A step of the table from `pc` to `a` that writes `w`: `a` is on the path, its registers are
`pc`'s, none written, and the phase of the values is the same. -/
@[expose] def stepOk (k : WK) (pc a : Nat) (w : List Nat) : Bool :=
  okPc (wIvs k) a && (wKeys k a).all (wKeys k pc).contains &&
    (wKeys k a).all (fun r => !w.contains r) && (wPost a == wPost pc)

/-- The instruction is the move's. -/
@[expose] def spOk : WSp → Op → Bool
  | .mv d s, .move ⟨.scalar, .int .u 16, [some d'], [.reg s']⟩ => d' == d && s' == s
  | .mi d, .move ⟨.scalar, .int .b 16, [some d'], [.imm 0]⟩ => d' == d
  | .pk d a b, .move ⟨.pack, .int .b 32, [some d'], [.reg a', .reg b']⟩ =>
    d' == d && a' == a && b' == b
  | _, _ => false

theorem spOk_eq {sp : WSp} {op : Op} (h : spOk sp op = true) : op = sp.op := by
  unfold spOk at h
  split at h <;> simp_all [WSp.op, mv16Op, mi16Op, pack32Op]

/-- The check of a move at `pc`. -/
@[expose] def moveOk (k : WK) (pc : Nat) (ins : Instr) (sp : WSp) : Bool :=
  ins.guard.isNone && spOk sp ins.op && (hooks pc).isNone &&
    !Assumptions.emuSites.contains pc && okPc (wIvs k) (pc + 1) &&
    (wKeys k (pc + 1)).all (fun r => r == sp.dst || (wKeys k pc).contains r) &&
    sp.srcs.all (wKeys k pc).contains && (pc == 1122 || wPost (pc + 1) == wPost pc) &&
    (pc != 1122 || (wKeys k 1123).all fun r => !(r == 332 || (334 ≤ r && r < 397)))

/-- The check of an instruction of the path. -/
@[expose] def tabIns (k : WK) (pc : Nat) (ins : Instr) : Bool :=
  (ins.guard.isNone || stepOk k pc (pc + 1) []) &&
  (!ins.op.isLocal ||
    match wSpec pc with
    | some sp => moveOk k pc ins sp
    | none =>
      (match ins.op with
        | .bra target _ => stepOk k pc target (Proof.writesRegs ins.op)
        | .brx .. => false
        | _ => stepOk k pc (pc + 1) (Proof.writesRegs ins.op)) &&
      match hooks pc with
      | none => true
      | some h => stepOk k pc h.stop h.writes)

/-- **The check of a path**, interval by interval. -/
@[expose] def TabOk (k : WK) : Bool :=
  (wIvs k).all fun x => (((kernel.code.drop x.1).take x.2).zipIdx x.1).all fun p =>
    tabIns k p.2 p.1

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
