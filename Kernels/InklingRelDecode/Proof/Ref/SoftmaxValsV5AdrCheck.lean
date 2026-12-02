-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5Blk
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsAdr

/-! # Address table and its interval check -/

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core

open Ref.Softmax (insAt hooks writesOf slook)

/-- **The table holds at a state.** -/
@[expose] def AdT (e : Entry) (L : Launch) (g : Nat) (t : TState) : Prop :=
  ∀ a ∈ adAt t.pc, a.holds e L g t.regs

/-- The writers of the address words. -/
@[expose] def adW0 : List Nat := [577, 587, 808, 809, 810, 811, 946, 1048, 1053, 1251, 1252, 1253,
  1254, 1011]

/-- The writers of the row words, the row pointer and the columns. -/
@[expose] def biasW : List Nat :=
  [576, 578, 579, 580, 581, 582, 583, 588, 593, 594, 595, 596, 597, 598, 602, 603, 604, 605, 606,
    607, 608, 610, 943, 1047, 1057]

/-- The writers of the atoms: with the bias loads' addresses. -/
@[expose] def adW : List Nat :=
  adW0 ++ biasW ++ (List.range 64).map (615 + ·) ++ (List.range 64).map (1058 + ·)

/-- A step from `pc` to `a` writing `w` keeps the atoms of `a`: they are `pc`'s and `w` writes
none of their registers. -/
@[expose] def adStepOk (pc a : Nat) (w : List Nat) : Bool :=
  okPc bkIvs a && (adAt a).all fun x => (adAt pc).contains x && x.regs.all (fun r => !w.contains r)

/-- The atoms a writer establishes: those of its successor it does not keep. -/
@[expose] def adNew (p : Nat) : List AA :=
  (adAt (p + 1)).filter fun x =>
    !((adAt p).contains x && x.regs.all (fun r => !(Proof.writesRegs (insAt p).op).contains r))

/-- The check of an instruction of the softmax code. -/
@[expose] def adIns (pc : Nat) (ins : Instr) : Bool :=
  if adW.contains pc then
    ins.guard.isNone && ins.op.isLocal && (hooks pc).isNone &&
      !Assumptions.emuSites.contains pc && Ref.Softmax.plainOp ins.op &&
      okPc bkIvs (pc + 1)
  else
    (ins.guard.isNone || adStepOk pc (pc + 1) []) &&
    (!ins.op.isLocal ||
      (match ins.op with
        | .bra target _ => adStepOk pc target (Proof.writesRegs ins.op)
        | .brx .. => false
        | _ => adStepOk pc (pc + 1) (Proof.writesRegs ins.op)) &&
      match hooks pc with
      | none => true
      | some h => adStepOk pc h.stop h.writes)

@[expose] def checkRange (test : Nat → Instr → Bool) (pc count : Nat) : Bool :=
  (((kernel.code.drop pc).take count).zipIdx pc).all fun p => test p.2 p.1

theorem checkRange_append {test : Nat → Instr → Bool} {pc left right : Nat}
    (hbound : pc + left ≤ kernel.code.length)
    (hleft : checkRange test pc left = true)
    (hright : checkRange test (pc + left) right = true) :
    checkRange test pc (left + right) = true := by
  unfold checkRange at *
  let code := kernel.code.drop pc
  change ((code.take (left + right)).zipIdx pc).all _ = true
  have htake : ((code.take (left + right)).take left).length = left := by
    simp only [List.take_take, Nat.min_eq_left (Nat.le_add_right left right), List.length_take,
      code, List.length_drop]
    omega
  rw [← List.take_append_drop left (code.take (left + right)), List.zipIdx_append, List.all_append,
    htake, List.take_take, Nat.min_eq_left (Nat.le_add_right left right), List.drop_take,
    Nat.add_sub_cancel_left]
  simpa only [code, List.drop_drop, hleft, Bool.true_and] using hright

/-- **The check of the softmax code**, interval by interval. -/
@[expose] def AdOk : Bool :=
  bkIvs.all fun x => checkRange adIns x.1 x.2

/-- The checks of a site: its event keeps the atoms of its successor, which lands well. -/
@[expose] def adrOk (pc : Nat) : Bool :=
  (slook pc).isSome && evB (insAt pc).op &&
    adStepOk pc (pc + 1) (writesOf (insAt pc).op)

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
