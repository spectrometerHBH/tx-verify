-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Step.OutRun
public import Lemmas.V5.Cert.SymExec
public import Lemmas.Hw.Register.EventRegFrame
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Kernels.InklingRelDecode.Proof.Lib.RescaleWord
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Havoc

/-! ## Softmax.RescaleChoice -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Control
open PTX PTX.Proof PTX.Assumption
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (cmpB minV skipRescale_eq)

private theorem minWord_comm (x y : Value) : Lib.minWord x y = Lib.minWord y x := by
  unfold Lib.minWord
  rw [Lib.minV_swap]

private theorem skip_comm (a b : Value) :
    ((minV a b).bind cmpB).toOption.getD false =
      ((minV b a).bind cmpB).toOption.getD false := by
  have h (v : Exec Value) :
      (v.bind cmpB).toOption = v.toOption.bind (fun x => (cmpB x).toOption) := by
    cases v <;> rfl
  rw [h, h, Lib.minV_swap]

/-- The compare at pc 2257 gives every lane of a four-lane group the same answer: the first
exchange pairs the words `{0,2}` and `{1,3}`, the second combines the two pair minima in either
order, and `min.f32` is symmetric in its sources whatever their values (NaN included). -/
theorem rescale_four {L g g'} (w : Nat → Value) {j : Nat} (hj : j<4) :
    skipRescale L g (Lib.minWord (w j) (w (j ^^^ 2)))
      (Lib.minWord (w (j ^^^ 1)) (w ((j ^^^ 1) ^^^ 2))) =
    skipRescale L g' (Lib.minWord (w 0) (w 2)) (Lib.minWord (w 1) (w 3)) := by
  rw [skipRescale_eq,skipRescale_eq (L := L) (g := g')]
  rcases (by omega : j=0 ∨ j=1 ∨ j=2 ∨ j=3) with rfl|rfl|rfl|rfl <;>
    simp only [Nat.reduceXor]
  all_goals first
    | exact skip_comm _ _
    | (rw [minWord_comm (w 2) (w 0),minWord_comm (w 3) (w 1)]; done)
    | (rw [minWord_comm (w 3) (w 1),minWord_comm (w 2) (w 0)]; exact skip_comm _ _)

set_option maxRecDepth 10000 in
/-- The decision does not depend on the lane. -/
theorem skip_free (L : Launch) (g : Nat) (sent recv : Value) :
    skipRescale L g sent recv=Lib.rescaleSkip L sent recv := by
  rw [skipRescale_eq]
  have : skipRescale L 0 sent recv=Lib.rescaleSkip L sent recv := by
    unfold skipRescale Lib.rescaleSkip
    rfl
  rw [←this,skipRescale_eq]

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

end
end
