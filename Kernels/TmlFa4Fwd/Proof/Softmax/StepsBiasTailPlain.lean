-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Softmax.StepsBiasTail
import Kernels.TmlFa4Fwd.Proof.Cert.Code6
import Kernels.TmlFa4Fwd.Proof.Cert.Code7
import Kernels.TmlFa4Fwd.Proof.Cert.Code8
import Kernels.TmlFa4Fwd.Proof.Cert.Code9
import Kernels.TmlFa4Fwd.Proof.Cert.Code10
import Kernels.TmlFa4Fwd.Proof.Cert.Code11
import Kernels.TmlFa4Fwd.Proof.Cert.Code12
import Kernels.TmlFa4Fwd.Proof.Cert.Code13
import Kernels.TmlFa4Fwd.Proof.Cert.Code14
import Kernels.TmlFa4Fwd.Proof.Cert.Code15
import Kernels.TmlFa4Fwd.Proof.Cert.Code17
import Std.Tactic.BVDecide.Normalize.Prop
import Kernels.TmlFa4Fwd.Proof.Softmax.Base
import Kernels.TmlFa4Fwd.Proof.Ref.StepSoftmax
import Tactics.KernelRfl

public section

/-! # A bias round's loop tail after the row sum -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow PTX.Assumption
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (i32 addi xor32 scmpi)
open PTX.Kernels.TmlFa4Fwd.Proof.Mma (neg32)

noncomputable section
set_option maxRecDepth 100000

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

private def pwBMid6667 (p : Params) (L : Launch) (g : Nat) (v : V) (b : Bool) (r x : ℝ) :
    List (Nat × Value) :=
  [(441, valueOf p L g (pwB (biasTailV v b r x)) 441),
   (644, .pred (stg L g)),
   (1062, valueOf p L g (pwB (biasTailV v b r x)) 1062),
   (1069, valueOf p L g (pwB (biasTailV v b r x)) 1069),
   (1215, valueOf p L g (pwB (biasTailV v b r x)) 1215),
   (1230, negS p),
   (2390, valueOf p L g (pwB (biasTailV v b r x)) 2390),
   (2535, valueOf p L g (pwB (biasTailV v b r x)) 2535),
   (5127, valueOf p L g (pwB (biasTailV v b r x)) 5127),
   (5176, .bits 32 (Epilogue.sel (stg L g) (i32 128) (i32 0))),
   (5177, .bits 32 (tidW L g)),
   (5180, .bits 32 (tmS L g)),
   (6495, valueOf p L g (pwB (biasTailV v b r x)) 6495),
   (6497, valueOf p L g (pwB (biasTailV v b r x)) 6497),
   (7133, .bits 32 (Epilogue.paramW p.scaleLog2Bits)),
   (7253, .bits 32 (xor32 v.spar (i32 1))),
   (7254, .bits 32 (neg32 (r431 p L g v))),
   (7255, mxVal (biasTailV v b r x)),
   (7257, .float .f32 x),
   (7258, .bits 32 (xor32 v.ppar (i32 1))),
   (7500, valueOf p L g (pwB (biasTailV v b r x)) 7500),
   (7501, valueOf p L g (pwB (biasTailV v b r x)) 7501),
   (7502, valueOf p L g (pwB (biasTailV v b r x)) 7502),
   (7503, valueOf p L g (pwB (biasTailV v b r x)) 7503),
   (7506, valueOf p L g (pwB (biasTailV v b r x)) 7506),
   (8692, joinValue (.bits 32 (Epilogue.paramW p.scaleLog2Bits))
     (.bits 32 (Epilogue.paramW p.scaleLog2Bits)))]

private theorem pwB_plain_false_1 (hp : Pre p L m) (v : V) (r x : ℝ)
    (hc : ¬ scmpi .lt .s (r431 p L g v) 1 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 6654 (pwBBranch p L g v false r x) 6667
      (pwBMid6667 p L g v false r x) := by
  have hparams := params hp
  simp only [r431] at hc
  unfold pwBBranch pwBH ctlBE pwBMid6667 biasTailV
  seg_sym using (soft_seg)

private theorem pwB_plain_false_2 (hp : Pre p L m) (v : V) (r x : ℝ) :
    ∃ n, Seg kernel Assumptions.all L g n 6667 (pwBMid6667 p L g v false r x) 6676
      (factsD p L g (D.mk' (.ws .plain)
        { biasTailV v false r x with pl := neg32 (r431 p L g v) })) := by
  have hparams := params hp
  unfold pwBMid6667 biasTailV
  seg_sym using (soft_seg)

private theorem pwB_plain_true_1 (hp : Pre p L m) (v : V) (r x : ℝ)
    (hc : ¬ scmpi .lt .s (r431 p L g v) 1 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 6654 (pwBBranch p L g v true r x) 6667
      (pwBMid6667 p L g v true r x) := by
  have hparams := params hp
  simp only [r431] at hc
  unfold pwBBranch pwBH ctlBE pwBMid6667 biasTailV
  seg_sym using (soft_seg)

private theorem pwB_plain_true_2 (hp : Pre p L m) (v : V) (r x : ℝ) :
    ∃ n, Seg kernel Assumptions.all L g n 6667 (pwBMid6667 p L g v true r x) 6676
      (factsD p L g (D.mk' (.ws .plain)
        { biasTailV v true r x with pl := neg32 (r431 p L g v) })) := by
  have hparams := params hp
  unfold pwBMid6667 biasTailV
  seg_sym using (soft_seg)

/-- The bias loop exits into the first plain round. -/
theorem pwB_plain (hp : Pre p L m) (v : V) (b : Bool) (r x : ℝ)
    (hc : ¬ scmpi .lt .s (r431 p L g v) 1 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 6654 (pwBBranch p L g v b r x) 6676
      (factsD p L g (D.mk' (.ws .plain)
        { biasTailV v b r x with pl := neg32 (r431 p L g v) })) := by
  cases b
  · exact Seg.comp_ex (pwB_plain_false_1 hp v r x hc) (pwB_plain_false_2 hp v r x)
  · exact Seg.comp_ex (pwB_plain_true_1 hp v r x hc) (pwB_plain_true_2 hp v r x)


end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax
