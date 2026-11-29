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

private theorem pwB_fin_false (hp : Pre p L m) (v : V) (r x : ℝ)
    (hc : scmpi .lt .s (r431 p L g v) 1 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 6654 (pwBBranch p L g v false r x) 7614
      (factsD p L g (D.mk' (.fin 0) (biasTailV v false r x))) := by
  have hparams := params hp
  simp only [r431] at hc
  unfold pwBBranch pwBH ctlBE biasTailV
  seg_sym using (soft_seg)

private theorem pwB_fin_true (hp : Pre p L m) (v : V) (r x : ℝ)
    (hc : scmpi .lt .s (r431 p L g v) 1 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 6654 (pwBBranch p L g v true r x) 7614
      (factsD p L g (D.mk' (.fin 0) (biasTailV v true r x))) := by
  have hparams := params hp
  simp only [r431] at hc
  unfold pwBBranch pwBH ctlBE biasTailV
  seg_sym using (soft_seg)

/-- When there is no plain round, the bias loop exits into the final stores. -/
theorem pwB_fin (hp : Pre p L m) (v : V) (b : Bool) (r x : ℝ)
    (hc : scmpi .lt .s (r431 p L g v) 1 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 6654 (pwBBranch p L g v b r x) 7614
      (factsD p L g (D.mk' (.fin 0) (biasTailV v b r x))) := by
  cases b
  · exact pwB_fin_false hp v r x hc
  · exact pwB_fin_true hp v r x hc

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax
