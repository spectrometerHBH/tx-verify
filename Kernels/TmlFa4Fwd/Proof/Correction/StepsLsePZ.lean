-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Correction.Machine
import Kernels.TmlFa4Fwd.Proof.Cert.Code15
import Kernels.TmlFa4Fwd.Proof.Cert.Code16
import Kernels.TmlFa4Fwd.Proof.Cert.Code17
import Kernels.TmlFa4Fwd.Proof.Correction.Base
import Kernels.TmlFa4Fwd.Proof.Correction.LseBase
import Lemmas.Flow.Step.SiteIte
import Std.Tactic.BVDecide.Normalize.Prop
import Kernels.TmlFa4Fwd.Proof.Ref.StepCorrection

public section

/-! # The LSE stores: the last final arrival, positive first and zero second row sum

The successors of the final stage's last arrival (`fdone 1 1`) when the first row sum is positive
and the second zero: the LSE registers' logarithms and `selp`s read the signs (`StepsLse.lean`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

private theorem stepAt_fdPZ_f (hp : Pre p L m) (v : V)
    (h0 : 0 < v.rs0) (h1 : 0 = v.rs1)
    (hb : Epilogue.scmp .ge .s (rowW L g)
      (Epilogue.sub32 (Epilogue.sub32 v.sc.c1 v.sc.c0) (Epilogue.shl (rowOff p L g v.sc) 8)) =
      false) :
    (code p L g).StepAt ⟨.fdone 1 1, v, 0⟩ := by
  have hparams := params hp
  have hsc := scale_read hp
  have hr0 := readEReal_erealValue_f32 v.rm0.1
  have hr1 := readEReal_erealValue_f32 v.rm1.1
  have hs0 := scale_mul hp v.rm0.1
  have hs1 := scale_mul hp v.rm1.1
  have ht0 := add_log_bot hp v.rm0
  have ht1 := add_log_bot hp v.rm1
  have ha := add_log
  have hm := mul_ln2
  have h0' : v.rs0 ≠ 0 := ne_of_gt h0
  have hge : 0 ≤ v.rs1 := h1.le
  have hle : v.rs1 ≤ 0 := h1.ge
  clear h1
  site_step
    trans [succ, word32, real32, max32, scAt, D.mk', D.ite, afterTotal, loopHead, scanExit,
      passStart, afterTiles, enterRounds, roundEnd, afterVote, afterFinal, afterLse,
      PTX.Kernels.TmlFa4Fwd.Proof.Epilogue.loopOf,
      PTX.Kernels.TmlFa4Fwd.Proof.Epilogue.Scan.late,
      PTX.Kernels.TmlFa4Fwd.Proof.Epilogue.tlOf, h0, h0.le, hge, and_self, ite_true,
      hb, Bool.false_eq_true, ite_false]
    seg_by (corr_seg) inv_by (corr_inv) guard_by (trivial)

private theorem stepAt_fdPZ_t (hp : Pre p L m) (v : V)
    (h0 : 0 < v.rs0) (h1 : 0 = v.rs1)
    (hb : Epilogue.scmp .ge .s (rowW L g)
      (Epilogue.sub32 (Epilogue.sub32 v.sc.c1 v.sc.c0) (Epilogue.shl (rowOff p L g v.sc) 8)) =
      true) :
    (code p L g).StepAt ⟨.fdone 1 1, v, 0⟩ := by
  have hparams := params hp
  have hsc := scale_read hp
  have hr0 := readEReal_erealValue_f32 v.rm0.1
  have hr1 := readEReal_erealValue_f32 v.rm1.1
  have hs0 := scale_mul hp v.rm0.1
  have hs1 := scale_mul hp v.rm1.1
  have ht0 := add_log_bot hp v.rm0
  have ht1 := add_log_bot hp v.rm1
  have ha := add_log
  have hm := mul_ln2
  have h0' : v.rs0 ≠ 0 := ne_of_gt h0
  have hge : 0 ≤ v.rs1 := h1.le
  have hle : v.rs1 ≤ 0 := h1.ge
  clear h1
  site_step
    trans [succ, word32, real32, max32, scAt, D.mk', D.ite, afterTotal, loopHead, scanExit,
      passStart, afterTiles, enterRounds, roundEnd, afterVote, afterFinal, afterLse,
      PTX.Kernels.TmlFa4Fwd.Proof.Epilogue.loopOf,
      PTX.Kernels.TmlFa4Fwd.Proof.Epilogue.Scan.late,
      PTX.Kernels.TmlFa4Fwd.Proof.Epilogue.tlOf, h0, h0.le, hge, and_self, ite_true, hb]
    seg_by (corr_seg) inv_by (corr_inv) guard_by (trivial)

theorem stepAt_fdPZ (hp : Pre p L m) {s : Site} (hs : s = .fdone 1 1) (v : V)
    (h0 : 0 < v.rs0) (h1 : 0 = v.rs1) : (code p L g).StepAt ⟨s, v, 0⟩ := by
  subst hs
  cases hb : Epilogue.scmp .ge .s (rowW L g)
      (Epilogue.sub32 (Epilogue.sub32 v.sc.c1 v.sc.c0) (Epilogue.shl (rowOff p L g v.sc) 8))
  · exact stepAt_fdPZ_f hp v h0 h1 hb
  · exact stepAt_fdPZ_t hp v h0 h1 hb

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction
