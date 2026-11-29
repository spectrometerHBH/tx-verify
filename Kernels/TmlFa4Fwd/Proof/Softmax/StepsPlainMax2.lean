-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Softmax.Data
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
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Lemmas.Flow.MulERealBot
import Kernels.TmlFa4Fwd.Proof.Softmax.Base
import Kernels.TmlFa4Fwd.Proof.Softmax.PlainMaxK
import Kernels.TmlFa4Fwd.Proof.Softmax.Scales
import Kernels.TmlFa4Fwd.Proof.Softmax.StepsPlainMax
import Lemmas.Flow.Step.TcSteps
import Std.Tactic.BVDecide.Normalize.Prop
import Tactics.KernelRfl
import Kernels.TmlFa4Fwd.Proof.Ref.StepSoftmax

public section

/-! # A plain round's maximum after its fourth score load: the finite case

The walks of `StepsPlainMax.lean` when the maximum before the round is a real, and the step of
the implicit wait for both kinds. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option seg_sym.decideHeartbeats 40000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

private theorem sldw3T_seg1 (hp : Pre p L m) (sc ukw nb bt bpar spar ppar pl sv bk br mr rs) :
    let v : V := ⟨sc, ukw, nb, bt, bpar, spar, ppar, pl, sv, bk, br, true, mr, rs⟩
    ∃ n, Seg kernel Assumptions.all L g n (Site.pc (.sldw 3) + 1)
      (factsD p L g ⟨.sldw 3, v, 1, []⟩) 6747
      ((7255, .float .f32 mr) ::
        factsFrom (liveCut 6747) (valueOfD p L g (D.mk' (.stat true) v))) := by
  intro v
  have hparams := params hp
  obtain ⟨hw, hs⟩ := scl_word hp
  have hm := mulEReal_coe_bot_pos hs
  site_norm
  refine seg_start_cons (r := 7255) (v := .float .f32 mr)
    (fun R hR => holds_mem hR (mem_factsFrom (by lit_mem))) ?_
  seg_sym using (soft_seg)

private theorem sldw3T_seg2 (hp : Pre p L m) (sc ukw nb bt bpar spar ppar pl sv bk br mr rs) :
    let v : V := ⟨sc, ukw, nb, bt, bpar, spar, ppar, pl, sv, bk, br, true, mr, rs⟩
    ∃ n, Seg kernel Assumptions.all L g n 6877
      ((7255, .float .f32 mr) :: factsFrom (liveCut 6877) (valueOfD p L g (D.mk' (.stat true) v)))
      (Site.pc (.stat true)) (factsD p L g (D.mk' (.stat true) v)) := by
  intro v
  have hparams := params hp
  obtain ⟨hw, hs⟩ := scl_word hp
  have hm := mulEReal_coe_bot_pos hs
  site_norm
  seg_sym using (soft_seg)

/-- The implicit wait of a plain round's fourth score load when the maximum before the round is
the real `mr`. -/
theorem stepAt_sldw3T (hp : Pre p L m) (sc ukw nb bt bpar spar ppar pl sv bk br mr rs) :
    (codeD p L g).StepAt ⟨.sldw 3,
      ⟨sc, ukw, nb, bt, bpar, spar, ppar, pl, sv, bk, br, true, mr, rs⟩, 1, []⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, by code_lookup, by rfl, by trivial⟩) ?_
  refine Code.step_tcLdWait (by code_lookup) (by ld_wait) (fun _ => rfl) rfl rfl ?_
  refine ⟨?seg, rfl, rfl, ?inv⟩
  case seg =>
    intro _
    site_norm
    exact Seg.comp_ex (sldw3T_seg1 (g := g) hp sc ukw nb bt bpar spar ppar pl sv bk br mr rs)
      (Seg.comp_ex (maxP_mid _ ((statP_mx _).trans rfl))
        (sldw3T_seg2 (g := g) hp sc ukw nb bt bpar spar ppar pl sv bk br mr rs))
  case inv => site_norm; soft_inv

/-- **The implicit wait of a plain round's fourth score load**: the packs, the round's maximum
and the rescaling factor, to the statistics store. -/
theorem stepAt_sldw3 (hp : Pre p L m) (v : V) :
    (codeD p L g).StepAt ⟨.sldw 3, v, 1, []⟩ := by
  obtain ⟨sc, ukw, nb, bt, bpar, spar, ppar, pl, sv, bk, br, mf, mr, rs⟩ := v
  cases mf
  · exact stepAt_sldw3F hp _ _ _ _ _ _ _ _ _ _ _ _ _
  · exact stepAt_sldw3T hp _ _ _ _ _ _ _ _ _ _ _ _ _

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax
