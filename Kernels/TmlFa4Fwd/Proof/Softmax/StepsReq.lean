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
import Kernels.TmlFa4Fwd.Proof.Softmax.Base
import Std.Tactic.BVDecide.Normalize.Prop
import Kernels.TmlFa4Fwd.Proof.Ref.StepSoftmax

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

local macro "soft_step" : tactic => `(tactic|
  site_step trans [
    PTX.Kernels.TmlFa4Fwd.Proof.Softmax.succ, PTX.Kernels.TmlFa4Fwd.Proof.Softmax.word32,
    PTX.Kernels.TmlFa4Fwd.Proof.Softmax.scAt, PTX.Kernels.TmlFa4Fwd.Proof.Softmax.D.mk',
    PTX.Kernels.TmlFa4Fwd.Proof.Softmax.D.ite, PTX.Kernels.TmlFa4Fwd.Proof.Softmax.afterTotal,
    PTX.Kernels.TmlFa4Fwd.Proof.Softmax.loopHead, PTX.Kernels.TmlFa4Fwd.Proof.Softmax.scanExit,
    PTX.Kernels.TmlFa4Fwd.Proof.Softmax.passStart, PTX.Kernels.TmlFa4Fwd.Proof.Softmax.afterTiles,
    PTX.Kernels.TmlFa4Fwd.Proof.Softmax.afterFirst, PTX.Kernels.TmlFa4Fwd.Proof.Softmax.afterBias,
    PTX.Kernels.TmlFa4Fwd.Proof.Softmax.afterPlain, PTX.Kernels.TmlFa4Fwd.Proof.Softmax.plainEntry,
    PTX.Kernels.TmlFa4Fwd.Proof.Softmax.afterLoads, PTX.Kernels.TmlFa4Fwd.Proof.Softmax.afterRound,
    PTX.Kernels.TmlFa4Fwd.Proof.Softmax.pstNext, PTX.Kernels.TmlFa4Fwd.Proof.Softmax.ctaOf,
    PTX.Kernels.TmlFa4Fwd.Proof.Epilogue.loopOf, PTX.Kernels.TmlFa4Fwd.Proof.Epilogue.Scan.late,
    PTX.Kernels.TmlFa4Fwd.Proof.Epilogue.tlOf]
    seg_by (soft_seg) inv_by (soft_inv) guard_by (trivial))

private theorem stepAt_q0 (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (codeD p L g).StepAt ⟨.q0, v, 0, []⟩ := by
  have hparams := params hp
  soft_step

private theorem stepAt_q1 (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (codeD p L g).StepAt ⟨.q1, v, 0, []⟩ := by
  have hparams := params hp
  soft_step

private def ukMid3399 (p : Params) (L : Launch) (g : Nat) (v : V) (x : BitVec 64) :
    List (Nat × Value) :=
  (2856, .bits 32 (Mma.ceil128 x)) ::
  (1226, .bits 32 (r166 p L g { v with ukw := x })) ::
  (1225, .bits 32 (r165 p L g { v with ukw := x })) ::
  (1224, .bits 32 x) ::
  factsFrom
    [441, 481, 482, 1062, 1069, 1215, 1223, 2390, 2535, 2769, 2771, 2772, 2774, 2784, 2788, 2789,
      2794, 2798, 2802, 2806, 2810, 2814, 2818, 2822, 2826, 2830, 2834, 2838, 2842, 2846, 5127,
      6495, 6497, 7246, 7500, 7501, 7502, 7503, 7506]
    (valueOfD p L g ⟨.uk, v, 0, []⟩)

private theorem uk_seg1 (hp : Pre p L m) (v : V) (x : BitVec 64) :
    ∃ n, Seg kernel Assumptions.all L g n 3374
      ((1224, .bits 32 x) :: Code.dropReg 1224 (factsD p L g ⟨.uk, v, 0, []⟩)) 3399
      (ukMid3399 p L g v x) := by
  have hparams := params hp
  unfold ukMid3399
  dsimp only [factsFrom, List.map]
  try drop_norm
  seg_sym using (soft_seg)

private theorem uk_seg2 (hp : Pre p L m) (v : V) (x : BitVec 64) :
    ∃ n, Seg kernel Assumptions.all L g n 3399 (ukMid3399 p L g v x) 3420
      (factsD p L g (D.mk' .wq { v with ukw := x })) := by
  have hparams := params hp
  unfold ukMid3399
  dsimp only [factsFrom, List.map]
  seg_sym using (soft_seg)

private theorem stepAt_uk (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (codeD p L g).StepAt ⟨.uk, v, 0, []⟩ := by
  refine PTX.Flow.Code.StepAt.of (by site_event (trivial)) ?_
  refine' (PTX.Flow.Code.step_load_sel (nv := fun recv =>
      word32 recv fun x => D.mk' .wq { v with ukw := x })
    ?hc ?hk ?hnc ?he ?hregs ?hok ?herr rfl rfl ?hnn ?hl)
  case hc => code_lookup
  case hk => rfl
  case hnc => rfl
  case he => rfl
  case hregs => rfl
  case hok => intro a bs recv hv; simp only [codeD, succ, hv]
  case herr => intro a bs f hv; left; simp only [codeD, succ, hv]
  case hnn => intro recv; simp only [word32]; split <;> simp
  case hl =>
    intro recv d' hv
    cases recv with
    | bits w x =>
      by_cases hw : w = 32
      · subst hw
        simp only [word32, Option.some.injEq] at hv
        subst hv
        refine ⟨?seg, rfl, rfl, fun _ => Or.inl ⟨rfl, rfl, rfl⟩⟩
        intro _
        exact Seg.comp_ex (uk_seg1 hp v x) (uk_seg2 hp v x)
      · simp [word32, hw] at hv
    | _ => simp [word32] at hv

theorem stepAt_req (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hk : d.k = 0) (ha : d.acc = [])
    (hs : d.site = .q0 ∨ d.site = .q1 ∨ d.site = .uk) :
    (codeD p L g).StepAt d := by
  obtain ⟨s, v, k, acc⟩ := d
  cases hk; cases ha
  rcases hs with rfl | rfl | rfl
  · exact stepAt_q0 hp _hg v
  · exact stepAt_q1 hp _hg v
  · exact stepAt_uk hp _hg v

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax
