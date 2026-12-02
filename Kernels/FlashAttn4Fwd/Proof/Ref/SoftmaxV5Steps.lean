-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5Arith
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5Common
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5Events
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5Start
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5Unpacks
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5Stores
import Lemmas.V5.SiteStep.Sync
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Lemmas.V5.Cert.ShardLookup
import Tactics.PccClose
import Tactics.KernelRfl

import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5StepsGen
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5StepsStats
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5StepsMax

public section

/-! # Step obligations and entry of the softmax warps -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step Arith

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- **Every softmax state steps**: each site fires its event and runs to its successor, or the
thread is dead. -/
theorem steps (hpre : Pre P L mem0) (hg : g < L.threads) : ∀ d, (machine L g).StepAt d := by
  rintro ⟨s, i, tt, w, m, l⟩
  cases s with
  | setMaxReg => exact step_setMaxReg _ rfl
  | bar0 => exact step_bar0 hpre hg _ rfl
  | statsW k =>
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · exact step_statsW0 hpre _ rfl
    · exact step_statsW1 hpre _ rfl
    · exact step_statsW2 hpre _ rfl
    · exact step_statsW3 _ rfl
  | sW lp =>
    cases lp
    · exact step_sW0 _ rfl
    · exact step_sW1 _ rfl
  | ld lp c =>
    cases lp
    · exact step_ld0 c _ rfl
    · exact step_ld1 c _ rfl
  | ldW lp c =>
    rcases fin4_cases c with rfl | rfl | rfl | rfl
    · exact step_ldW_lt_all lp 0 (by decide) _ rfl
    · exact step_ldW_lt_all lp 1 (by decide) _ rfl
    · exact step_ldW_lt_all lp 2 (by decide) _ rfl
    · cases lp
      · exact step_ldW3_0 hpre _ rfl
      · exact step_ldW3_1 hpre _ rfl
  | alphaSt => exact step_alphaSt hpre _ rfl
  | gen j =>
    rcases fin3_cases j with rfl | rfl | rfl
    · exact step_gen0 _ rfl
    · exact step_gen1 _ rfl
    · exact step_gen2 hpre _ rfl
  | pst lp c =>
    cases lp <;> rcases fin4_cases c with rfl | rfl | rfl | rfl
    · exact step_pst0_0 _ rfl
    · exact step_pst1_0 _ rfl
    · exact step_pst2_0 _ rfl
    · exact step_pst3_0 _ rfl
    · exact step_pst0_1 _ rfl
    · exact step_pst1_1 _ rfl
    · exact step_pst2_1 _ rfl
    · exact step_pst3_1 _ rfl
  | pwait lp h =>
    cases lp <;> rcases fin2_cases h with rfl | rfl
    · exact step_pwait0_0 hpre _ rfl
    · exact step_pwait1_0 hpre _ rfl
    · exact step_pwait0_1 hpre _ rfl
    · exact step_pwait1_1 hpre _ rfl
  | pArr lp =>
    cases lp
    · exact step_pArr_0 _ rfl
    · exact step_pArr_1 _ rfl
  | warpBar lp =>
    cases lp
    · exact step_warpBar_0 hpre _ rfl
    · exact step_warpBar_1 hpre _ rfl
  | el lp =>
    cases lp
    · exact step_el_0 hpre _ rfl
    · exact step_el_1 hpre _ rfl
  | p2Arr lp =>
    cases lp
    · exact step_p2Arr_0 hpre _ rfl
    · exact step_p2Arr_1 hpre _ rfl
  | lSt => exact step_lSt hpre _ rfl
  | barEnd => exact step_barEnd _ rfl
  | exit => exact step_exit _ rfl

private theorem warp_softmax {w : Nat} (h : RoleKind.ofWarp w = .softmax) : w < 8 := by
  unfold RoleKind.ofWarp at h
  split_ifs at h
  simp_all

/-- **The softmax warps' entry**: the prologue's hand-off is a state of `start`. -/
theorem entry (_hpre : Pre P L mem0) (_hg : g < L.threads)
    (hw : RoleKind.ofWarp (warpOf L g) = .softmax) {t : TState} (he : Entry L g .softmax t) :
    (machine L g).AtD start t ∧ (machine L g).inv start := by
  have hb := he.base
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := regs_base
  refine ⟨⟨he.pc, he.sub, he.acc, he.fault, ?_, trivial⟩, ?_⟩
  · show RegsHold t (baseTbl L g ++ totTbl L)
    simp only [baseTbl, totTbl, List.cons_append, List.nil_append, RegsHold, h1, h2, h3, h4, h5,
      h6, h7, h8, h9, h10]
    exact ⟨hb.warp, hb.smem, hb.lead, hb.bar240, hb.sk, hb.bar256, hb.bar192, hb.bar272,
      hb.cluster, he.tot 3906 rfl, trivial⟩
  · refine ⟨warp_softmax hw, ?_, ?_, fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_, rfl⟩
    · intro h; simp [start, Site.inItem] at h
    · intro h; simp [start] at h
    · intro h; simp [start, Site.tile0] at h
    · intro h; simp [start, Site.inTrip] at h
    · intro h; simp [start] at h

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
