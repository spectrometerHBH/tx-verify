-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderDef
public import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderV5Steps
public import Lemmas.V5.ThreadKit
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard0
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths0
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths1
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.Step.Combinators
import Tactics.PccClose
import Lemmas.V5.Domain.Trace
import Mathlib.Tactic.CasesM
import Lean
public import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderV5Start
public import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderV5Ring
public import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderV5Events

public section

/-! # Step obligations and entry of the loader warp -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Loader
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step Work
open Prologue (sb)

noncomputable section
set_option maxRecDepth 16384

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-! ## The obligation of every state -/

/-- **Every loader state discharges its step obligation.** -/
theorem steps (hpre : Pre P L mem0) (hg : g < L.threads) : ∀ d, (machine L g).StepAt d := by
  rintro ⟨site, i, tt, s, ph, qp⟩
  obtain ⟨hU, hDr, hDq, hEt, hAt⟩ := steps_kq_drain hpre hg i tt s ph qp
  have hk0 := hU .k0 (.inl rfl)
  have hq0 := hU .q0 (.inr (.inl rfl))
  have hq1 := hU .q1 (.inr (.inr rfl))
  cases site with
  | setMaxReg => exact step_setMaxReg hpre hg i tt s ph qp
  | head => exact step_head hpre hg i tt s ph qp
  | wait u =>
    cases u
    · exact hk0.1
    · exact hq0.1
    · exact hq1.1
    · exact step_wait_v0 hpre hg i tt s ph qp
    · exact step_wait_k hpre hg i tt s ph qp
    · exact step_wait_v hpre hg i tt s ph qp
  | elA u =>
    cases u
    · exact hk0.2.1
    · exact hq0.2.1
    · exact hq1.2.1
    · exact step_elA_v0 hpre hg i tt s ph qp
    · exact step_elA_k hpre hg i tt s ph qp
    · exact step_elA_v hpre hg i tt s ph qp
  | arrive u =>
    cases u
    · exact hk0.2.2.1
    · exact hq0.2.2.1
    · exact hq1.2.2.1
    · exact step_arrive_v0 hpre hg i tt s ph qp
    · exact step_arrive_k hpre hg i tt s ph qp
    · exact step_arrive_v hpre hg i tt s ph qp
  | elC u j =>
    cases u
    · exact hk0.2.2.2.1 j
    · exact hq0.2.2.2.1 j
    · exact hq1.2.2.2.1 j
    · exact step_elC_v0 hpre hg i tt s ph qp j
    · obtain rfl | rfl := fin2_cases j
      · exact step_elC_k_0 hpre hg i tt s ph qp
      · exact step_elC_k_1 hpre hg i tt s ph qp
    · exact step_elC_v hpre hg i tt s ph qp j
  | copy u j =>
    cases u
    · exact hk0.2.2.2.2 j
    · exact hq0.2.2.2.2 j
    · exact hq1.2.2.2.2 j
    · exact step_copy_v0 hpre hg i tt s ph qp j
    · obtain rfl | rfl := fin2_cases j
      · exact step_copy_k_0 hpre hg i tt s ph qp
      · exact step_copy_k_1 hpre hg i tt s ph qp
    · exact step_copy_v hpre hg i tt s ph qp j
  | drain k => exact hDr k
  | drainQ => exact hDq
  | elTail => exact hEt
  | arriveTail => exact hAt
  | exit => exact step_exit i tt s ph qp

private theorem warp_loader {w : Nat} (h : RoleKind.ofWarp w = .loader) : w = 14 := by
  unfold RoleKind.ofWarp at h
  split_ifs at h
  simp_all

/-- **The loader warp's entry**: the prologue's hand-off at its `setmaxnreg`. -/
theorem entry (_hpre : Pre P L mem0) (_hg : g < L.threads)
    (hw : RoleKind.ofWarp (warpOf L g) = .loader) {t : TState} (he : Entry L g .loader t) :
    (machine L g).AtD start t ∧ (machine L g).inv start := by
  have hb := he.base
  rw [warp_loader hw] at hb
  refine ⟨⟨he.pc, he.sub, he.acc, he.fault, ?_⟩, ?_⟩
  · exact ⟨hb.warp, hb.smem, hb.parity, he.tot 3903 rfl, hb.cluster, hb.sk, hb.nbDiv, hb.nbMul,
      hb.hDiv, hb.hMul, hb.nbS1, hb.nbS2, hb.hS1, hb.hS2, hb.bar16, hb.map5, hb.map4, hb.map6⟩
  · exact ⟨by decide, by decide, by decide, nofun, nofun, nofun,
      by intro u j h; rcases h with h | h <;> cases h⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Loader
