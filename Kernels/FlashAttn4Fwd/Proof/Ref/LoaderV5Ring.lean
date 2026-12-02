-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderDef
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
public import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderV5Common

public section

/-! # Loader K/V ring waits, arrivals, and copies -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Loader
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step Work
open Prologue (sb)

noncomputable section
set_option maxRecDepth 16384

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- The registers the item end writes before its branch. -/
private def itemEndWrites : List Nat :=
  [3908, 808, 809, 810, 811, 812, 813, 3911, 814, 815, 816, 817, 3909, 818, 3910]

/-- **The next item's registers**: the code's `add` of the cluster count and the two
`FastDivmod` splits. -/
private theorem run_itemEnd {L : Launch} {g i : Nat} {regs : Nat → Option Value}
    {cf : Option Bool}
    (h3908 : regs 3908 = some (.bits 32 (workW L g i))) (h361 : regs 361 = some (.bits 32 (GW L)))
    (h667 : regs 667 = some (b32 (nbMul L))) (h344 : regs 344 = some (.bits 32 (nbS1W L)))
    (h345 : regs 345 = some (.bits 32 (nbS2W L))) (h666 : regs 666 = some (b32 (nb L)))
    (h669 : regs 669 = some (b32 (hMul L))) (h348 : regs 348 = some (.bits 32 (hS1W L)))
    (h349 : regs 349 = some (.bits 32 (hS2W L))) (h668 : regs 668 = some (b32 (heads L))) :
    ∃ t', execPath asms L g (lp [450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461,
      462, 463, 464]) ⟨450, toRegsOver [] regs, cf, 0, [], none⟩ = some t' ∧
      t'.pc = 465 ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      (∀ r, r ∉ itemEndWrites → t'.regs r = regs r) ∧
      t'.regs 3911 = some (.bits 32 (mblkW L g (i + 1))) ∧
      t'.regs 3909 = some (.bits 32 (batchW L g (i + 1))) ∧
      t'.regs 3910 = some (.bits 32 (headW L g (i + 1))) ∧
      t'.regs 3908 = some (.bits 32 (workW L g (i + 1))) := by
  simp only [reduceLpV]
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat pcc_unroll_step [h3908, h361, h667, h344, h345, h666, h669, h348, h349, h668]
    rw [PTX.V5.Cert.execPath_nil]
  all_goals try rfl
  · intro r hr
    simp only [itemEndWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [toRegsOver, hr, beq_iff_eq, ↓reduceIte]
  · simp only [PTX.V5.Tactics.reduceToRegsOver]
    have hbq : (some IType.u == some IType.s) = false := rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold_w; try simp only [rd, PTX.V5.Core.truncBits_idem,
      ge_iff_le, hbq, Bool.false_eq_true, ↓reduceIte])

/-- The code's signed test of the item loop: the next item exists. -/
private theorem loop_iff (hpre : Pre P L mem0) (hg : g < L.threads) {i : Nat}
    (hit : i < T L g) :
    toSigned 32 (truncBits 32 (workW L g (i + 1))) <
      toSigned 32 (truncBits 32 (BitVec.ofNat 64 (totOf L))) ↔ i + 1 < T L g := by
  have hc := clusterOf_lt hpre hg
  have hsr := hpre.scheduleRange
  have htot := totOf_items hpre
  have hG := G_eq hpre
  have h0 := (lt_T_iff (g := g) hpre).mp hit
  have h1 := lt_T_iff (g := g) (i := i + 1) hpre
  have hw : cid L g + (i + 1) * G L < 2 ^ 31 := by
    have hc' : cid L g < P.clusters := hc
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [workW_eq hpre (i + 1) (by omega), truncBits_ofNat (by omega) (by omega),
    truncBits_ofNat (by omega) (by omega),
    PTX.V5.Arith.toSigned_ofNat_of_lt (by omega) (by simpa using hw),
    PTX.V5.Arith.toSigned_ofNat_of_lt (by omega) (by simp; omega), h1, htot]
  omega

private theorem land_itemEnd (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {u : TState}
    (hit : d.i < T L g) (hs6 : d.s < 6) (hph : d.ph < 2) (hqp : d.qp < 2) (hpc : u.pc = 450)
    (hsub : u.sub = 0) (hacc : u.acc = [])
    (hf : u.fault = none) (hI : ItemRegs L g d u) (hR : RingRegs d u) :
    ∃ path, checkCodeTable kernel path ∧ Step.Lands (machine L g) path
      (afterUse.itemEndOf L g d) u := by
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := u
  dsimp only at hpc hsub hacc hf hit hs6 hph hqp; subst hpc hsub hacc hf
  obtain ⟨⟨lWarp, lSmem, lRank, lTot, lNotLead, lNb, lNbMul, lHeads, lHMul, lNbS1, lNbS2, lHS1,
    lHS2, lN, lNm1, lKLast, lNm2, lQFull0, lQFull1L, lQFull1, lQEmpty0, lQEmpty1, lWin, lWinQ0,
    lWinQ1, lWinQ2, lWinQ3, lGrid, lMapK, lMapQ, lMapV⟩, iWork, iBatch, iHead, iQPar⟩ := id hI
  obtain ⟨rSl, rPa⟩ := id hR
  ldr_regs
  obtain ⟨t1, hx, h1pc, h1sub, h1acc, h1f, h1fr, h1Mblk, h1Batch, h1Head, h1Work⟩ :=
    run_itemEnd (cf := cf) iWork lGrid lNbMul lNbS1 lNbS2 lNb lHMul lHS1 lHS2 lHeads
  have e3903 := (h1fr 3903 (by decide)).trans lTot
  have e338 := (h1fr 338 (by decide)).trans lRank
  by_cases hlt : i + 1 < T L g
  · have hL := (loop_iff hpre hg hit).mpr hlt
    rw [show afterUse.itemEndOf L g ⟨site, i, tt, s, ph, qp⟩ = ⟨.head, i + 1, 0, s, ph, qp⟩ by
      simp [afterUse.itemEndOf, hlt]]
    refine ⟨lp [450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464] ++
      lp [465, 466, 248], Step.checkCodeTable_append (by lp_table) (by lp_table), ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, ?_⟩
    · rw [PTX.V5.Cert.execPath_append, execPath_over rfl, hx, Option.bind_some]
      path_exec []
      pcc_unroll_run [e3903, e338, h1Work, h1pc, h1sub, h1acc, h1f, hL]
    · have hrk : rank L g < 2 := Nat.mod_lt _ (by decide)
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      any_goals rfl
      dsimp only [SiteRegs, ItemRegs, LoopRegs, RingRegs]
      ldr_regs
      simp only [PTX.V5.Tactics.reduceToRegsOver]
      and_intros
      all_goals first
        | exact (h1fr _ (by decide)).trans (by assumption)
        | assumption
        | wnorm
    · exact ⟨hs6, hph, hqp, fun _ => hlt, by simp [Site.inTrip], by simp [Site.leadOnly],
        by intro u j h; rcases h with h | h <;> cases h⟩
  · have hL : ¬ toSigned 32 (truncBits 32 (workW L g (i + 1))) <
        toSigned 32 (truncBits 32 (BitVec.ofNat 64 (totOf L))) :=
      fun h => hlt ((loop_iff hpre hg hit).mp h)
    rw [show afterUse.itemEndOf L g ⟨site, i, tt, s, ph, qp⟩ = ⟨.drain 0, i, tt, s, ph, qp⟩ by
      simp [afterUse.itemEndOf, hlt]]
    have e336 := (h1fr 336 (by decide)).trans lWarp
    have e337 := (h1fr 337 (by decide)).trans lSmem
    have e3913 := (h1fr 3913 (by decide)).trans rSl
    refine ⟨lp [450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464] ++
      lp [465, 466, 467, 468, 469, 470], Step.checkCodeTable_append (by lp_table) (by lp_table),
      ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, ?_⟩
    · rw [PTX.V5.Cert.execPath_append, execPath_over rfl, hx, Option.bind_some]
      path_exec []
      pcc_unroll_run [e3903, e338, e336, e337, e3913, h1Work, h1pc, h1sub, h1acc, h1f, hL]
    · have hrk : rank L g < 2 := Nat.mod_lt _ (by decide)
      have hb := hpre.sharedRange
      unfold sharedBytes at hb
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      any_goals rfl
      dsimp only [SiteRegs, DrainRegs]
      ldr_regs
      simp only [PTX.V5.Tactics.reduceToRegsOver, sAfter, pAfter, Fin.isValue, Fin.val_zero]
      and_intros
      all_goals first
        | exact (h1fr _ (by decide)).trans (by assumption)
        | (intro _; exact (h1fr _ (by decide)).trans (by assumption))
        | wnorm
    · exact ⟨hs6, hph, hqp, nofun, by simp [Site.inTrip], by simp [Site.leadOnly],
        by intro u j h; rcases h with h | h <;> cases h⟩

private theorem pnext_lt {s p : Nat} (hp : p < 2) : pnext s p < 2 := by
  unfold pnext; split_ifs <;> omega

/-- The code's signed test `n < 2` of the KV tile count. -/
private theorem n_lt_iff (hpre : Pre P L mem0) :
    toSigned 32 (truncBits 32 (BitVec.ofNat 64 (n L))) <
      toSigned 32 (truncBits 32 (BitVec.ofInt 64 2)) ↔ n L < 2 := by
  have hn := shape_n hpre
  have h2 : truncBits 32 (BitVec.ofInt 64 2) = BitVec.ofNat 64 2 := by decide
  rw [h2, truncBits_ofNat (n := n L) (by omega) (by omega)]
  unfold toSigned
  simp only [BitVec.toNat_ofNat]
  split_ifs <;> omega

set_option hygiene false in
/-- The run of `371 … 381` to the first trip's K wait, for one outcome `hw` of the wrap test. -/
local macro "v0k_body" : tactic => `(tactic| (
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := u
  dsimp only at hpc hsub hacc hf hit hqp; subst hpc hsub hacc hf
  ldr_regs
  body_facts hB
  have hX := bump hs1
  have hD := bump_dec hs1
  have hx1 := xor_one hp1
  have hx0 := xor_zero hp1
  have hb := hpre.sharedRange
  unfold sharedBytes at hb
  have hN := n_lt_iff hpre
  have hn2' : ¬ (n L < 2) := by omega
  have hrk : rank L g < 2 := Nat.mod_lt _ (by decide)
  have hn := shape_n hpre
  lands_go (⟨snext_lt hs1, pnext_lt hp1, hqp, fun _ => hit, fun _ => by omega,
    by simp [Site.leadOnly], by intro u j h; rcases h with h | h <;> cases h⟩)
  · rw [execPath_over rfl]; dsimp only
    path_run [r1S, r1P, hX, hD, hw, hN, hn2']
    rw [PTX.V5.Cert.execPath_nil]
  · path_post [r1S, r1P, hw, hx0, hx1, snext, pnext]))

/-- The path from `371` to the first trip's K wait. -/
private abbrev pathV0K : List (Nat × Instr) :=
  lp [371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381]

private theorem land_v0k_wrap (hpre : Pre P L mem0) {d : D} {u : TState} {s1 p1 : Nat}
    (hit : d.i < T L g) (hqp : d.qp < 2) (hs1 : s1 < 6) (hp1 : p1 < 2) (hn2 : 2 ≤ n L)
    (hw : s1 + 1 = 6) (hpc : u.pc = 371) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hf : u.fault = none) (hB : BodyRegs L g d u) (r1S : u.regs rQ1Slot = some (b32 s1))
    (r1P : u.regs rQ1Par = some (b32 p1)) :
    Step.Lands (machine L g) pathV0K ⟨.wait .k, d.i, 0, snext s1, pnext s1 p1, d.qp⟩ u := by
  v0k_body

private theorem land_v0k_step (hpre : Pre P L mem0) {d : D} {u : TState} {s1 p1 : Nat}
    (hit : d.i < T L g) (hqp : d.qp < 2) (hs1 : s1 < 6) (hp1 : p1 < 2) (hn2 : 2 ≤ n L)
    (hw : ¬ s1 + 1 = 6) (hpc : u.pc = 371) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hf : u.fault = none) (hB : BodyRegs L g d u) (r1S : u.regs rQ1Slot = some (b32 s1))
    (r1P : u.regs rQ1Par = some (b32 p1)) :
    Step.Lands (machine L g) pathV0K ⟨.wait .k, d.i, 0, snext s1, pnext s1 p1, d.qp⟩ u := by
  v0k_body

set_option hygiene false in
/-- The run of `371 … 377` to the item's end, for one outcome `hw` of the wrap test. -/
local macro "v0e_body" : tactic => `(tactic| (
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := u
  dsimp only at hpc hsub hacc hf hit hqp; subst hpc hsub hacc hf
  have hI := hB.1
  ldr_regs
  body_facts hB
  have hX := bump hs1
  have hD := bump_dec hs1
  have hx1 := xor_one hp1
  have hx0 := xor_zero hp1
  have hN := n_lt_iff hpre
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [execPath_over rfl]; dsimp only
    path_run [r1S, r1P, hX, hD, hw, hN, hn2]
    rw [PTX.V5.Cert.execPath_nil]
  all_goals try rfl
  · exact ItemRegs.mono hI rfl rfl (by frame_close)
  · refine ⟨?_, ?_⟩ <;>
      simp only [PTX.V5.Tactics.reduceToRegsOver, regs_item, snext, pnext, hw, hx0, hx1,
        ↓reduceIte] <;> wnorm))

private abbrev pathV0E : List (Nat × Instr) := lp [371, 372, 373, 374, 375, 376, 377]

private theorem run_v0e_wrap (hpre : Pre P L mem0) {d : D} {u : TState} {s1 p1 : Nat}
    (hit : d.i < T L g) (hqp : d.qp < 2) (hs1 : s1 < 6) (hp1 : p1 < 2) (hn2 : n L < 2)
    (hw : s1 + 1 = 6) (hpc : u.pc = 371) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hf : u.fault = none) (hB : BodyRegs L g d u) (r1S : u.regs rQ1Slot = some (b32 s1))
    (r1P : u.regs rQ1Par = some (b32 p1)) :
    ∃ t1, execPath asms L g pathV0E u = some t1 ∧ t1.pc = 450 ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.fault = none ∧ ItemRegs L g { d with s := snext s1, ph := pnext s1 p1 } t1 ∧
      RingRegs { d with s := snext s1, ph := pnext s1 p1 } t1 := by
  v0e_body

private theorem run_v0e_step (hpre : Pre P L mem0) {d : D} {u : TState} {s1 p1 : Nat}
    (hit : d.i < T L g) (hqp : d.qp < 2) (hs1 : s1 < 6) (hp1 : p1 < 2) (hn2 : n L < 2)
    (hw : ¬ s1 + 1 = 6) (hpc : u.pc = 371) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hf : u.fault = none) (hB : BodyRegs L g d u) (r1S : u.regs rQ1Slot = some (b32 s1))
    (r1P : u.regs rQ1Par = some (b32 p1)) :
    ∃ t1, execPath asms L g pathV0E u = some t1 ∧ t1.pc = 450 ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.fault = none ∧ ItemRegs L g { d with s := snext s1, ph := pnext s1 p1 } t1 ∧
      RingRegs { d with s := snext s1, ph := pnext s1 p1 } t1 := by
  v0e_body

/-- **After the item's last V tile** (from `371`): the first trip's K tile, or the item's end. -/
private theorem land_tailV0 (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {u : TState}
    (hit : d.i < T L g) (hs6 : d.s < 6) (hph : d.ph < 2) (hqp : d.qp < 2) (hpc : u.pc = 371)
    (hsub : u.sub = 0) (hacc : u.acc = []) (hf : u.fault = none) (hB : BodyRegs L g d u)
    (hR1 : Ring1Regs d u) :
    ∃ path, checkCodeTable kernel path ∧ Step.Lands (machine L g) path (afterUse L g d .v0) u := by
  obtain ⟨r1S, r1P⟩ := hR1
  have hs1 := snext_lt hs6
  have hp1 := pnext_lt (s := d.s) hph
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  simp only [afterUse]
  split_ifs with hn2
  · refine ⟨pathV0K, by lp_table, ?_⟩
    by_cases hw : snext s + 1 = 6
    · exact land_v0k_wrap hpre hit hqp hs1 hp1 hn2 hw hpc hsub hacc hf hB r1S r1P
    · exact land_v0k_step hpre hit hqp hs1 hp1 hn2 hw hpc hsub hacc hf hB r1S r1P
  · have hn2' : n L < 2 := by omega
    obtain ⟨t1, hx, h1pc, h1sub, h1acc, h1f, hI, hR⟩ :
        ∃ t1, execPath asms L g pathV0E u = some t1 ∧ t1.pc = 450 ∧ t1.sub = 0 ∧
          t1.acc = [] ∧ t1.fault = none ∧
          ItemRegs L g ⟨site, i, tt, snext (snext s), pnext (snext s) (pnext s ph), qp⟩ t1 ∧
          RingRegs ⟨site, i, tt, snext (snext s), pnext (snext s) (pnext s ph), qp⟩ t1 := by
      by_cases hw : snext s + 1 = 6
      · exact run_v0e_wrap hpre hit hqp hs1 hp1 hn2' hw hpc hsub hacc hf hB r1S r1P
      · exact run_v0e_step hpre hit hqp hs1 hp1 hn2' hw hpc hsub hacc hf hB r1S r1P
    obtain ⟨p2, hc2, hl2⟩ := land_itemEnd hpre hg (d := ⟨site, i, tt, snext (snext s),
      pnext (snext s) (pnext s ph), qp⟩) hit (snext_lt hs1) (pnext_lt hp1) hqp h1pc h1sub h1acc
      h1f hI hR
    exact ⟨pathV0E ++ p2, Step.checkCodeTable_append (by lp_table) hc2, lands_append hx hl2⟩

theorem step_wait_v0 (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.wait .v0, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_mbarWait_3 rfl (fun _ _ => rfl) ?_
  wait_pre
  obtain ⟨hB, hR1, x1, x2⟩ := hS
  obtain ⟨r1S, r1P⟩ := id hR1
  ldr_regs
  body_facts hB
  cases ok with
  | false =>
    refine .lands (d' := (⟨.wait .v0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk])
      (path := lp [352, 353]) (by lp_table) ?_
    lands_go hi
    · path_run [r1S, r1P, x1, x2]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [r1S, r1P, x1, x2]
  | true =>
    by_cases hr0 : rank L g = 0
    · have hd : decide (rank L g ≠ 0) = false := by simp [hr0]
      refine .lands (d' := (⟨.elA .v0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hr0])
        (path := lp [352, 354]) (by lp_table) ?_
      lands_go (by inv_site hi)
      · path_run [r1S, r1P, x1, x2, hd]
        rw [PTX.V5.Cert.execPath_nil]
      · path_post [r1S, r1P, x1, x2]
    · have hd : decide (rank L g ≠ 0) = true := by simp [hr0]
      refine .lands (d' := (⟨.elC .v0 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hr0])
        (path := lp [352, 354]) (by lp_table) ?_
      lands_go (by inv_site hi)
      · path_run [r1S, r1P, x1, x2, hd]
        rw [PTX.V5.Cert.execPath_nil]
      · path_post [r1S, r1P, x1, x2]

theorem step_elA_v0 (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.elA .v0, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_elect_24 rfl (fun _ _ => rfl) ?_
  elect_pre
  obtain ⟨hB, hR1, x1⟩ := hS
  obtain ⟨r1S, r1P⟩ := id hR1
  ldr_regs
  body_facts hB
  by_cases hl : laneOf L g = ld
  · have hlb : (laneOf L g == ld) = true := by simp [hl]
    refine .lands (d' := (⟨.arrive .v0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hl])
      (path := lp [356, 357, 358]) (by lp_table) ?_
    lands_go (by inv_site hi)
    · path_run [r1S, r1P, x1, hlb]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [r1S, r1P, x1]
  · have hlb : (laneOf L g == ld) = false := beq_false_of_ne hl
    refine .lands (d' := (⟨.elC .v0 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hl])
      (path := lp [356, 357]) (by lp_table) ?_
    clear hl
    lands_go (by inv_site hi)
    · path_run [r1S, r1P, x1, hlb]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [r1S, r1P, x1]

theorem step_arrive_v0 (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.arrive .v0, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_mbarArrive_3 rfl (fun _ _ => rfl) ?_
  arrive_pre
  obtain ⟨hB, hR1, x1, -⟩ := hS
  replace hB := hB.mono (t' := ⟨0, Function.update regs 4087 none, cf, 0, [], none⟩) rfl rfl
    (frame_update (by decide +kernel))
  replace hR1 := hR1.mono (t' := ⟨0, Function.update regs 4087 none, cf, 0, [], none⟩) rfl rfl
    (frame_update (by decide +kernel))
  ldr_regs
  have x1' := upd_of (r := 4087) x1
  refine .lands (d' := (⟨.elC .v0 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk])
    (path := lp []) (by lp_table) ?_
  arrive_go 4087
  lands_go (by inv_site hi)
  · rfl
  · path_post [x1']

theorem step_elC_v0 (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) (j : Fin 2) :
    (machine L g).StepAt (⟨.elC .v0 j, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_elect_25 rfl (fun _ _ => rfl) ?_
  elect_pre
  obtain rfl : j = 0 := Fin.ext (by
    have := hi.one .v0 j (.inl rfl); simp [UseK.copies] at this; omega)
  obtain ⟨hB, hR1, x1⟩ := hS
  obtain ⟨r1S, r1P⟩ := id hR1
  have hsn := snext_lt hs6
  have hit : i < T L g := hi.item rfl
  by_cases hl : laneOf L g = ld
  · ldr_regs
    body_facts hB
    have hlb : (laneOf L g == ld) = true := by simp [hl]
    have hS14 := shl_imm (x := snext s) (v := 16384 * snext s) 14 (by omega) (by simp; omega)
      (by omega)
    have w1 := win_off (c := ctaOf L g) (x := L.sharedBase + 0) (k := 16384 * snext s)
      (by omega) (by omega)
    refine .lands (d' := (⟨.copy .v0 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hl])
      (path := lp [361, 362, 363, 364, 365, 366, 367, 368, 369]) (by lp_table) ?_
    lands_go (by inv_site hi)
    · path_run [r1S, r1P, x1, hlb]
      peer_step 365 (32 + 8 * snext s) [x1]
      run_body [r1S, r1P, x1, hlb, hS14, win, w1]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [r1S, r1P, x1]
  · have hlb : (laneOf L g == ld) = false := beq_false_of_ne hl
    refine post_via (d' := afterUse L g ⟨.elC .v0 0, i, tt, s, ph, qp⟩ .v0)
      (by simp [next, hk, hl, afterCopy, UseK.copies]) (t1 := ?t1) ?hx (p0 := lp [361, 362])
      (by lp_table) ?hr
    clear hl
    case hx =>
      simp only [reduceLpV]
      repeat pcc_unroll_step [hlb]
      rw [PTX.V5.Cert.execPath_nil]
    case hr =>
      exact land_tailV0 hpre hg hit hs6 hph hqp rfl rfl rfl rfl
        (hB.mono rfl rfl (by frame_close)) (hR1.mono rfl rfl (by frame_close))

theorem step_copy_v0 (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) (j : Fin 2) :
    (machine L g).StepAt (⟨.copy .v0 j, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_bulkCopy_6 rfl (fun _ _ => rfl) ?_
  copy_pre
  obtain rfl : j = 0 := Fin.ext (by
    have := hi.one .v0 j (.inr rfl); simp [UseK.copies] at this; omega)
  obtain ⟨hB, hR1, -⟩ := hS
  have hit : i < T L g := hi.item rfl
  obtain ⟨path, ht, hland⟩ := land_tailV0 hpre hg (d := ⟨.copy .v0 0, i, tt, s, ph, qp⟩)
    (u := ⟨371, toRegsOver [] regs, cf, 0, [], none⟩) hit hs6 hph hqp rfl rfl rfl rfl
    (hB.mono rfl rfl (by frame_close)) (hR1.mono rfl rfl (by frame_close))
  refine .lands (d' := afterUse L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩ .v0)
    (by simp [next, hk, afterCopy, UseK.copies]) ht ?_
  exact hland

/-- **Before a trip's K copies** (from `391`): the K tile's row, barrier and destination. -/
private theorem land_kpre (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {u : TState}
    (hd : d.site = .wait .k ∨ d.site = .elA .k ∨ d.site = .arrive .k) (hi : Inv L g d)
    (hpc : u.pc = 391) (hsub : u.sub = 0) (hacc : u.acc = []) (hf : u.fault = none)
    (hB : BodyRegs L g d u) (hR : RingRegs d u) (x1 : u.regs rTrip = some (b32 d.t))
    (x2 : u.regs rKBar = some (sb L (8 * d.s))) :
    Step.Lands (machine L g) (lp [391, 392, 393, 394, 395, 396])
      ⟨.elC .k 0, d.i, d.t, d.s, d.ph, d.qp⟩ u := by
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := u
  dsimp only at hpc hsub hacc hf hd x1 x2; subst hpc hsub hacc hf
  have hs6 : s < 6 := hi.s
  have htr : tt + 2 ≤ n L := by rcases hd with rfl | rfl | rfl <;> exact hi.trip rfl
  have hb := hpre.sharedRange
  unfold sharedBytes at hb
  have hrk : rank L g < 2 := Nat.mod_lt _ (by decide)
  have hn := shape_n hpre
  obtain ⟨rSl, rPa⟩ := id hR
  ldr_regs
  body_facts hB
  ktile
  lands_go (⟨hi.s, hi.ph, hi.qp, fun _ => hi.item (by rcases hd with rfl | rfl | rfl <;> rfl),
    fun _ => htr, by simp [Site.leadOnly],
    by intro u j h; (rcases h with h | h <;> cases h); decide⟩)
  · rw [execPath_over rfl]; dsimp only
    path_run [rSl, rPa, x1, x2, hk7a, hk7b]
    peer_step 396 (32 + 8 * s) [x2]
    rw [PTX.V5.Cert.execPath_nil]
  · path_post [rSl, rPa, x1, x2]

theorem step_wait_k (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.wait .k, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_mbarWait_4 rfl (fun _ _ => rfl) ?_
  wait_pre
  obtain ⟨hB, hR, x1, x2, x3⟩ := hS
  obtain ⟨rSl, rPa⟩ := id hR
  have htr : tt + 2 ≤ n L := hi.trip rfl
  ldr_regs
  body_facts hB
  cases ok with
  | false =>
    refine .lands (d' := (⟨.wait .k, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk])
      (path := lp [383, 384]) (by lp_table) ?_
    lands_go hi
    · path_run [rSl, rPa, x1, x2, x3]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [rSl, rPa, x1, x2, x3]
  | true =>
    by_cases hr0 : rank L g = 0
    · have hd : decide (rank L g ≠ 0) = false := by simp [hr0]
      refine .lands (d' := (⟨.elA .k, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hr0])
        (path := lp [383, 385]) (by lp_table) ?_
      lands_go (by inv_site hi)
      · path_run [rSl, rPa, x1, x2, x3, hd]
        rw [PTX.V5.Cert.execPath_nil]
      · path_post [rSl, rPa, x1, x2, x3]
    · have hd : decide (rank L g ≠ 0) = true := by simp [hr0]
      refine post_via (d' := (⟨.elC .k 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hr0])
        (t1 := ?t1) ?hx (p0 := lp [383, 385]) (by lp_table) ?hr
      case hx =>
        path_run [rSl, rPa, x1, x2, x3, hd]
        rw [PTX.V5.Cert.execPath_nil]
      case hr =>
        exact ⟨lp [391, 392, 393, 394, 395, 396], by lp_table,
          land_kpre hpre hg (.inl rfl) hi rfl rfl rfl rfl
          (hB.mono rfl rfl (by frame_close)) (hR.mono rfl rfl (by frame_close))
          (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_item, x1])
          (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_use, x2])⟩

theorem step_elA_k (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.elA .k, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_elect_26 rfl (fun _ _ => rfl) ?_
  elect_pre
  obtain ⟨hB, hR, x1, x2⟩ := hS
  obtain ⟨rSl, rPa⟩ := id hR
  have htr : tt + 2 ≤ n L := hi.trip rfl
  ldr_regs
  body_facts hB
  by_cases hl : laneOf L g = ld
  · have hlb : (laneOf L g == ld) = true := by simp [hl]
    refine .lands (d' := (⟨.arrive .k, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hl])
      (path := lp [387, 388, 389]) (by lp_table) ?_
    lands_go (by inv_site hi)
    · path_run [rSl, rPa, x1, x2, hlb]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [rSl, rPa, x1, x2]
  · have hlb : (laneOf L g == ld) = false := beq_false_of_ne hl
    refine post_via (d' := (⟨.elC .k 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hl])
      (t1 := ?t1) ?hx (p0 := lp [387, 388]) (by lp_table) ?hr
    clear hl
    case hx =>
      path_run [rSl, rPa, x1, x2, hlb]
      rw [PTX.V5.Cert.execPath_nil]
    case hr =>
      exact ⟨lp [391, 392, 393, 394, 395, 396], by lp_table,
        land_kpre hpre hg (.inr (.inl rfl)) hi rfl rfl rfl rfl
        (hB.mono rfl rfl (by frame_close)) (hR.mono rfl rfl (by frame_close))
        (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_item, x1])
        (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_use, x2])⟩

theorem step_arrive_k (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.arrive .k, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_mbarArrive_4 rfl (fun _ _ => rfl) ?_
  arrive_pre
  obtain ⟨hB, hR, x1, x2, -⟩ := hS
  have htr : tt + 2 ≤ n L := hi.trip rfl
  replace hB := hB.mono (t' := ⟨0, Function.update regs 4090 none, cf, 0, [], none⟩) rfl rfl
    (frame_update (by decide +kernel))
  replace hR := hR.mono (t' := ⟨0, Function.update regs 4090 none, cf, 0, [], none⟩) rfl rfl
    (frame_update (by decide +kernel))
  ldr_regs
  have x1' := upd_of (r := 4090) x1
  have x2' := upd_of (r := 4090) x2
  refine .lands (d' := (⟨.elC .k 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk])
    (path := lp [391, 392, 393, 394, 395, 396]) (by lp_table) ?_
  arrive_go 4090
  ktile
  lands_go (by inv_site hi)
  · rw [execPath_over rfl]; dsimp only
    obtain ⟨rSl, rPa⟩ := id hR
    ldr_regs
    body_facts hB
    path_run [rSl, rPa, x1', x2', hk7a, hk7b]
    peer_step 396 (32 + 8 * s) [x2']
    rw [PTX.V5.Cert.execPath_nil]
  · path_post [x1', x2']

theorem step_elC_k_0 (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.elC .k 0, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_elect_27 rfl (fun _ _ => rfl) ?_
  elect_pre
  obtain ⟨hB, hR, x1, x2, x3, x4, x5, -⟩ := hS
  replace x5 := x5 rfl
  obtain ⟨rSl, rPa⟩ := id hR
  have htr : tt + 2 ≤ n L := hi.trip rfl
  ldr_regs
  body_facts hB
  have w1 := win_off (c := ctaOf L g) (x := L.sharedBase + 0) (k := 16384 * s) (by omega)
    (by omega)
  by_cases hl : laneOf L g = ld
  · have hlb : (laneOf L g == ld) = true := by simp [hl]
    refine .lands (d' := (⟨.copy .k 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hl])
      (path := lp [398, 399, 400, 401, 402, 403, 404]) (by lp_table) ?_
    lands_go (by inv_site hi)
    · path_run [rSl, rPa, x1, x2, x3, x4, x5, hlb, win, w1]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [rSl, rPa, x1, x2, x3, x4, x5]
  · have hlb : (laneOf L g == ld) = false := beq_false_of_ne hl
    refine .lands (d' := (⟨.elC .k 1, i, tt, s, ph, qp⟩ : D))
      (by simp [next, hk, hl, afterCopy, UseK.copies]) (path := lp [398, 399, 400])
      (by lp_table) ?_
    clear hl
    lands_go (by inv_site hi)
    · path_run [rSl, rPa, x1, x2, x3, x4, x5, hlb, win, w1]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [rSl, rPa, x1, x2, x3, x4, x5]

set_option hygiene false in
/-- The run of `414 … 421` to the trip's V wait, for one outcome `hw` of the wrap test. -/
local macro "kv_body" : tactic => `(tactic| (
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := u
  dsimp only at hpc hsub hacc hf hs6 hph x1 x2 hd hw; subst hpc hsub hacc hf
  have hb := hpre.sharedRange
  unfold sharedBytes at hb
  have hrk : rank L g < 2 := Nat.mod_lt _ (by decide)
  have hn := shape_n hpre
  have hX := bump hs6
  have hD := bump_dec hs6
  have hx1 := xor_one hph
  have hx0 := xor_zero hph
  obtain ⟨rSl, rPa⟩ := id hR
  ldr_regs
  body_facts hB
  lands_go (⟨hi.s, hi.ph, hi.qp, fun _ => hi.item (by rcases hd with rfl | rfl <;> rfl),
    fun _ => hi.trip (by rcases hd with rfl | rfl <;> rfl), by simp [Site.leadOnly],
    by intro u j h; rcases h with h | h <;> cases h⟩)
  · rw [execPath_over rfl]; dsimp only
    path_run [rSl, rPa, x1, x2, hX, hD, hw]
    rw [PTX.V5.Cert.execPath_nil]
  · path_post [rSl, rPa, x1, x2, hw, hx0, hx1, snext, pnext]))

private abbrev pathKV : List (Nat × Instr) := lp [414, 415, 416, 417, 418, 419, 420, 421]

private theorem land_kv_wrap (hpre : Pre P L mem0) {d : D} {u : TState}
    (hd : d.site = .elC .k 1 ∨ d.site = .copy .k 1) (hi : Inv L g d) (hs6 : d.s < 6)
    (hph : d.ph < 2) (hw : d.s + 1 = 6) (hpc : u.pc = 414) (hsub : u.sub = 0)
    (hacc : u.acc = []) (hf : u.fault = none) (hB : BodyRegs L g d u) (hR : RingRegs d u)
    (x1 : u.regs rTrip = some (b32 d.t))
    (x2 : u.regs rKTile = some (b32 (128 * (n L - 2 - d.t)))) :
    Step.Lands (machine L g) pathKV ⟨.wait .v, d.i, d.t, d.s, d.ph, d.qp⟩ u := by
  kv_body

private theorem land_kv_step (hpre : Pre P L mem0) {d : D} {u : TState}
    (hd : d.site = .elC .k 1 ∨ d.site = .copy .k 1) (hi : Inv L g d) (hs6 : d.s < 6)
    (hph : d.ph < 2) (hw : ¬ d.s + 1 = 6) (hpc : u.pc = 414) (hsub : u.sub = 0)
    (hacc : u.acc = []) (hf : u.fault = none) (hB : BodyRegs L g d u) (hR : RingRegs d u)
    (x1 : u.regs rTrip = some (b32 d.t))
    (x2 : u.regs rKTile = some (b32 (128 * (n L - 2 - d.t)))) :
    Step.Lands (machine L g) pathKV ⟨.wait .v, d.i, d.t, d.s, d.ph, d.qp⟩ u := by
  kv_body

theorem step_elC_k_1 (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.elC .k 1, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_elect_28 rfl (fun _ _ => rfl) ?_
  elect_pre
  obtain ⟨hB, hR, x1, x2, x3, x4, -, x5⟩ := hS
  replace x5 := x5 rfl
  obtain ⟨rSl, rPa⟩ := id hR
  have htr : tt + 2 ≤ n L := hi.trip rfl
  ldr_regs
  body_facts hB
  by_cases hl : laneOf L g = ld
  · have hlb : (laneOf L g == ld) = true := by simp [hl]
    refine .lands (d' := (⟨.copy .k 1, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hl])
      (path := lp [407, 408, 409, 410, 411, 412]) (by lp_table) ?_
    lands_go (by inv_site hi)
    · path_run [rSl, rPa, x1, x2, x3, x4, x5, hlb]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [rSl, rPa, x1, x2, x3, x4, x5]
  · have hlb : (laneOf L g == ld) = false := beq_false_of_ne hl
    refine post_via (d' := (⟨.wait .v, i, tt, s, ph, qp⟩ : D))
      (by simp [next, hk, hl, afterCopy, afterUse, UseK.copies]) (t1 := ?t1) ?hx
      (p0 := lp [407, 408]) (by lp_table) ?hr
    clear hl
    case hx =>
      path_run [rSl, rPa, x1, x2, x3, hlb]
      rw [PTX.V5.Cert.execPath_nil]
    case hr =>
      refine ⟨pathKV, by lp_table, ?_⟩
      by_cases hw : s + 1 = 6
      · exact land_kv_wrap hpre (.inl rfl) hi hs6 hph hw rfl rfl rfl rfl
          (hB.mono rfl rfl (by frame_close)) (hR.mono rfl rfl (by frame_close))
          (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_item, x1])
          (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_use, x2])
      · exact land_kv_step hpre (.inl rfl) hi hs6 hph hw rfl rfl rfl rfl
          (hB.mono rfl rfl (by frame_close)) (hR.mono rfl rfl (by frame_close))
          (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_item, x1])
          (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_use, x2])

theorem step_copy_k_0 (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.copy .k 0, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_bulkCopy_7 rfl (fun _ _ => rfl) ?_
  copy_pre
  obtain ⟨hB, hR, x1, x2, x3, x4, x5, -⟩ := hS
  ldr_regs
  refine .lands (d' := (⟨.elC .k 1, i, tt, s, ph, qp⟩ : D))
    (by simp [next, hk, afterCopy, UseK.copies]) (path := lp []) (by lp_table) ?_
  lands_go (by inv_site hi)
  · rfl
  · path_post [x1, x2, x3, x4, x5]

theorem step_copy_k_1 (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.copy .k 1, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_bulkCopy_8 rfl (fun _ _ => rfl) ?_
  copy_pre
  obtain ⟨hB, hR, x1, x2, x3, x4, -⟩ := hS
  obtain ⟨rSl, rPa⟩ := id hR
  have htr : tt + 2 ≤ n L := hi.trip rfl
  ldr_regs
  body_facts hB
  refine .lands (d' := (⟨.wait .v, i, tt, s, ph, qp⟩ : D))
    (by simp [next, hk, afterCopy, afterUse, UseK.copies]) (path := pathKV) (by lp_table) ?_
  by_cases hw : s + 1 = 6
  · exact land_kv_wrap hpre (.inr rfl) hi hs6 hph hw rfl rfl rfl rfl
      (hB.mono rfl rfl (by frame_close)) (hR.mono rfl rfl (by frame_close))
      (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_item, x1])
      (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_use, x2])
  · exact land_kv_step hpre (.inr rfl) hi hs6 hph hw rfl rfl rfl rfl
      (hB.mono rfl rfl (by frame_close)) (hR.mono rfl rfl (by frame_close))
      (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_item, x1])
      (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_use, x2])

theorem step_wait_v (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.wait .v, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_mbarWait_5 rfl (fun _ _ => rfl) ?_
  wait_pre
  obtain ⟨hB, hT, x1, x2⟩ := hS
  obtain ⟨tT, tS, tP, tK⟩ := id hT
  ldr_regs
  body_facts hB
  cases ok with
  | false =>
    refine .lands (d' := (⟨.wait .v, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk])
      (path := lp [423, 424]) (by lp_table) ?_
    lands_go hi
    · path_run [tT, tS, tP, tK, x1, x2]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [x1, x2]
  | true =>
    by_cases hr0 : rank L g = 0
    · have hd : decide (rank L g ≠ 0) = false := by simp [hr0]
      refine .lands (d' := (⟨.elA .v, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hr0])
        (path := lp [423, 425]) (by lp_table) ?_
      lands_go (by inv_site hi)
      · path_run [tT, tS, tP, tK, x1, x2, hd]
        rw [PTX.V5.Cert.execPath_nil]
      · path_post [x1, x2]
    · have hd : decide (rank L g ≠ 0) = true := by simp [hr0]
      refine .lands (d' := (⟨.elC .v 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hr0])
        (path := lp [423, 425]) (by lp_table) ?_
      lands_go (by inv_site hi)
      · path_run [tT, tS, tP, tK, x1, x2, hd]
        rw [PTX.V5.Cert.execPath_nil]
      · path_post [x1, x2]

theorem step_elA_v (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.elA .v, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_elect_29 rfl (fun _ _ => rfl) ?_
  elect_pre
  obtain ⟨hB, hT, x1⟩ := hS
  obtain ⟨tT, tS, tP, tK⟩ := id hT
  ldr_regs
  body_facts hB
  by_cases hl : laneOf L g = ld
  · have hlb : (laneOf L g == ld) = true := by simp [hl]
    refine .lands (d' := (⟨.arrive .v, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hl])
      (path := lp [427, 428, 429]) (by lp_table) ?_
    lands_go (by inv_site hi)
    · path_run [tT, tS, tP, tK, x1, hlb]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [x1]
  · have hlb : (laneOf L g == ld) = false := beq_false_of_ne hl
    refine .lands (d' := (⟨.elC .v 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hl])
      (path := lp [427, 428]) (by lp_table) ?_
    clear hl
    lands_go (by inv_site hi)
    · path_run [tT, tS, tP, tK, x1, hlb]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [x1]

theorem step_arrive_v (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.arrive .v, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_mbarArrive_5 rfl (fun _ _ => rfl) ?_
  arrive_pre
  obtain ⟨hB, hT, x1, -⟩ := hS
  replace hB := hB.mono (t' := ⟨0, Function.update regs 4095 none, cf, 0, [], none⟩) rfl rfl
    (frame_update (by decide +kernel))
  replace hT := hT.mono (t' := ⟨0, Function.update regs 4095 none, cf, 0, [], none⟩) rfl rfl
    rfl (frame_update (by decide +kernel))
  ldr_regs
  have x1' := upd_of (r := 4095) x1
  refine .lands (d' := (⟨.elC .v 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk])
    (path := lp []) (by lp_table) ?_
  arrive_go 4095
  lands_go (by inv_site hi)
  · rfl
  · path_post [x1']

/-- The code's `add 1` of a word, and its equality test. -/
private theorem bumpN {t : Nat} (h : t + 1 < 2 ^ 32) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 t) + truncBits 32 (BitVec.ofInt 64 1)) =
      BitVec.ofNat 64 (t + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

private theorem eqN_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (((truncBits 32 (BitVec.ofNat 64 a)).toNat : Int) =
      ((truncBits 32 (BitVec.ofNat 64 b)).toNat : Int)) ↔ a = b := by
  simp [truncBits, BitVec.toNat_ofNat]
  omega

set_option hygiene false in
/-- The run of `442 … 449, 379 … 381` to the next trip's K wait, for one outcome `hw`. -/
local macro "vk_body" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := u
  dsimp only at hpc hsub hacc hf hit hqp htr hnx tT; subst hpc hsub hacc hf
  ldr_regs
  body_facts hB
  have hn := shape_n hpre
  have hX := bump hs1
  have hD := bump_dec hs1
  have hx1 := xor_one hp1
  have hx0 := xor_zero hp1
  have hT1 := bumpN (t := tt) (by omega)
  have hE := eqN_iff (a := tt + 1) (b := n L - 1) (by omega) (by omega)
  have hne : ¬ (tt + 1 = n L - 1) := by omega
  have hb := hpre.sharedRange
  unfold sharedBytes at hb
  have hrk : rank L g < 2 := Nat.mod_lt _ (by decide)
  lands_go (⟨snext_lt hs1, pnext_lt hp1, hqp, fun _ => hit, fun _ => by dsimp only; omega,
    by simp [Site.leadOnly], by intro u j h; rcases h with h | h <;> cases h⟩)
  · rw [execPath_over rfl]; dsimp only
    path_run [tT, tS, tP, hX, hD, hw, hT1, hE, hne, ne_eq, $ts,*]
    rw [PTX.V5.Cert.execPath_nil]
  · path_post [hw, hx0, hx1, snext, pnext]))

/-- The path from `442` to the next trip's K wait. -/
private abbrev pathVK : List (Nat × Instr) :=
  lp [442, 443, 444, 445, 446, 447, 448, 449, 379, 380, 381]

private theorem land_vk_wrap (hpre : Pre P L mem0) {d : D} {u : TState} {s1 p1 : Nat}
    (hit : d.i < T L g) (hqp : d.qp < 2) (hs1 : s1 < 6) (hp1 : p1 < 2) (htr : d.t + 2 ≤ n L)
    (hnx : d.t + 1 + 1 < n L) (hw : s1 + 1 = 6) (hpc : u.pc = 442) (hsub : u.sub = 0)
    (hacc : u.acc = []) (hf : u.fault = none) (hB : BodyRegs L g d u)
    (tT : u.regs rTrip = some (b32 d.t)) (tS : u.regs rVSlot = some (b32 s1))
    (tP : u.regs rVPar = some (b32 p1)) :
    Step.Lands (machine L g) pathVK ⟨.wait .k, d.i, d.t + 1, snext s1, pnext s1 p1, d.qp⟩ u := by
  have h66 : truncBits 32 (BitVec.ofNat 64 6) = truncBits 32 (BitVec.ofInt 64 6) := by decide
  have hz3 : (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 3)).toNat then 0 else
      truncBits 32 (truncBits 32 (BitVec.ofInt 64 0) <<< (truncBits 32 (BitVec.ofInt 64 3)).toNat))
      = BitVec.ofNat 64 0 := by decide
  vk_body [h66, hz3]

private theorem land_vk_step (hpre : Pre P L mem0) {d : D} {u : TState} {s1 p1 : Nat}
    (hit : d.i < T L g) (hqp : d.qp < 2) (hs1 : s1 < 6) (hp1 : p1 < 2) (htr : d.t + 2 ≤ n L)
    (hnx : d.t + 1 + 1 < n L) (hw : ¬ s1 + 1 = 6) (hpc : u.pc = 442) (hsub : u.sub = 0)
    (hacc : u.acc = []) (hf : u.fault = none) (hB : BodyRegs L g d u)
    (tT : u.regs rTrip = some (b32 d.t)) (tS : u.regs rVSlot = some (b32 s1))
    (tP : u.regs rVPar = some (b32 p1)) :
    Step.Lands (machine L g) pathVK ⟨.wait .k, d.i, d.t + 1, snext s1, pnext s1 p1, d.qp⟩ u := by
  vk_body []

set_option hygiene false in
/-- The run of `442 … 449` to the item's end, for one outcome `hw` of the wrap test. -/
local macro "ve_body" : tactic => `(tactic| (
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := u
  dsimp only at hpc hsub hacc hf hit hqp htr hnx tT; subst hpc hsub hacc hf
  have hI := hB.1
  ldr_regs
  body_facts hB
  have hn := shape_n hpre
  have hX := bump hs1
  have hD := bump_dec hs1
  have hx1 := xor_one hp1
  have hx0 := xor_zero hp1
  have hT1 := bumpN (t := tt) (by omega)
  have hE := eqN_iff (a := tt + 1) (b := n L - 1) (by omega) (by omega)
  have hne : tt + 1 = n L - 1 := by omega
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [execPath_over rfl]; dsimp only
    path_run [tT, tS, tP, hX, hD, hw, hT1, hE, hne, ne_eq]
    rw [PTX.V5.Cert.execPath_nil]
  all_goals try rfl
  · exact ItemRegs.mono hI rfl rfl (by frame_close)
  · refine ⟨?_, ?_⟩ <;>
      simp only [PTX.V5.Tactics.reduceToRegsOver, regs_item, snext, pnext, hw, hx0, hx1,
        ↓reduceIte] <;> wnorm))

private abbrev pathVE : List (Nat × Instr) := lp [442, 443, 444, 445, 446, 447, 448, 449]

private theorem run_ve_wrap (hpre : Pre P L mem0) {d : D} {u : TState} {s1 p1 : Nat}
    (hit : d.i < T L g) (hqp : d.qp < 2) (hs1 : s1 < 6) (hp1 : p1 < 2) (htr : d.t + 2 ≤ n L)
    (hnx : ¬ d.t + 1 + 1 < n L) (hw : s1 + 1 = 6) (hpc : u.pc = 442) (hsub : u.sub = 0)
    (hacc : u.acc = []) (hf : u.fault = none) (hB : BodyRegs L g d u)
    (tT : u.regs rTrip = some (b32 d.t)) (tS : u.regs rVSlot = some (b32 s1))
    (tP : u.regs rVPar = some (b32 p1)) :
    ∃ t1, execPath asms L g pathVE u = some t1 ∧ t1.pc = 450 ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.fault = none ∧ ItemRegs L g { d with s := snext s1, ph := pnext s1 p1, t := d.t + 1 } t1 ∧
      RingRegs { d with s := snext s1, ph := pnext s1 p1, t := d.t + 1 } t1 := by
  ve_body

private theorem run_ve_step (hpre : Pre P L mem0) {d : D} {u : TState} {s1 p1 : Nat}
    (hit : d.i < T L g) (hqp : d.qp < 2) (hs1 : s1 < 6) (hp1 : p1 < 2) (htr : d.t + 2 ≤ n L)
    (hnx : ¬ d.t + 1 + 1 < n L) (hw : ¬ s1 + 1 = 6) (hpc : u.pc = 442) (hsub : u.sub = 0)
    (hacc : u.acc = []) (hf : u.fault = none) (hB : BodyRegs L g d u)
    (tT : u.regs rTrip = some (b32 d.t)) (tS : u.regs rVSlot = some (b32 s1))
    (tP : u.regs rVPar = some (b32 p1)) :
    ∃ t1, execPath asms L g pathVE u = some t1 ∧ t1.pc = 450 ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.fault = none ∧ ItemRegs L g { d with s := snext s1, ph := pnext s1 p1, t := d.t + 1 } t1 ∧
      RingRegs { d with s := snext s1, ph := pnext s1 p1, t := d.t + 1 } t1 := by
  ve_body

/-- **After a trip's V tile** (from `442`): the next trip's K tile, or the item's end. -/
private theorem land_tailV (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {u : TState}
    (hit : d.i < T L g) (hs6 : d.s < 6) (hph : d.ph < 2) (hqp : d.qp < 2)
    (htr : d.t + 2 ≤ n L) (hpc : u.pc = 442) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hf : u.fault = none) (hB : BodyRegs L g d u) (hT : TripVRegs L d u) :
    ∃ path, checkCodeTable kernel path ∧ Step.Lands (machine L g) path (afterUse L g d .v) u := by
  obtain ⟨tT, tS, tP, -⟩ := hT
  have hs1 := snext_lt hs6
  have hp1 := pnext_lt (s := d.s) hph
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  simp only [afterUse]
  split_ifs with hnx
  · refine ⟨pathVK, by lp_table, ?_⟩
    by_cases hw : snext s + 1 = 6
    · exact land_vk_wrap hpre hit hqp hs1 hp1 htr hnx hw hpc hsub hacc hf hB tT tS tP
    · exact land_vk_step hpre hit hqp hs1 hp1 htr hnx hw hpc hsub hacc hf hB tT tS tP
  · obtain ⟨t1, hx, h1pc, h1sub, h1acc, h1f, hI, hR⟩ :
        ∃ t1, execPath asms L g pathVE u = some t1 ∧ t1.pc = 450 ∧ t1.sub = 0 ∧
          t1.acc = [] ∧ t1.fault = none ∧
          ItemRegs L g ⟨site, i, tt + 1, snext (snext s), pnext (snext s) (pnext s ph), qp⟩ t1 ∧
          RingRegs ⟨site, i, tt + 1, snext (snext s), pnext (snext s) (pnext s ph), qp⟩ t1 := by
      by_cases hw : snext s + 1 = 6
      · exact run_ve_wrap hpre hit hqp hs1 hp1 htr hnx hw hpc hsub hacc hf hB tT tS tP
      · exact run_ve_step hpre hit hqp hs1 hp1 htr hnx hw hpc hsub hacc hf hB tT tS tP
    obtain ⟨p2, hc2, hl2⟩ := land_itemEnd hpre hg (d := ⟨site, i, tt + 1, snext (snext s),
      pnext (snext s) (pnext s ph), qp⟩) hit (snext_lt hs1) (pnext_lt hp1) hqp h1pc h1sub h1acc
      h1f hI hR
    exact ⟨pathVE ++ p2, Step.checkCodeTable_append (by lp_table) hc2, lands_append hx hl2⟩

theorem step_elC_v (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) (j : Fin 2) :
    (machine L g).StepAt (⟨.elC .v j, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_elect_30 rfl (fun _ _ => rfl) ?_
  elect_pre
  obtain rfl : j = 0 :=
    Fin.ext (by have := hi.one .v j (.inl rfl); simp [UseK.copies] at this; omega)
  obtain ⟨hB, hT, x1⟩ := hS
  obtain ⟨tT, tS, tP, tK⟩ := id hT
  have hsn := snext_lt hs6
  have hit : i < T L g := hi.item rfl
  have htr : tt + 2 ≤ n L := hi.trip rfl
  by_cases hl : laneOf L g = ld
  · ldr_regs
    body_facts hB
    have hlb : (laneOf L g == ld) = true := by simp [hl]
    have hS14 := shl_imm (x := snext s) (v := 16384 * snext s) 14 (by omega) (by simp; omega)
      (by omega)
    have w1 := win_off (c := ctaOf L g) (x := L.sharedBase + 0) (k := 16384 * snext s)
      (by omega) (by omega)
    refine .lands (d' := (⟨.copy .v 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hl])
      (path := lp [432, 433, 434, 435, 436, 437, 438, 439, 440]) (by lp_table) ?_
    lands_go (by inv_site hi)
    · path_run [tT, tS, tP, tK, x1, hlb]
      peer_step 436 (32 + 8 * snext s) [x1]
      run_body [tT, tS, tP, tK, x1, hlb, hS14, win, w1]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [x1]
  · have hlb : (laneOf L g == ld) = false := beq_false_of_ne hl
    refine post_via (d' := afterUse L g ⟨.elC .v 0, i, tt, s, ph, qp⟩ .v)
      (by simp [next, hk, hl, afterCopy, UseK.copies]) (t1 := ?t1) ?hx (p0 := lp [432, 433])
      (by lp_table) ?hr
    clear hl
    case hx =>
      simp only [reduceLpV]
      repeat pcc_unroll_step [hlb]
      rw [PTX.V5.Cert.execPath_nil]
    case hr =>
      exact land_tailV hpre hg hit hs6 hph hqp htr rfl rfl rfl rfl
        (hB.mono rfl rfl (by frame_close)) (hT.mono rfl rfl rfl (by frame_close))

theorem step_copy_v (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) (j : Fin 2) :
    (machine L g).StepAt (⟨.copy .v j, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_bulkCopy_9 rfl (fun _ _ => rfl) ?_
  copy_pre
  obtain rfl : j = 0 :=
    Fin.ext (by have := hi.one .v j (.inr rfl); simp [UseK.copies] at this; omega)
  obtain ⟨hB, hT, -⟩ := hS
  have hit : i < T L g := hi.item rfl
  have htr : tt + 2 ≤ n L := hi.trip rfl
  obtain ⟨path, ht, hland⟩ := land_tailV hpre hg (d := ⟨.copy .v 0, i, tt, s, ph, qp⟩)
    (u := ⟨442, toRegsOver [] regs, cf, 0, [], none⟩) hit hs6 hph hqp htr rfl rfl rfl rfl
    (hB.mono rfl rfl (by frame_close)) (hT.mono rfl rfl rfl (by frame_close))
  exact .lands (d' := afterUse L g ⟨.copy .v 0, i, tt, s, ph, qp⟩ .v)
    (by simp [next, hk, afterCopy, UseK.copies]) ht hland

theorem step_exit (i tt s ph qp : Nat) :
    (machine L g).StepAt (⟨.exit, i, tt, s, ph, qp⟩ : D) :=
  stepAt_exit Cert.Shard9.code_exit_0 (.inl rfl) (fun _ _ => rfl)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Loader
