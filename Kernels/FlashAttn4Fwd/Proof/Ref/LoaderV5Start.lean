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

/-! # Loader register allocation and first item -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Loader
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step Work
open Prologue (sb)

noncomputable section
set_option maxRecDepth 16384

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- The code's parity of the broadcast rank (`shr`, `add`, `and -2`, `sub`). -/
private theorem rank_par {r : Nat} (hr : r < 2) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 r) - truncBits 32 (truncBits 32
      (truncBits 32 (BitVec.ofNat 64 r) + truncBits 32 (if 32 ≤ (truncBits 32
        (BitVec.ofInt 64 31)).toNat then 0 else truncBits 32 (BitVec.ofNat 64 r) >>>
          (truncBits 32 (BitVec.ofInt 64 31)).toNat)) &&& truncBits 32 (BitVec.ofInt 64 (-2)))) =
      BitVec.ofNat 64 r := by
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> decide +kernel

/-- The rank's part of the query row: `shl 7`. -/
private theorem shlW_rank {r : Nat} (hr : r < 2) :
    shlW (BitVec.ofNat 64 r) (BitVec.ofInt 64 7) = BitVec.ofNat 64 (128 * r) := by
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> decide +kernel

theorem step_head (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.head, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_shfl_4 rfl (fun _ _ => rfl) ?_
  intro t e u ha hi hf
  site_ctx
  obtain ⟨_m, _av, _bv, _cv, recv, _ok, hk, rfl⟩ := fires_shfl_cont hf
  clear hf
  src_lit
  obtain ⟨hI, x1, hR⟩ := hS
  obtain ⟨rSl, rPa⟩ := id hR
  obtain ⟨⟨lWarp, lSmem, lRank, lTot, lNotLead, lNb, lNbMul, lHeads, lHMul, lNbS1, lNbS2, lHS1,
    lHS2, lN, lNm1, lKLast, lNm2, lQFull0, lQFull1L, lQFull1, lQEmpty0, lQEmpty1, lWin, lWinQ0,
    lWinQ1, lWinQ2, lWinQ3, lGrid, lMapK, lMapQ, lMapV⟩, iWork, iBatch, iHead, iQPar⟩ := id hI
  ldr_regs
  cases recv with
  | bits w v =>
    by_cases hv : v = BitVec.ofNat 64 (rank L g)
    · subst hv
      refine .lands (d' := (⟨.wait .k0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk])
        (path := lp [250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260]) (by lp_table) ?_
      have hP := rank_par hrk
      have h6 := shl_imm (x := rank L g) (v := 64 * rank L g) 6 (by omega) (by simp; omega)
        (by omega)
      have h7 := shl_imm (x := rank L g) (v := 128 * rank L g) 7 (by omega) (by simp; omega)
        (by omega)
      lands_go (by inv_site hi)
      · path_exec [x1, rSl, rPa, lSmem, hP, h6, h7]
        rw [PTX.V5.Cert.execPath_nil]
      · refine ⟨rfl, rfl, rfl, rfl, ⟨ItemRegs.mono hI rfl rfl (by frame_close), ?_, ?_⟩,
          RingRegs.mono hR rfl rfl (by frame_close), ?_, ?_⟩
        · simp only [PTX.V5.Tactics.reduceToRegsOver, regs_item]
          rfl
        · simp only [PTX.V5.Tactics.reduceToRegsOver, regs_item, qRowW, shlW_rank hrk]
          simp only [addW, shlW, ge_iff_le]
        · simp only [PTX.V5.Tactics.reduceToRegsOver, regs_use]
          wnorm
        · simp only [PTX.V5.Tactics.reduceToRegsOver, regs_use]
          wnorm
    · exact .stop (by simp [next, hk, hv])
  | _ => exact .stop (by simp [next, hk])

/-- The registers the start's first split writes. -/
private def startAWrites : List Nat :=
  [344, 345, 724, 725, 726, 727, 346, 347, 348, 349, 728, 729, 730, 731, 3909]

/-- **The first item's coordinates**: the `FastDivmod` splits of the cluster index. -/
private theorem run_startA {L : Launch} {g : Nat} {regs : Nat → Option Value} {cf : Option Bool}
    (h309 : regs 309 = some (.bits 16 (BitVec.ofNat 64 (nbS1 L))))
    (h310 : regs 310 = some (.bits 16 (BitVec.ofNat 64 (nbS2 L))))
    (h311 : regs 311 = some (.bits 16 (BitVec.ofNat 64 (hS1 L))))
    (h312 : regs 312 = some (.bits 16 (BitVec.ofNat 64 (hS2 L))))
    (h667 : regs 667 = some (b32 (nbMul L))) (h3936 : regs 3936 = some (b32 (cid L g)))
    (h666 : regs 666 = some (b32 (nb L))) (h669 : regs 669 = some (b32 (hMul L))) :
    ∃ t', execPath asms L g (lp [195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206,
      207, 208, 209]) ⟨195, toRegsOver [] regs, cf, 0, [], none⟩ = some t' ∧
      t'.pc = 210 ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      (∀ r, r ∉ startAWrites → t'.regs r = regs r) ∧
      t'.regs 344 = some (.bits 32 (nbS1W L)) ∧ t'.regs 345 = some (.bits 32 (nbS2W L)) ∧
      t'.regs 348 = some (.bits 32 (hS1W L)) ∧ t'.regs 349 = some (.bits 32 (hS2W L)) ∧
      t'.regs 346 = some (.bits 32 (qbW L g 0)) ∧
      t'.regs 347 = some (.bits 32 (mulLoW (qbW L g 0) (BitVec.ofNat 64 (nb L)))) ∧
      t'.regs 3909 = some (.bits 32 (batchW L g 0)) := by
  simp only [reduceLpV]
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat pcc_unroll_step [h309, h310, h311, h312, h667, h3936, h666, h669]
    rw [PTX.V5.Cert.execPath_nil]
  all_goals try rfl
  · intro r hr
    simp only [startAWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [toRegsOver, hr, beq_iff_eq, ↓reduceIte]
  · simp only [PTX.V5.Tactics.reduceToRegsOver]
    have hbq : (some IType.u == some IType.s) = false := rfl
    have hp : ((2 : Int) ^ (32 : Nat)) = pow32 := rfl
    simp only [hp]
    dsimp only [qbW, batchW, quotW, workW]
    rw [mulHiW_comm (BitVec.ofNat 64 (cid L g))]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp only [nbS1W, nbS2W, hS1W, hS2W, cvtW, quotW, remW, addW, subW, mulLoW, mulHiW,
         shrW, rd]
       try simp only [PTX.V5.Core.truncBits_idem, ge_iff_le, hbq, Bool.false_eq_true,
         ↓reduceIte])

private theorem land_shift (x a b : Nat) :
    x &&& (2 ^ a * (2 ^ b - 1)) = x / 2 ^ a % 2 ^ b * 2 ^ a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show 2 ^ a * (2 ^ b - 1) = (2 ^ b - 1) <<< a by
      rw [Nat.shiftLeft_eq, Nat.mul_comm],
    show x / 2 ^ a % 2 ^ b * 2 ^ a = (x / 2 ^ a % 2 ^ b) <<< a by rw [Nat.shiftLeft_eq],
    Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  by_cases h : a ≤ i
  · have e : a + (i - a) = i := by omega
    simp [h, e, Bool.and_comm]
  · simp [h]

private theorem andNeg128 (x : Nat) : x &&& 4294967168 = x / 128 % 33554432 * 128 :=
  land_shift x 7 25

private theorem sk_signed {S : Nat} (h : S < 2 ^ 31) :
    toSigned 32 (truncBits 32 (BitVec.ofNat 64 S)) = S := by
  rw [PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega),
    PTX.V5.Arith.toSigned_ofNat_of_lt (by decide) (by omega)]

/-- The sign correction of the code's signed division of a non-negative `sk` by `128`. -/
private theorem ceil_inner {S : Nat} (hS : S < 2 ^ 31) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 S) +
      truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 25)).toNat then 0
        else truncBits 32 (BitVec.ofInt 64 (↑S / 2 ^ min (truncBits 32 (BitVec.ofInt 64 31)).toNat
          32)) >>> (truncBits 32 (BitVec.ofInt 64 25)).toNat)) = BitVec.ofNat 64 S := by
  have h25 : (truncBits 32 (BitVec.ofInt 64 25)).toNat = 25 := by decide
  have h31 : (truncBits 32 (BitVec.ofInt 64 31)).toNat = 31 := by decide
  have h0 : (S : Int) / 2 ^ min 31 32 = 0 := Int.ediv_eq_zero_of_lt (by omega) (by simp; omega)
  rw [h25, h31, h0]
  apply BitVec.eq_of_toNat_eq
  simp only [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt, BitVec.toNat_ushiftRight, Nat.reduceLeDiff, ↓reduceIte]
  simp
  omega

/-- The code's signed division of a non-negative `sk` by `128`. -/
private theorem sdiv128 {S : Nat} (hS : S < 2 ^ 31) :
    truncBits 32 (BitVec.ofInt 64 (↑S / 2 ^ min (truncBits 32 (BitVec.ofInt 64 7)).toNat 32)) =
      BitVec.ofNat 64 (S / 128) := by
  have h7 : (truncBits 32 (BitVec.ofInt 64 7)).toNat = 7 := by decide
  rw [h7]
  have e : ((S : Int) / 2 ^ min 7 32) = ((S / 128 : Nat) : Int) := by
    rw [show min 7 32 = 7 from rfl]; omega
  rw [e, PTX.V5.Arith.truncBits_ofInt (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

/-- The rounding test of the ceiling: `sk` is not a multiple of `128`. -/
private theorem round_eq {S : Nat} (hS : S < 2 ^ 31) :
    (((truncBits 32 (BitVec.ofNat 64 S)).toNat : Int) =
      ((truncBits 32 (truncBits 32 (BitVec.ofNat 64 S) &&&
        truncBits 32 (BitVec.ofInt 64 (-128)))).toNat :
        Int)) ↔ S % 128 = 0 := by
  simp only [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_and, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt, Nat.reducePow, Int.reduceNeg]
  simp only [Nat.cast_ofNat, Int.reduceMod, Int.reduceToNat, Nat.reduceMod]
  simp (disch := omega) only [Nat.mod_eq_of_lt, andNeg128]
  omega

private theorem sign_pos {S : Nat} :
    toSigned 32 (truncBits 32 (BitVec.ofInt 64 (-1))) < (S : Int) := by
  have : toSigned 32 (truncBits 32 (BitVec.ofInt 64 (-1))) = -1 := by decide
  rw [this]; omega

/-- The registers the start's ceiling writes. -/
private def startBWrites : List Nat := [732, 733, 734, 735, 736, 48, 49, 50, 737, 350]

set_option hygiene false in
/-- The start's ceiling `⌈sk / 128⌉`, for one outcome `hm` of the rounding test. -/
local macro "startB_body" : tactic => `(tactic| (
  have h1 := sk_signed hS
  have h2 := ceil_inner hS
  have h3 := sdiv128 hS
  have h4 := round_eq hS
  have h5 := sign_pos (S := S)
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · path_exec [h665, h1, h2, h3, h4, h5, hm, ne_eq, decide_true, decide_false, Bool.true_and,
      not_true_eq_false, not_false_eq_true]
    rw [PTX.V5.Cert.execPath_nil]
  all_goals try rfl
  · intro r hr
    simp only [startBWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [toRegsOver, hr, beq_iff_eq, ↓reduceIte]
  · simp only [PTX.V5.Tactics.reduceToRegsOver]
    wnorm))

/-- The path of the start's ceiling. -/
private abbrev pathStartB : List (Nat × Instr) :=
  lp [210, 211, 212, 213, 214, 215, 216, 217, 218, 219]

private theorem run_startB_mul {L : Launch} {g S : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} (hS : S < 2 ^ 31) (hm : S % 128 = 0) (h665 : regs 665 = some (b32 S)) :
    ∃ t', execPath asms L g pathStartB ⟨210, toRegsOver [] regs, cf, 0, [], none⟩ = some t' ∧
      t'.pc = 220 ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      (∀ r, r ∉ startBWrites → t'.regs r = regs r) ∧
      t'.regs 350 = some (b32 ((S + 127) / 128)) := by
  startB_body

private theorem run_startB_rem {L : Launch} {g S : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} (hS : S < 2 ^ 31) (hm : ¬ S % 128 = 0) (h665 : regs 665 = some (b32 S)) :
    ∃ t', execPath asms L g pathStartB ⟨210, toRegsOver [] regs, cf, 0, [], none⟩ = some t' ∧
      t'.pc = 220 ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      (∀ r, r ∉ startBWrites → t'.regs r = regs r) ∧
      t'.regs 350 = some (b32 ((S + 127) / 128)) := by
  startB_body

/-- The code's `add -1` of a positive word. -/
private theorem dec1 {x : Nat} (h1 : 1 ≤ x) (h2 : x < 2 ^ 32) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 x) + truncBits 32 (BitVec.ofInt 64 (-1))) =
      BitVec.ofNat 64 (x - 1) := by
  have h1' : truncBits 32 (BitVec.ofInt 64 (-1)) = BitVec.ofNat 64 4294967295 := by decide
  rw [truncBits_ofNat (n := x) h2 (by omega), h1', BitVec.ofNat_add_ofNat]
  apply BitVec.eq_of_toNat_eq
  rw [PTX.V5.Arith.truncBits_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The code's signed test at the start: the cluster has no item. -/
private theorem start_iff (hpre : Pre P L mem0) (hg : g < L.threads) :
    toSigned 32 (truncBits 32 (BitVec.ofNat 64 (totOf L))) ≤
      toSigned 32 (truncBits 32 (BitVec.ofNat 64 (cid L g))) ↔ T L g = 0 := by
  have hc := clusterOf_lt hpre hg
  have hsr := hpre.scheduleRange
  have htot := totOf_items hpre
  have h0 := lt_T_iff (g := g) (i := 0) hpre
  have hc' : cid L g < P.clusters := hc
  rw [sk_signed (by omega), sk_signed (by omega), htot]
  rw [Nat.zero_mul, Nat.add_zero] at h0
  omega

/-- The registers the start's constants write. -/
private def startCWrites : List Nat := [351, 352, 353, 830, 354, 355, 51, 3913, 3915, 3914]

private theorem run_startC (hpre : Pre P L mem0) (hg : g < L.threads) {regs : Nat → Option Value}
    {cf : Option Bool} (h350 : regs 350 = some (b32 (n L))) (h337 : regs 337 = some (sb L 0))
    (h3936 : regs 3936 = some (b32 (cid L g))) (h3903 : regs 3903 = some (b32 (totOf L))) :
    ∃ t', execPath asms L g (lp [220, 221, 222, 223, 224, 225, 226, 227, 228, 229])
      ⟨220, toRegsOver [] regs, cf, 0, [], none⟩ = some t' ∧
      t'.pc = 230 ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      (∀ r, r ∉ startCWrites → t'.regs r = regs r) ∧
      t'.regs 351 = some (b32 (n L - 1)) ∧ t'.regs 352 = some (b32 (128 * (n L - 1))) ∧
      t'.regs 353 = some (peerV L g 0) ∧ t'.regs 830 = some (sb L 24) ∧
      t'.regs 354 = some (sb L 8) ∧ t'.regs 355 = some (peerV L g 8) ∧
      t'.regs 51 = some (.pred (decide (T L g = 0))) ∧ t'.regs 3913 = some (b32 0) ∧
      t'.regs 3915 = some (b32 1) ∧ t'.regs 3914 = some (b32 1) := by
  have hn := shape_n hpre
  have hb := hpre.sharedRange
  unfold sharedBytes at hb
  have hd := dec1 (x := n L) (by omega) (by omega)
  have h7 := shl_imm (x := n L - 1) (v := 128 * (n L - 1)) 7 (by omega) (by simp; omega)
    (by omega)
  have hS := start_iff hpre hg
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · path_exec [h350, h337, h3936, h3903, hd, h7]
    peer_step 222 0 [h337]
    path_exec [h350, h337, h3936, h3903, hd, h7]
    peer_step 225 8 [h337]
    path_exec [h350, h337, h3936, h3903, hd, h7]
    rw [PTX.V5.Cert.execPath_nil]
  all_goals try rfl
  · intro r hr
    simp only [startCWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [toRegsOver, hr, beq_iff_eq, ↓reduceIte]
  · simp only [PTX.V5.Tactics.reduceToRegsOver, hS]
    and_intros
    all_goals first | rfl | wnorm

/-- The registers the first item's start writes: the windows, then the item's registers. -/
private def startD1Writes : List Nat := [4069, 4070, 4071, 356, 357, 358, 359, 360]
private def startD2Writes : List Nat := [361, 362, 738, 3910, 3911, 3913, 3914, 3908, 3915, 52]

/-- The CTA's window and the Q destinations in it. -/
private theorem run_startD1 (hpre : Pre P L mem0) (hg : g < L.threads)
    {regs : Nat → Option Value} {cf : Option Bool} (h51 : regs 51 = some (.pred false))
    (h337 : regs 337 = some (sb L 0)) :
    ∃ t', execPath asms L g (lp [230, 231, 232, 233, 234, 235, 236, 237, 238])
      ⟨230, toRegsOver [] regs, cf, 0, [], none⟩ = some t' ∧
      t'.pc = 239 ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      (∀ r, r ∉ startD1Writes → t'.regs r = regs r) ∧
      t'.regs 356 = some (win L g 0) ∧ t'.regs 357 = some (win L g 68608) ∧
      t'.regs 358 = some (win L g 84992) ∧ t'.regs 359 = some (win L g 101376) ∧
      t'.regs 360 = some (win L g 117760) := by
  have hcta : g / L.block < L.grid := cta_lt hg
  have hb := hpre.sharedRange
  unfold sharedBytes at hb
  have hsb : L.sharedBase < 2 ^ 32 := by omega
  have h4069 : truncBits 64 (truncBits 32 (BitVec.ofNat 64 (L.sharedBase + 0))) =
      BitVec.ofNat 64 L.sharedBase := by
    rw [Nat.add_zero, truncBits_ofNat hsb (by omega), truncBits_ofNat (by omega) (by omega)]
  have hsbn : (BitVec.ofNat 64 L.sharedBase).toNat = L.sharedBase := by simp; omega
  have h64 : truncBits 64 (BitVec.ofNat 64 L.sharedBase) = BitVec.ofNat 64 L.sharedBase :=
    truncBits_ofNat (by omega) (by omega)
  have w1 := win_imm (c := g / L.block) (x := L.sharedBase) (v := L.sharedBase + 68608) 68608
    (by omega) (by simp) (by omega)
  have w2 := win_imm (c := g / L.block) (x := L.sharedBase) (v := L.sharedBase + 84992) 84992
    (by omega) (by simp) (by omega)
  have w3 := win_imm (c := g / L.block) (x := L.sharedBase) (v := L.sharedBase + 101376) 101376
    (by omega) (by simp) (by omega)
  have w4 := win_imm (c := g / L.block) (x := L.sharedBase) (v := L.sharedBase + 117760) 117760
    (by omega) (by simp) (by omega)
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · path_exec [h51, h337, hg, hcta, hsb, readSharedAddress, h4069, hsbn, h64, or_true, true_or,
      and_self, and_true, Bool.false_and, Bool.true_and, w1, w2, w3, w4]
    rw [PTX.V5.Cert.execPath_nil]
  all_goals try rfl
  · intro r hr
    simp only [startD1Writes, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [toRegsOver, hr, beq_iff_eq, ↓reduceIte]
  · simp only [PTX.V5.Tactics.reduceToRegsOver]
    and_intros
    all_goals wnorm

/-- The code's `add -2` of a word. -/
private theorem dec2 {x : Nat} (h2 : x < 2 ^ 32) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 x) + truncBits 32 (BitVec.ofInt 64 (-2))) =
      BitVec.ofNat 64 ((x + 4294967294) % 4294967296) := by
  have h2' : truncBits 32 (BitVec.ofInt 64 (-2)) = BitVec.ofNat 64 4294967294 := by decide
  rw [truncBits_ofNat (n := x) h2 (by omega), h2', BitVec.ofNat_add_ofNat]
  apply BitVec.eq_of_toNat_eq
  rw [PTX.V5.Arith.truncBits_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The first item's registers. -/
private theorem run_startD2 (hpre : Pre P L mem0) {regs : Nat → Option Value}
    {cf : Option Bool}
    (h350 : regs 350 = some (b32 (n L))) (h3909 : regs 3909 = some (.bits 32 (batchW L g 0)))
    (h668 : regs 668 = some (b32 (heads L))) (h346 : regs 346 = some (.bits 32 (qbW L g 0)))
    (h3936 : regs 3936 = some (b32 (cid L g)))
    (h347 : regs 347 = some (.bits 32 (mulLoW (qbW L g 0) (BitVec.ofNat 64 (nb L)))))
    (h338 : regs 338 = some (b32 (rank L g))) :
    ∃ t', execPath asms L g (lp [239, 240, 241, 242, 243, 244, 245, 246, 247, 248])
      ⟨239, toRegsOver [] regs, cf, 0, [], none⟩ = some t' ∧
      t'.pc = 249 ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      (∀ r, r ∉ startD2Writes → t'.regs r = regs r) ∧
      t'.regs 361 = some (.bits 32 (GW L)) ∧
      t'.regs 362 = some (b32 ((n L + 4294967294) % 4294967296)) ∧
      t'.regs 3910 = some (.bits 32 (headW L g 0)) ∧
      t'.regs 3911 = some (.bits 32 (mblkW L g 0)) ∧ t'.regs 3913 = some (b32 0) ∧
      t'.regs 3914 = some (b32 1) ∧ t'.regs 3908 = some (.bits 32 (workW L g 0)) ∧
      t'.regs 3915 = some (b32 1) ∧
      t'.regs 52 = some (.pred (decide (rank L g ≠ 0))) := by
  have hn := shape_n hpre
  have hrk : rank L g < 2 := Nat.mod_lt _ (by decide)
  have hd := dec2 (x := n L) (by omega)
  have hG : (L.nclusteridOf (g / L.block)).get Dim.x = G L := by
    simp [Launch.oneDim_nclusteridOf hpre.oneDimLaunch.1, Dim3.get, G]
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · path_exec [h350, h3909, h668, h346, h3936, h347, h338, hd]
    rw [PTX.V5.Cert.execPath_nil]
  all_goals try rfl
  · intro r hr
    simp only [startD2Writes, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [toRegsOver, hr, beq_iff_eq, ↓reduceIte]
  · simp only [PTX.V5.Tactics.reduceToRegsOver, hG]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [GW]
    · wnorm
    · simp only [headW, remW, subW, mulLoW, rd, PTX.V5.Core.truncBits_idem]
    · simp only [mblkW, remW, subW, mulLoW, rd, workW, PTX.V5.Core.truncBits_idem]
    · wnorm
    · wnorm
    · simp only [workW]
    · wnorm
    · wnorm

private theorem run_startD (hpre : Pre P L mem0) (hg : g < L.threads) {regs : Nat → Option Value}
    {cf : Option Bool} (h51 : regs 51 = some (.pred false)) (h337 : regs 337 = some (sb L 0))
    (h350 : regs 350 = some (b32 (n L))) (h3909 : regs 3909 = some (.bits 32 (batchW L g 0)))
    (h668 : regs 668 = some (b32 (heads L))) (h346 : regs 346 = some (.bits 32 (qbW L g 0)))
    (h3936 : regs 3936 = some (b32 (cid L g)))
    (h347 : regs 347 = some (.bits 32 (mulLoW (qbW L g 0) (BitVec.ofNat 64 (nb L)))))
    (h338 : regs 338 = some (b32 (rank L g))) :
    ∃ t', execPath asms L g (lp [230, 231, 232, 233, 234, 235, 236, 237, 238] ++
      lp [239, 240, 241, 242, 243, 244, 245, 246, 247, 248]) ⟨230, toRegsOver [] regs, cf, 0, [],
        none⟩ = some t' ∧ t'.pc = 249 ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      (∀ r, r ∉ startD1Writes → r ∉ startD2Writes → t'.regs r = regs r) ∧
      t'.regs 356 = some (win L g 0) ∧ t'.regs 357 = some (win L g 68608) ∧
      t'.regs 358 = some (win L g 84992) ∧ t'.regs 359 = some (win L g 101376) ∧
      t'.regs 360 = some (win L g 117760) ∧ t'.regs 361 = some (.bits 32 (GW L)) ∧
      t'.regs 362 = some (b32 ((n L + 4294967294) % 4294967296)) ∧
      t'.regs 3910 = some (.bits 32 (headW L g 0)) ∧
      t'.regs 3911 = some (.bits 32 (mblkW L g 0)) ∧ t'.regs 3913 = some (b32 0) ∧
      t'.regs 3914 = some (b32 1) ∧ t'.regs 3908 = some (.bits 32 (workW L g 0)) ∧
      t'.regs 3915 = some (b32 1) ∧
      t'.regs 52 = some (.pred (decide (rank L g ≠ 0))) := by
  obtain ⟨t1, hx1, p1, s1, a1, f1, fr1, e356, e357, e358, e359, e360⟩ :=
    run_startD1 (cf := cf) hpre hg h51 h337
  have k : ∀ r, r ∉ startD1Writes → ∀ {v}, regs r = some v → t1.regs r = some v :=
    fun r h _ hv => (fr1 r h).trans hv
  obtain ⟨t2, hx2, p2, s2, a2, f2, fr2, e361, e362, e3910, e3911, e3913, e3914, e3908, e3915,
    e52⟩ := run_startD2 (cf := t1.cf) hpre (k 350 (by decide) h350) (k 3909 (by decide) h3909)
      (k 668 (by decide) h668) (k 346 (by decide) h346) (k 3936 (by decide) h3936)
      (k 347 (by decide) h347) (k 338 (by decide) h338)
  refine ⟨t2, ?_, p2, s2, a2, f2, fun r h1 h2 => (fr2 r h2).trans (fr1 r h1),
    (fr2 _ (by decide)).trans e356, (fr2 _ (by decide)).trans e357,
    (fr2 _ (by decide)).trans e358, (fr2 _ (by decide)).trans e359,
    (fr2 _ (by decide)).trans e360, e361, e362, e3910, e3911, e3913, e3914, e3908, e3915, e52⟩
  rw [PTX.V5.Cert.execPath_append, hx1, Option.bind_some, execPath_over f1, p1, s1, a1, hx2]

/-- The start's path before its branch on the item count. -/
private abbrev pathStartABC : List (Nat × Instr) :=
  lp [195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209] ++
    pathStartB ++ lp [220, 221, 222, 223, 224, 225, 226, 227, 228, 229]

/-- **The start's constants**: the coordinates of the first item, `n` and the barriers. -/
private theorem run_startABC (hpre : Pre P L mem0) (hg : g < L.threads)
    {regs : Nat → Option Value} {cf : Option Bool}
    (h309 : regs 309 = some (.bits 16 (BitVec.ofNat 64 (nbS1 L))))
    (h310 : regs 310 = some (.bits 16 (BitVec.ofNat 64 (nbS2 L))))
    (h311 : regs 311 = some (.bits 16 (BitVec.ofNat 64 (hS1 L))))
    (h312 : regs 312 = some (.bits 16 (BitVec.ofNat 64 (hS2 L))))
    (h667 : regs 667 = some (b32 (nbMul L))) (h3936 : regs 3936 = some (b32 (cid L g)))
    (h666 : regs 666 = some (b32 (nb L))) (h669 : regs 669 = some (b32 (hMul L)))
    (h665 : regs 665 = some (b32 (skOf L))) (h337 : regs 337 = some (sb L 0))
    (h3903 : regs 3903 = some (b32 (totOf L))) :
    ∃ t', execPath asms L g pathStartABC ⟨195, toRegsOver [] regs, cf, 0, [], none⟩ = some t' ∧
      t'.pc = 230 ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      (∀ r, r ∉ startAWrites → r ∉ startBWrites → r ∉ startCWrites → t'.regs r = regs r) ∧
      t'.regs 344 = some (.bits 32 (nbS1W L)) ∧ t'.regs 345 = some (.bits 32 (nbS2W L)) ∧
      t'.regs 348 = some (.bits 32 (hS1W L)) ∧ t'.regs 349 = some (.bits 32 (hS2W L)) ∧
      t'.regs 346 = some (.bits 32 (qbW L g 0)) ∧
      t'.regs 347 = some (.bits 32 (mulLoW (qbW L g 0) (BitVec.ofNat 64 (nb L)))) ∧
      t'.regs 3909 = some (.bits 32 (batchW L g 0)) ∧ t'.regs 350 = some (b32 (n L)) ∧
      t'.regs 351 = some (b32 (n L - 1)) ∧ t'.regs 352 = some (b32 (128 * (n L - 1))) ∧
      t'.regs 353 = some (peerV L g 0) ∧ t'.regs 830 = some (sb L 24) ∧
      t'.regs 354 = some (sb L 8) ∧ t'.regs 355 = some (peerV L g 8) ∧
      t'.regs 51 = some (.pred (decide (T L g = 0))) ∧ t'.regs 3913 = some (b32 0) ∧
      t'.regs 3915 = some (b32 1) ∧ t'.regs 3914 = some (b32 1) := by
  have hS : skOf L < 2 ^ 31 := by have := skOf_eq hpre; have := hpre.skRange; omega
  obtain ⟨t1, hx1, p1, s1, a1, f1, fr1, e344, e345, e348, e349, e346, e347, e3909⟩ :=
    run_startA (cf := cf) h309 h310 h311 h312 h667 h3936 h666 h669
  have h665' : t1.regs 665 = some (b32 (skOf L)) := (fr1 665 (by decide)).trans h665
  obtain ⟨t2, hx2, p2, s2, a2, f2, fr2, e350⟩ : ∃ t', execPath asms L g pathStartB
      ⟨210, toRegsOver [] t1.regs, t1.cf, 0, [], none⟩ = some t' ∧
      t'.pc = 220 ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      (∀ r, r ∉ startBWrites → t'.regs r = t1.regs r) ∧
      t'.regs 350 = some (b32 ((skOf L + 127) / 128)) := by
    by_cases hm : skOf L % 128 = 0
    · exact run_startB_mul hS hm h665'
    · exact run_startB_rem hS hm h665'
  have g337 : t2.regs 337 = some (sb L 0) :=
    (fr2 337 (by decide)).trans ((fr1 337 (by decide)).trans h337)
  have g3936 : t2.regs 3936 = some (b32 (cid L g)) :=
    (fr2 3936 (by decide)).trans ((fr1 3936 (by decide)).trans h3936)
  have g3903 : t2.regs 3903 = some (b32 (totOf L)) :=
    (fr2 3903 (by decide)).trans ((fr1 3903 (by decide)).trans h3903)
  obtain ⟨t3, hx3, p3, s3, a3, f3, fr3, c351, c352, c353, c830, c354, c355, c51, c3913, c3915,
    c3914⟩ := run_startC (cf := t2.cf) hpre hg e350 g337 g3936 g3903
  refine ⟨t3, ?_, p3, s3, a3, f3, ?_, ?_⟩
  · rw [PTX.V5.Cert.execPath_append, PTX.V5.Cert.execPath_append, hx1, Option.bind_some,
      execPath_over f1, p1, s1, a1, hx2, Option.bind_some, execPath_over f2, p2, s2, a2, hx3]
  · intro r ha hb hc
    rw [fr3 r hc, fr2 r hb, fr1 r ha]
  · have k := fun r (hc : r ∉ startCWrites) (hb : r ∉ startBWrites) => (fr3 r hc).trans (fr2 r hb)
    exact ⟨(k _ (by decide) (by decide)).trans e344, (k _ (by decide) (by decide)).trans e345,
      (k _ (by decide) (by decide)).trans e348, (k _ (by decide) (by decide)).trans e349,
      (k _ (by decide) (by decide)).trans e346, (k _ (by decide) (by decide)).trans e347,
      (k _ (by decide) (by decide)).trans e3909, (fr3 _ (by decide)).trans e350, c351, c352,
      c353, c830, c354, c355, c51, c3913, c3915, c3914⟩

set_option hygiene false in
/-- A register of the start's state at a branch: by the frames of the start's runs. -/
local macro "start_reg" : tactic => `(tactic| first
  | assumption
  | exact (fr _ (by decide) (by decide) (by decide)).trans (by assumption)
  | exact (fr4 _ (by decide) (by decide)).trans (by assumption)
  | exact (fr4 _ (by decide) (by decide)).trans ((fr _ (by decide) (by decide) (by decide)).trans
      (by assumption))
  | wnorm)

theorem step_setMaxReg (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.setMaxReg, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_setMaxReg_1 rfl (fun _ _ => rfl) ?_
  intro t e u ha _ hf
  obtain rfl := fires_setMaxReg_cont hf
  clear hf
  src_lit
  obtain ⟨sW, sS, sR, sT, sC, sK, sNb, sNbM, sH, sHM, sA, sB, sHA, sHB, sQ0, sMK, sMQ, sMV⟩ := hS
  ldr_regs
  obtain ⟨t3, hx, p3, s3, a3, f3, fr, e344, e345, e348, e349, e346, e347, e3909, e350, c351,
    c352, c353, c830, c354, c355, c51, c3913, c3915, c3914⟩ :=
    run_startABC (cf := cf) hpre hg sA sB sHA sHB sNbM sC sNb sHM sK sS sT
  have hb := hpre.sharedRange
  unfold sharedBytes at hb
  have hrk : rank L g < 2 := Nat.mod_lt _ (by decide)
  have g337 : t3.regs 337 = some (sb L 0) := (fr 337 (by decide) (by decide) (by decide)).trans sS
  have g338 : t3.regs 338 = some (b32 (rank L g)) :=
    (fr 338 (by decide) (by decide) (by decide)).trans sR
  by_cases hT : T L g = 0
  · have c51' : t3.regs 51 = some (.pred true) := by rw [c51]; simp [hT]
    refine .lands (d' := (⟨.drain 0, 0, 0, 0, 1, 1⟩ : D)) (by simp [next, hT])
      (path := pathStartABC ++ lp [230, 467, 468, 469, 470])
      (Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
        (by lp_table) (by lp_table)) (by lp_table)) (by lp_table)) ?_
    apply Exists.intro; refine ⟨?_, ?_, ?_⟩
    · rw [PTX.V5.Cert.execPath_append, hx, Option.bind_some, execPath_over f3, p3, s3, a3]
      path_exec [c51', g337, g338, c3913]
      rw [PTX.V5.Cert.execPath_nil]
    · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      dsimp only [SiteRegs, DrainRegs]
      ldr_regs
      simp only [PTX.V5.Tactics.reduceToRegsOver, sAfter, pAfter, Fin.isValue, Fin.val_zero]
      and_intros
      all_goals first
        | start_reg
        | (intro _; start_reg)
    · exact ⟨by decide, by decide, by decide, nofun, by simp [Site.inTrip],
        by simp [Site.leadOnly], by intro u j h; rcases h with h | h <;> cases h⟩
  · have c51' : t3.regs 51 = some (.pred false) := by rw [c51]; simp [hT]
    obtain ⟨t4, hx4, p4, s4, a4, f4, fr4, d356, d357, d358, d359, d360, d361, d362, d3910, d3911,
      d3913, d3914, d3908, d3915, d52⟩ :=
      run_startD (cf := t3.cf) hpre hg c51' g337 e350 e3909
        ((fr 668 (by decide) (by decide) (by decide)).trans sH) e346
        ((fr 3936 (by decide) (by decide) (by decide)).trans sC) e347 g338
    refine .lands (d' := (⟨.head, 0, 0, 0, 1, 1⟩ : D)) (by simp [next, Nat.pos_of_ne_zero hT])
      (path := pathStartABC ++ (lp [230, 231, 232, 233, 234, 235, 236, 237, 238] ++
        lp [239, 240, 241, 242, 243, 244, 245, 246, 247, 248]))
      (Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
        (by lp_table) (by lp_table)) (by lp_table))
        (Step.checkCodeTable_append (by lp_table) (by lp_table))) ?_
    refine ⟨t4, ?_, ?_, ?_⟩
    · rw [PTX.V5.Cert.execPath_append, hx, Option.bind_some, execPath_over f3, p3, s3, a3, hx4]
    · refine ⟨p4, s4, a4, f4, ?_⟩
      dsimp only [SiteRegs, ItemRegs, LoopRegs, RingRegs]
      ldr_regs
      and_intros
      all_goals start_reg
    · exact ⟨by decide, by decide, by decide, fun _ => Nat.pos_of_ne_zero hT,
        by simp [Site.inTrip], by simp [Site.leadOnly],
        by intro u j h; rcases h with h | h <;> cases h⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Loader
