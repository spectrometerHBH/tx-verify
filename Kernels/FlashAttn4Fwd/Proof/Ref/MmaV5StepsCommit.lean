-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tc
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.Domain.Trace
public import Lemmas.Exec.Execution.EventFrameSource
public import Tactics.PccClose
public import Kernels.FlashAttn4Fwd.Proof.Ref.MmaDef
public import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5Common
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
public meta import Lean
import Mathlib.Tactic.FinCases
public import Lemmas.V5.ThreadKit


public section

/-! # MMA warp entry, Q descriptor broadcast, and commit steps -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Mma
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step Mma.V5

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section Steps
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

private theorem run_setMaxReg (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.setMaxReg, i, tr, base⟩ ⟨.alloc, i, tr, base⟩ 542 [] [542] := by
  mma_run []

theorem step_setMaxReg (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.setMaxReg, i, tr, base⟩ := by
  have hc := code_at (pc := 541) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_setMaxReg i tr base) hat
    (next_mk (show t.pc = 541 from hat.1) hat.2.2.2.1)
  · simp [next]
  · decide
  · exact ⟨⟨hi.1.t, nofun, trivial⟩, nofun⟩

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

private theorem sdiv128 {S : Nat} (hS : S < 2 ^ 31) :
    truncBits 32 (BitVec.ofInt 64 (toSigned 32 (BitVec.ofNat 64 S) /
      2 ^ min (truncBits 32 (BitVec.ofInt 64 7)).toNat 32)) = BitVec.ofNat 64 (S / 128) := by
  have h7 : (truncBits 32 (BitVec.ofInt 64 7)).toNat = 7 := by decide
  rw [h7, PTX.V5.Arith.toSigned_ofNat_of_lt (by decide) (by omega)]
  have e : ((S : Int) / 2 ^ min 7 32) = ((S / 128 : Nat) : Int) := by
    rw [show min 7 32 = 7 from rfl]; omega
  rw [e, PTX.V5.Arith.truncBits_ofInt (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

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

private theorem p102 {S : Nat} (hS : S < 2 ^ 31) (hp : 0 < S) :
    decide (toSigned 32 (truncBits 32 (BitVec.ofInt 64 (Int.negSucc 0))) < (S : Int)) = true := by
  have : toSigned 32 (truncBits 32 (BitVec.ofInt 64 (Int.negSucc 0))) = -1 := by decide
  rw [this]; simp; omega

private theorem p103 {S : Nat} (hS : S < 2 ^ 31) (h128 : S % 128 = 0) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 S) &&&
      truncBits 32 (BitVec.ofInt 64 (Int.negSucc 127))) = truncBits 32 (BitVec.ofNat 64 S) := by
  have hm : (truncBits 32 (BitVec.ofInt 64 (Int.negSucc 127))).toNat = 2 ^ 7 * (2 ^ 25 - 1) := by
    decide
  apply BitVec.eq_of_toNat_eq
  simp only [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_and, BitVec.toNat_ofNat] at hm ⊢
  rw [hm, show S % 2 ^ 64 % 2 ^ 32 = S by omega, land_shift]
  omega

private theorem trips_word {S : Nat} (h1 : 128 ≤ S) (h2 : S < 2 ^ 31) :
    (((S : Int) / 2 ^ min 7 32 % ((4294967296 : Nat) : Int)).toNat + 0 +
      (Int.negSucc 0 % ((4294967296 : Nat) : Int)).toNat) % 4294967296 = S / 128 - 1 := by
  have e : (S : Int) / 2 ^ min 7 32 = ((S / 128 : Nat) : Int) := by
    rw [show min 7 32 = 7 from rfl]; omega
  rw [e]
  omega

private theorem ncl_word (hpre : Pre P L mem0) (g : Nat) :
    (L.nclusteridOf (g / L.block)).get Dim.x % 4294967296 = clusters L := by
  rw [Launch.oneDim_nclusteridOf hpre.oneDimLaunch.1]
  have := hpre.scheduleRange
  simp only [Dim3.get, clusters, hpre.grid, hpre.cluster]
  omega

private theorem first_item (L : Launch) (g : Nat) :
    work L g 0 = clusterOf L g ∧ pPar L 0 0 = 0 ∧ kvSlot L 0 0 = 0 ∧ kvPar L 0 0 = 0 := by
  simp [work, pPar, pBase, kvSlot, kvUse, kvBase, kvPar]

private theorem run_shflQ_none (hpre : Pre P L mem0) (hg : g < L.threads) (i tr : Nat)
    (base : Value) (hn : totOf L ≤ clusterOf L g) :
    Runs mlook L g ⟨.shflQ, i, tr, base⟩ ⟨.relinquish, 0, 0, base⟩ 551
      [(rQDst, b32 (qLo L false))] (List.range' 551 19) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have htot := totOf_lt hpre
  have hclu : clusterOf L g < 2 ^ 31 := by
    have := clusterOf_lt hpre hg; have := clusters_le hpre; omega
  mma_run [ts_ofNat htot, ts_ofNat hclu, hn, decide_true]

private theorem run_shflQ_lead (hpre : Pre P L mem0) (hg : g < L.threads) (i tr : Nat)
    (base : Value) (hr0 : rank L g = 0) (hw : clusterOf L g < totOf L) :
    Runs mlook L g ⟨.shflQ, i, tr, base⟩ ⟨.qWait 0, 0, 0, base⟩ 551
      [(rQDst, b32 (qLo L false))] (List.range' 551 44) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have htot := totOf_lt hpre
  have hclu : clusterOf L g < 2 ^ 31 := by
    have := clusterOf_lt hpre hg; have := clusters_le hpre; omega
  have hn : ¬ totOf L ≤ clusterOf L g := by omega
  have hsk := hpre.skRange
  have hsk128 := hpre.skDiv128
  rw [← skOf_eq hpre] at hsk hsk128
  have htp : trips L = skOf L / 128 := by unfold trips; omega
  have hcta : ctaOf L g % 2 = 0 := hr0
  have hsp : 0 < skOf L := by rw [skOf_eq hpre]; exact hpre.skPos
  have h128 : 128 ≤ skOf L := by omega
  obtain ⟨f1, f2, f3, f4⟩ := first_item L g
  mma_run [ts_ofNat htot, ts_ofNat hclu, ts_ofNat hsk, hn, decide_false, decide_true,
    ceil_inner hsk, sdiv128 hsk, p102 hsk hsp, p103 hsk hsk128, Bool.true_and, htp,
    ne_eq, not_true_eq_false, decide_false,
    hcta, t32_zero, t32_toNat (show 0 < 2 ^ 32 by decide),
    trips_word h128 hsk, ncl_word hpre g, f1, f2, f3, f4]
/-! ### The odd CTA's item loop

On the odd CTA the item loop performs no event: from the broadcast it runs the loop's test
`[1113, 1114, 1115, 593, 594]` once per item of the cluster, then leaves to the
relinquishment. -/

/-- The registers of the odd CTA's loop at item `k`. -/
private def oddTbl (L : Launch) (g : Nat) (base : Value) (k : Nat) : List (Nat × Value) :=
  [(rBase, base), (rTot, b32 (totOf L)), (rClusters, b32 (clusters L)),
    (rWork, b32 (work L g k))]

/-- The concrete state of the odd CTA's loop test of item `k + 1`. -/
private def OddAt (L : Launch) (g : Nat) (base : Value) (k : Nat) (t : TState) : Prop :=
  t.pc = 1113 ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧
    Prologue.Base L g 12 (rankOf L g) t ∧ RegsHold t (oddTbl L g base k)

private theorem odd_over {base : Value} {k : Nat} {t : TState} {m : List (Nat × Value)}
    {sub : Nat} {acc : List Value} {cf : Option Bool}
    (hB : Prologue.Base L g 12 (rankOf L g) t)
    (hfr : baseRegs.all (freshFrom (m.map Prod.fst)) = true) (hs : sub = 0) (ha : acc = [])
    (hR : RegsHold ⟨1113, toRegsOver m t.regs, cf, sub, acc, none⟩ (oddTbl L g base k)) :
    OddAt L g base k ⟨1113, toRegsOver m t.regs, cf, sub, acc, none⟩ :=
  ⟨rfl, hs, ha, rfl, base_frame hB fun r hr =>
    toRegsOver_of_fresh (List.all_eq_true.mp hfr r hr), hR⟩

-- Run a path to the odd CTA's loop state and close its registers.
set_option hygiene false in
local macro "odd_land" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [reduceMPath, Int.ofNat_eq_natCast, Nat.cast_ofNat]
  apply Exists.intro; constructor
  · mma_steps [hR, hB.sk, hB.smem, hB.warp, hB.parity, hB.rank, hB.mask, hB.lead, hB.cluster,
      hB.bar16, hB.bar128, hB.bar160, hB.bar192, hB.bar240, hB.bar256, hB.bar272, hB.bar320,
      Prologue.sb, $ts,*]
  · refine odd_over hB ?_ (by first | (rw [hs] <;> rfl) | rfl) (by first | rfl | exact ha) ?_
    · simp only [List.map_cons, List.map_nil] <;> decide
    simp only [oddTbl, RegsHold]
    all_goals try simp only [PTX.V5.Tactics.reduceToRegsOver, hR, hB.smem, Prologue.sb,
      and_true, true_and]
    all_goals try and_intros
    all_goals reg_close [$ts,*]))

private theorem run_shflQ_odd (hpre : Pre P L mem0) (hg : g < L.threads) (i tr : Nat)
    (base : Value) (hr1 : rank L g ≠ 0) (hw : clusterOf L g < totOf L) (t : TState)
    (hat : AtD L g ⟨.shflQ, i, tr, base⟩ t) :
    ∃ t', execPath [] L g (lkPath mlook (List.range' 551 44))
      ⟨551, toRegsOver [(rQDst, b32 (qLo L false))] t.regs, t.cf, t.sub, t.acc, none⟩ = some t' ∧
      OddAt L g base 0 t' := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have htot := totOf_lt hpre
  have hclu : clusterOf L g < 2 ^ 31 := by
    have := clusterOf_lt hpre hg; have := clusters_le hpre; omega
  have hn : ¬ totOf L ≤ clusterOf L g := by omega
  have hsk := hpre.skRange
  have hsk128 := hpre.skDiv128
  rw [← skOf_eq hpre] at hsk hsk128
  have hcta : ctaOf L g % 2 = 1 := by unfold rank at hr1; unfold ctaOf; omega
  have hsp : 0 < skOf L := by rw [skOf_eq hpre]; exact hpre.skPos
  have h128 : 128 ≤ skOf L := by omega
  obtain ⟨f1, f2, f3, f4⟩ := first_item L g
  mma_open
  odd_land [ts_ofNat htot, ts_ofNat hclu, ts_ofNat hsk, hn, decide_false, decide_true,
    ceil_inner hsk, p102 hsk hsp, p103 hsk hsk128, Bool.true_and,
    ne_eq, not_true_eq_false, decide_false, hcta, t32_zero, t32_toNat (show 1 < 2 ^ 32 by decide),
    trips_word h128 hsk, ncl_word hpre g, f1, f2, f3, f4]

/-- The loop's test bounds: the next item stays below `2^31`. -/
private theorem odd_bound (hpre : Pre P L mem0) {k : Nat} (hk : work L g k < totOf L) :
    work L g (k + 1) < 2 ^ 31 ∧ clusters L < 2 ^ 31 := by
  have h1 := hpre.scheduleRange
  have h2 := totOf_eq hpre
  have hc : clusters L = P.clusters := by
    simp only [clusters, hpre.grid, hpre.cluster]; omega
  rw [work_succ']
  omega

/-- One pass of the odd CTA's loop: the next item is below the count. -/
private theorem odd_body (hpre : Pre P L mem0) {base : Value} {k : Nat} {s : TState}
    (h : OddAt L g base k s) (hk : work L g k < totOf L) (hk1 : work L g (k + 1) < totOf L)
    (hr1 : rank L g ≠ 0) :
    ∃ s', execPath [] L g (lkPath mlook [1113, 1114, 1115, 593, 594]) s = some s' ∧
      OddAt L g base (k + 1) s' := by
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := s
  obtain ⟨hpc, hs, ha, hflt, hB, hR⟩ := h
  simp only at hpc hs ha hflt
  subst hpc hflt
  simp only [oddTbl, RegsHold, and_true] at hR
  have htot := totOf_lt hpre
  obtain ⟨hb1, hbc⟩ := odd_bound hpre hk
  have hcta : ctaOf L g % 2 = 1 := by unfold rank at hr1; unfold ctaOf; omega
  have hpar : regs 338 = some (b32 (ctaOf L g % 2)) := hB.parity
  have hws := work_succ' L g k
  change ∃ s', execPath [] L g _ ⟨1113, toRegsOver [] regs, cf, sub, acc, none⟩ = some s' ∧ _
  odd_land [ts_ofNat htot, ts_ofNat hb1, add_word (show work L g k + clusters L < 2 ^ 32 by omega),
    ← hws, hk1, decide_true, hpar, hcta, t32_zero, t32_toNat (show 1 < 2 ^ 32 by decide), ne_eq,
    not_false_eq_true, one_ne_zero]

/-- The odd CTA's last test: past the items, to the relinquishment. -/
private theorem odd_exit (hpre : Pre P L mem0) {base : Value} {k : Nat} {s : TState}
    (h : OddAt L g base k s) (hk : work L g k < totOf L) (hk1 : totOf L ≤ work L g (k + 1)) :
    ∃ s', execPath [] L g (lkPath mlook [1113, 1114, 1115]) s = some s' ∧
      AtD L g ⟨.relinquish, 0, 0, base⟩ s' := by
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := s
  obtain ⟨hpc, hs, ha, hflt, hB, hR⟩ := h
  simp only at hpc hs ha hflt
  subst hpc hflt
  simp only [oddTbl, RegsHold, and_true] at hR
  have htot := totOf_lt hpre
  obtain ⟨hb1, hbc⟩ := odd_bound hpre hk
  have hws := work_succ' L g k
  have hn : ¬ work L g (k + 1) < totOf L := by omega
  change ∃ s', execPath [] L g _ ⟨1113, toRegsOver [] regs, cf, sub, acc, none⟩ = some s' ∧ _
  mma_land [ts_ofNat htot, ts_ofNat hb1,
    add_word (show work L g k + clusters L < 2 ^ 32 by omega), ← hws, hn, decide_false]

/-- The PCs of `m` passes of the odd CTA's loop and its last test. -/
private def oddPcs (m : Nat) : List Nat :=
  (List.replicate m [1113, 1114, 1115, 593, 594]).flatten ++ [1113, 1114, 1115]

private theorem work_mono (L : Launch) (g : Nat) {a b : Nat} (h : a ≤ b) :
    work L g a ≤ work L g b := by
  unfold work; have := Nat.mul_le_mul_right (clusters L) h; omega

private theorem odd_loop (hpre : Pre P L mem0) {base : Value} (hr1 : rank L g ≠ 0) :
    ∀ m k s, OddAt L g base k s → work L g k < totOf L → work L g (k + m) < totOf L →
      totOf L ≤ work L g (k + m + 1) →
      ∃ s', execPath [] L g (lkPath mlook (oddPcs m)) s = some s' ∧
        AtD L g ⟨.relinquish, 0, 0, base⟩ s'
  | 0, _, _, h, hk, _, hx => odd_exit hpre h hk hx
  | m + 1, k, s, h, hk, hm, hx => by
    have hk1 : work L g (k + 1) < totOf L :=
      Nat.lt_of_le_of_lt (work_mono L g (by omega)) hm
    obtain ⟨s1, hx1, h1⟩ := odd_body hpre h hk hk1 hr1
    obtain ⟨s2, hx2, h2⟩ := odd_loop hpre hr1 m (k + 1) s1 h1 hk1
      (by rw [show k + 1 + m = k + (m + 1) by omega]; exact hm)
      (by rw [show k + 1 + m + 1 = k + (m + 1) + 1 by omega]; exact hx)
    refine ⟨s2, ?_, h2⟩
    have e : lkPath mlook (oddPcs (m + 1)) =
        lkPath mlook [1113, 1114, 1115, 593, 594] ++ lkPath mlook (oddPcs m) := by
      simp only [oddPcs, List.replicate_succ, List.flatten_cons, lkPath, List.map_append,
        List.append_assoc]
    rw [e, execPath_append, hx1, Option.bind_some, hx2]

private theorem good_app (a b : List Nat) :
    goodPath mlook (a ++ b) = (goodPath mlook a && goodPath mlook b) := List.all_append

private theorem good_rep : ∀ m : Nat,
    goodPath mlook (List.replicate m [1113, 1114, 1115, 593, 594]).flatten = true
  | 0 => rfl
  | m + 1 => by
    rw [List.replicate_succ, List.flatten_cons, good_app, good_rep m]
    decide

private theorem oddPcs_good (m : Nat) :
    goodPath mlook (List.range' 551 44 ++ oddPcs m) = true := by
  rw [oddPcs, good_app, good_app, good_rep m]
  decide

/-- The odd CTA's end: past the items of its cluster. -/
private theorem odd_end (hpre : Pre P L mem0) (hw : work L g 0 < totOf L) :
    ∃ m, work L g (0 + m) < totOf L ∧ totOf L ≤ work L g (0 + m + 1) := by
  classical
  have hc : 0 < clusters L := by
    have := hpre.clustersPos
    simp only [clusters, hpre.grid, hpre.cluster]; omega
  have hex : ∃ j, totOf L ≤ work L g j :=
    ⟨totOf L, by unfold work; have := Nat.le_mul_of_pos_right (totOf L) hc; omega⟩
  have hT := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0] at hT; omega
    · exact h0
  refine ⟨Nat.find hex - 1, ?_, ?_⟩
  · exact Nat.lt_of_not_le (Nat.find_min hex (by omega))
  · rw [show 0 + (Nat.find hex - 1) + 1 = Nat.find hex by omega]; exact hT

/-- The broadcast of the Q descriptor: lane 0's value, then the first item's Q poll on the
leader CTA, or the end (no item; the odd CTA, through its item loop). -/
theorem step_shflQ (hpre : Pre P L mem0) (hg : g < L.threads) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shflQ, i, tr, base⟩ := by
  have hc := code_at (pc := 550) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 (qLo L false)
  swap
  · exact Step.Post.stop (by simp [next, he, hv])
  subst hv
  have hu := next_set_mk (r := rQDst) (v := b32 (qLo L false)) (show t.pc = 550 from hat.1)
    hat.2.2.2.1
  by_cases hnone : totOf L ≤ clusterOf L g
  · have hn : ¬ (rank L g = 0 ∧ work L g 0 < totOf L) := by simp [work]; omega
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shflQ_none hpre hg i tr base hnone) hat hu
    · simp [next, he, firstItem, hn]
    · decide
    · exact ⟨⟨.inl rfl, nofun, trivial⟩, nofun⟩
  have hw : clusterOf L g < totOf L := by omega
  have hw0 : work L g 0 < totOf L := by simp [work]; omega
  by_cases hr0 : rank L g = 0
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_shflQ_lead hpre hg i tr base hr0 hw) hat hu
    · simp [next, he, firstItem, hr0, hw0]
    · decide
    · exact ⟨⟨.inl rfl, fun _ => ⟨hw0, hr0⟩, rfl⟩, nofun⟩
  · have hn : ¬ (rank L g = 0 ∧ work L g 0 < totOf L) := fun h => hr0 h.1
    obtain ⟨m, hm, hx⟩ := odd_end hpre hw0
    obtain ⟨s1, hx1, h1⟩ := run_shflQ_odd hpre hg i tr base hr0 hw t hat
    obtain ⟨s2, hx2, h2⟩ := odd_loop hpre hr0 m 0 s1 h1 hw0 hm hx
    rw [hu]
    refine post_path mlook_ok (d' := ⟨.relinquish, 0, 0, base⟩)
      (pcs := List.range' 551 44 ++ oddPcs m) (by simp [next, he, firstItem, hn])
      (oddPcs_good m) ⟨⟨.inl rfl, nofun, trivial⟩, nofun⟩ ⟨s2, ?_, h2⟩
    rw [show lkPath mlook (List.range' 551 44 ++ oddPcs m) =
        lkPath mlook (List.range' 551 44) ++ lkPath mlook (oddPcs m) from List.map_append ..,
      execPath_append, hx1, Option.bind_some, hx2]
private theorem run_elC2_skip_w_l (hpre : Pre P L mem0) (i : Nat) (base : Value) (ld : Nat)
    (hw : kvSlot L i 0 = 5) (hl : ((trips L - 1 : Nat) : Int) < 1) :
    Runs mlook L g ⟨.elC 2, i, 0, base⟩ ⟨.elC 7, i, 0, base⟩ 734
      [predW 110 false, (888, .bits 32 (BitVec.ofNat 64 ld))]
      ([734, 735, 737, 738, 739, 740, 741, 742, 743, 744, 745]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hp0 := kvPar_lt L i 0
  have hsu := kvSlot_succ L i 0
  have hpu := kvPar_succ L i 0
  simp only [hw, ↓reduceIte, Nat.zero_add] at hsu hpu
  have htr : trips L - 1 < 2 ^ 31 := by
    have := hpre.skRange; simp only [trips, skOf_eq hpre]; omega
  mma_run [inc_toNat (x := 5) (by decide), hw, ts_ofNat htr, ts_one, hl, Nat.cast_inj,
      decide_true, decide_false, six, six', ne_eq, not_true_eq_false, not_false_eq_true]

private theorem run_elC2_skip_w_k (hpre : Pre P L mem0) (i : Nat) (base : Value) (ld : Nat)
    (hw : kvSlot L i 0 = 5) (hl : ¬ ((trips L - 1 : Nat) : Int) < 1) :
    Runs mlook L g ⟨.elC 2, i, 0, base⟩ ⟨.kvWait 1, i, 0, base⟩ 734
      [predW 110 false, (888, .bits 32 (BitVec.ofNat 64 ld))]
      ([734, 735, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hp0 := kvPar_lt L i 0
  have hsu := kvSlot_succ L i 0
  have hpu := kvPar_succ L i 0
  simp only [hw, ↓reduceIte, Nat.zero_add] at hsu hpu
  have htr : trips L - 1 < 2 ^ 31 := by
    have := hpre.skRange; simp only [trips, skOf_eq hpre]; omega
  mma_run [inc_toNat (x := 5) (by decide), hw, ts_ofNat htr, ts_one, hl, Nat.cast_inj,
      decide_true, decide_false, six, six', ne_eq, not_true_eq_false, not_false_eq_true]

private theorem run_elC2_skip_n_l (hpre : Pre P L mem0) (i : Nat) (base : Value) (ld : Nat)
    (hw : ¬ kvSlot L i 0 = 5) (hl : ((trips L - 1 : Nat) : Int) < 1) :
    Runs mlook L g ⟨.elC 2, i, 0, base⟩ ⟨.elC 7, i, 0, base⟩ 734
      [predW 110 false, (888, .bits 32 (BitVec.ofNat 64 ld))]
      ([734, 735, 737, 738, 739, 740, 741, 742, 743, 744, 745]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hp0 := kvPar_lt L i 0
  have hsu := kvSlot_succ L i 0
  have hpu := kvPar_succ L i 0
  simp only [hw, ↓reduceIte, Nat.zero_add] at hsu hpu
  have hne : ¬ kvSlot L i 0 + 1 = 6 := by omega
  have htr : trips L - 1 < 2 ^ 31 := by
    have := hpre.skRange; simp only [trips, skOf_eq hpre]; omega
  mma_run [inc_toNat hs0, hne, ts_ofNat htr, ts_one, hl, Nat.cast_inj, decide_true, decide_false,
      six, six', ne_eq, not_true_eq_false, not_false_eq_true]

private theorem run_elC2_skip_n_k (hpre : Pre P L mem0) (i : Nat) (base : Value) (ld : Nat)
    (hw : ¬ kvSlot L i 0 = 5) (hl : ¬ ((trips L - 1 : Nat) : Int) < 1) :
    Runs mlook L g ⟨.elC 2, i, 0, base⟩ ⟨.kvWait 1, i, 0, base⟩ 734
      [predW 110 false, (888, .bits 32 (BitVec.ofNat 64 ld))]
      ([734, 735, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hp0 := kvPar_lt L i 0
  have hsu := kvSlot_succ L i 0
  have hpu := kvPar_succ L i 0
  simp only [hw, ↓reduceIte, Nat.zero_add] at hsu hpu
  have hne : ¬ kvSlot L i 0 + 1 = 6 := by omega
  have htr : trips L - 1 < 2 ^ 31 := by
    have := hpre.skRange; simp only [trips, skOf_eq hpre]; omega
  mma_run [inc_toNat hs0, hne, ts_ofNat htr, ts_one, hl, Nat.cast_inj, decide_true, decide_false,
      six, six', ne_eq, not_true_eq_false, not_false_eq_true]

private theorem run_commit2_w_l (hpre : Pre P L mem0) (i : Nat) (base : Value)
    (hw : kvSlot L i 0 = 5) (hl : ((trips L - 1 : Nat) : Int) < 1) :
    Runs mlook L g ⟨.commit 2, i, 0, base⟩ ⟨.elC 7, i, 0, base⟩ 737
      []
      ([737, 738, 739, 740, 741, 742, 743, 744, 745]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hp0 := kvPar_lt L i 0
  have hsu := kvSlot_succ L i 0
  have hpu := kvPar_succ L i 0
  simp only [hw, ↓reduceIte, Nat.zero_add] at hsu hpu
  have htr : trips L - 1 < 2 ^ 31 := by
    have := hpre.skRange; simp only [trips, skOf_eq hpre]; omega
  mma_run [inc_toNat (x := 5) (by decide), hw, ts_ofNat htr, ts_one, hl, Nat.cast_inj,
      decide_true, decide_false, six, six', ne_eq, not_true_eq_false, not_false_eq_true]

private theorem run_commit2_w_k (hpre : Pre P L mem0) (i : Nat) (base : Value)
    (hw : kvSlot L i 0 = 5) (hl : ¬ ((trips L - 1 : Nat) : Int) < 1) :
    Runs mlook L g ⟨.commit 2, i, 0, base⟩ ⟨.kvWait 1, i, 0, base⟩ 737
      []
      ([737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hp0 := kvPar_lt L i 0
  have hsu := kvSlot_succ L i 0
  have hpu := kvPar_succ L i 0
  simp only [hw, ↓reduceIte, Nat.zero_add] at hsu hpu
  have htr : trips L - 1 < 2 ^ 31 := by
    have := hpre.skRange; simp only [trips, skOf_eq hpre]; omega
  mma_run [inc_toNat (x := 5) (by decide), hw, ts_ofNat htr, ts_one, hl, Nat.cast_inj,
      decide_true, decide_false, six, six', ne_eq, not_true_eq_false, not_false_eq_true]

private theorem run_commit2_n_l (hpre : Pre P L mem0) (i : Nat) (base : Value)
    (hw : ¬ kvSlot L i 0 = 5) (hl : ((trips L - 1 : Nat) : Int) < 1) :
    Runs mlook L g ⟨.commit 2, i, 0, base⟩ ⟨.elC 7, i, 0, base⟩ 737
      []
      ([737, 738, 739, 740, 741, 742, 743, 744, 745]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hp0 := kvPar_lt L i 0
  have hsu := kvSlot_succ L i 0
  have hpu := kvPar_succ L i 0
  simp only [hw, ↓reduceIte, Nat.zero_add] at hsu hpu
  have hne : ¬ kvSlot L i 0 + 1 = 6 := by omega
  have htr : trips L - 1 < 2 ^ 31 := by
    have := hpre.skRange; simp only [trips, skOf_eq hpre]; omega
  mma_run [inc_toNat hs0, hne, ts_ofNat htr, ts_one, hl, Nat.cast_inj, decide_true, decide_false,
      six, six', ne_eq, not_true_eq_false, not_false_eq_true]

private theorem run_commit2_n_k (hpre : Pre P L mem0) (i : Nat) (base : Value)
    (hw : ¬ kvSlot L i 0 = 5) (hl : ¬ ((trips L - 1 : Nat) : Int) < 1) :
    Runs mlook L g ⟨.commit 2, i, 0, base⟩ ⟨.kvWait 1, i, 0, base⟩ 737
      []
      ([737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hp0 := kvPar_lt L i 0
  have hsu := kvSlot_succ L i 0
  have hpu := kvPar_succ L i 0
  simp only [hw, ↓reduceIte, Nat.zero_add] at hsu hpu
  have hne : ¬ kvSlot L i 0 + 1 = 6 := by omega
  have htr : trips L - 1 < 2 ^ 31 := by
    have := hpre.skRange; simp only [trips, skOf_eq hpre]; omega
  mma_run [inc_toNat hs0, hne, ts_ofNat htr, ts_one, hl, Nat.cast_inj, decide_true, decide_false,
      six, six', ne_eq, not_true_eq_false, not_false_eq_true]

private theorem run_elC6_skip_w_l (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat)
    (hw : kvSlot L i (2 + 2 * tr) = 5) (htl : tr + 1 < trips L) (hl : tr + 1 = trips L - 1) :
    Runs mlook L g ⟨.elC 6, i, tr, base⟩ ⟨.elC 7, i, tr + 1, base⟩ 979
      [predW 121 false, (926, .bits 32 (BitVec.ofNat 64 ld))]
      ([979, 980, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  have hp2 := kvPar_lt L i (2 + 2 * tr)
  have hpp := pPar_lt L i tr
  have hsu := kvSlot_succ L i (2 + 2 * tr)
  have hpu := kvPar_succ L i (2 + 2 * tr)
  rw [show 2 + 2 * tr + 1 = 1 + 2 * (tr + 1) by omega] at hsu hpu
  simp only [hw, ↓reduceIte] at hsu hpu
  have hps := pPar_succ L i tr
  have htr : trips L < 2 ^ 31 := by
    have := hpre.skRange; simp only [trips, skOf_eq hpre]; omega
  have hl' : ((tr + 1 : Nat) : Int) = ((trips L - 1 : Nat) : Int) ↔ tr + 1 = trips L - 1 :=
      Nat.cast_inj
  mma_run [inc_toNat (x := 5) (by decide), hw, inc_toNat' (x := tr) (by omega),
      t32_toNat (n := trips L - 1) (by omega),
    hl', hl, Nat.cast_inj, decide_true, decide_false, six, six', ne_eq, not_true_eq_false,
        not_false_eq_true]

private theorem run_elC6_skip_w_k (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat)
    (hw : kvSlot L i (2 + 2 * tr) = 5) (htl : tr + 1 < trips L) (hl : ¬ tr + 1 = trips L - 1) :
    Runs mlook L g ⟨.elC 6, i, tr, base⟩ ⟨.kvWait 1, i, tr + 1, base⟩ 979
      [predW 121 false, (926, .bits 32 (BitVec.ofNat 64 ld))]
      ([979, 980, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991, 748, 749, 750]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  have hp2 := kvPar_lt L i (2 + 2 * tr)
  have hpp := pPar_lt L i tr
  have hsu := kvSlot_succ L i (2 + 2 * tr)
  have hpu := kvPar_succ L i (2 + 2 * tr)
  rw [show 2 + 2 * tr + 1 = 1 + 2 * (tr + 1) by omega] at hsu hpu
  simp only [hw, ↓reduceIte] at hsu hpu
  have hps := pPar_succ L i tr
  have htr : trips L < 2 ^ 31 := by
    have := hpre.skRange; simp only [trips, skOf_eq hpre]; omega
  have hl' : ((tr + 1 : Nat) : Int) = ((trips L - 1 : Nat) : Int) ↔ tr + 1 = trips L - 1 :=
      Nat.cast_inj
  mma_run [inc_toNat (x := 5) (by decide), hw, inc_toNat' (x := tr) (by omega),
      t32_toNat (n := trips L - 1) (by omega),
    hl', hl, Nat.cast_inj, decide_true, decide_false, six, six', ne_eq, not_true_eq_false,
        not_false_eq_true]

private theorem run_elC6_skip_n_l (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat)
    (hw : ¬ kvSlot L i (2 + 2 * tr) = 5) (htl : tr + 1 < trips L) (hl : tr + 1 = trips L - 1) :
    Runs mlook L g ⟨.elC 6, i, tr, base⟩ ⟨.elC 7, i, tr + 1, base⟩ 979
      [predW 121 false, (926, .bits 32 (BitVec.ofNat 64 ld))]
      ([979, 980, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  have hp2 := kvPar_lt L i (2 + 2 * tr)
  have hpp := pPar_lt L i tr
  have hsu := kvSlot_succ L i (2 + 2 * tr)
  have hpu := kvPar_succ L i (2 + 2 * tr)
  rw [show 2 + 2 * tr + 1 = 1 + 2 * (tr + 1) by omega] at hsu hpu
  simp only [hw, ↓reduceIte] at hsu hpu
  have hps := pPar_succ L i tr
  have hne : ¬ kvSlot L i (2 + 2 * tr) + 1 = 6 := by omega
  have htr : trips L < 2 ^ 31 := by
    have := hpre.skRange; simp only [trips, skOf_eq hpre]; omega
  have hl' : ((tr + 1 : Nat) : Int) = ((trips L - 1 : Nat) : Int) ↔ tr + 1 = trips L - 1 :=
      Nat.cast_inj
  mma_run [inc_toNat hs2, hne, inc_toNat' (x := tr) (by omega),
      t32_toNat (n := trips L - 1) (by omega),
    hl', hl, Nat.cast_inj, decide_true, decide_false, six, six', ne_eq, not_true_eq_false,
        not_false_eq_true]

private theorem run_elC6_skip_n_k (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat)
    (hw : ¬ kvSlot L i (2 + 2 * tr) = 5) (htl : tr + 1 < trips L) (hl : ¬ tr + 1 = trips L - 1) :
    Runs mlook L g ⟨.elC 6, i, tr, base⟩ ⟨.kvWait 1, i, tr + 1, base⟩ 979
      [predW 121 false, (926, .bits 32 (BitVec.ofNat 64 ld))]
      ([979, 980, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991, 748, 749, 750]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  have hp2 := kvPar_lt L i (2 + 2 * tr)
  have hpp := pPar_lt L i tr
  have hsu := kvSlot_succ L i (2 + 2 * tr)
  have hpu := kvPar_succ L i (2 + 2 * tr)
  rw [show 2 + 2 * tr + 1 = 1 + 2 * (tr + 1) by omega] at hsu hpu
  simp only [hw, ↓reduceIte] at hsu hpu
  have hps := pPar_succ L i tr
  have hne : ¬ kvSlot L i (2 + 2 * tr) + 1 = 6 := by omega
  have htr : trips L < 2 ^ 31 := by
    have := hpre.skRange; simp only [trips, skOf_eq hpre]; omega
  have hl' : ((tr + 1 : Nat) : Int) = ((trips L - 1 : Nat) : Int) ↔ tr + 1 = trips L - 1 :=
      Nat.cast_inj
  mma_run [inc_toNat hs2, hne, inc_toNat' (x := tr) (by omega),
      t32_toNat (n := trips L - 1) (by omega),
    hl', hl, Nat.cast_inj, decide_true, decide_false, six, six', ne_eq, not_true_eq_false,
        not_false_eq_true]

private theorem run_commit6_w_l (hpre : Pre P L mem0) (i tr : Nat) (base : Value)
    (hw : kvSlot L i (2 + 2 * tr) = 5) (htl : tr + 1 < trips L) (hl : tr + 1 = trips L - 1) :
    Runs mlook L g ⟨.commit 6, i, tr, base⟩ ⟨.elC 7, i, tr + 1, base⟩ 982
      []
      ([982, 983, 984, 985, 986, 987, 988, 989, 990, 991]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  have hp2 := kvPar_lt L i (2 + 2 * tr)
  have hpp := pPar_lt L i tr
  have hsu := kvSlot_succ L i (2 + 2 * tr)
  have hpu := kvPar_succ L i (2 + 2 * tr)
  rw [show 2 + 2 * tr + 1 = 1 + 2 * (tr + 1) by omega] at hsu hpu
  simp only [hw, ↓reduceIte] at hsu hpu
  have hps := pPar_succ L i tr
  have htr : trips L < 2 ^ 31 := by
    have := hpre.skRange; simp only [trips, skOf_eq hpre]; omega
  have hl' : ((tr + 1 : Nat) : Int) = ((trips L - 1 : Nat) : Int) ↔ tr + 1 = trips L - 1 :=
      Nat.cast_inj
  mma_run [inc_toNat (x := 5) (by decide), hw, inc_toNat' (x := tr) (by omega),
      t32_toNat (n := trips L - 1) (by omega),
    hl', hl, Nat.cast_inj, decide_true, decide_false, six, six', ne_eq, not_true_eq_false,
        not_false_eq_true]

private theorem run_commit6_w_k (hpre : Pre P L mem0) (i tr : Nat) (base : Value)
    (hw : kvSlot L i (2 + 2 * tr) = 5) (htl : tr + 1 < trips L) (hl : ¬ tr + 1 = trips L - 1) :
    Runs mlook L g ⟨.commit 6, i, tr, base⟩ ⟨.kvWait 1, i, tr + 1, base⟩ 982
      []
      ([982, 983, 984, 985, 986, 987, 988, 989, 990, 991, 748, 749, 750]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  have hp2 := kvPar_lt L i (2 + 2 * tr)
  have hpp := pPar_lt L i tr
  have hsu := kvSlot_succ L i (2 + 2 * tr)
  have hpu := kvPar_succ L i (2 + 2 * tr)
  rw [show 2 + 2 * tr + 1 = 1 + 2 * (tr + 1) by omega] at hsu hpu
  simp only [hw, ↓reduceIte] at hsu hpu
  have hps := pPar_succ L i tr
  have htr : trips L < 2 ^ 31 := by
    have := hpre.skRange; simp only [trips, skOf_eq hpre]; omega
  have hl' : ((tr + 1 : Nat) : Int) = ((trips L - 1 : Nat) : Int) ↔ tr + 1 = trips L - 1 :=
      Nat.cast_inj
  mma_run [inc_toNat (x := 5) (by decide), hw, inc_toNat' (x := tr) (by omega),
      t32_toNat (n := trips L - 1) (by omega),
    hl', hl, Nat.cast_inj, decide_true, decide_false, six, six', ne_eq, not_true_eq_false,
        not_false_eq_true]

private theorem run_commit6_n_l (hpre : Pre P L mem0) (i tr : Nat) (base : Value)
    (hw : ¬ kvSlot L i (2 + 2 * tr) = 5) (htl : tr + 1 < trips L) (hl : tr + 1 = trips L - 1) :
    Runs mlook L g ⟨.commit 6, i, tr, base⟩ ⟨.elC 7, i, tr + 1, base⟩ 982
      []
      ([982, 983, 984, 985, 986, 987, 988, 989, 990, 991]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  have hp2 := kvPar_lt L i (2 + 2 * tr)
  have hpp := pPar_lt L i tr
  have hsu := kvSlot_succ L i (2 + 2 * tr)
  have hpu := kvPar_succ L i (2 + 2 * tr)
  rw [show 2 + 2 * tr + 1 = 1 + 2 * (tr + 1) by omega] at hsu hpu
  simp only [hw, ↓reduceIte] at hsu hpu
  have hps := pPar_succ L i tr
  have hne : ¬ kvSlot L i (2 + 2 * tr) + 1 = 6 := by omega
  have htr : trips L < 2 ^ 31 := by
    have := hpre.skRange; simp only [trips, skOf_eq hpre]; omega
  have hl' : ((tr + 1 : Nat) : Int) = ((trips L - 1 : Nat) : Int) ↔ tr + 1 = trips L - 1 :=
      Nat.cast_inj
  mma_run [inc_toNat hs2, hne, inc_toNat' (x := tr) (by omega),
      t32_toNat (n := trips L - 1) (by omega),
    hl', hl, Nat.cast_inj, decide_true, decide_false, six, six', ne_eq, not_true_eq_false,
        not_false_eq_true]

private theorem run_commit6_n_k (hpre : Pre P L mem0) (i tr : Nat) (base : Value)
    (hw : ¬ kvSlot L i (2 + 2 * tr) = 5) (htl : tr + 1 < trips L) (hl : ¬ tr + 1 = trips L - 1) :
    Runs mlook L g ⟨.commit 6, i, tr, base⟩ ⟨.kvWait 1, i, tr + 1, base⟩ 982
      []
      ([982, 983, 984, 985, 986, 987, 988, 989, 990, 991, 748, 749, 750]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  have hp2 := kvPar_lt L i (2 + 2 * tr)
  have hpp := pPar_lt L i tr
  have hsu := kvSlot_succ L i (2 + 2 * tr)
  have hpu := kvPar_succ L i (2 + 2 * tr)
  rw [show 2 + 2 * tr + 1 = 1 + 2 * (tr + 1) by omega] at hsu hpu
  simp only [hw, ↓reduceIte] at hsu hpu
  have hps := pPar_succ L i tr
  have hne : ¬ kvSlot L i (2 + 2 * tr) + 1 = 6 := by omega
  have htr : trips L < 2 ^ 31 := by
    have := hpre.skRange; simp only [trips, skOf_eq hpre]; omega
  have hl' : ((tr + 1 : Nat) : Int) = ((trips L - 1 : Nat) : Int) ↔ tr + 1 = trips L - 1 :=
      Nat.cast_inj
  mma_run [inc_toNat hs2, hne, inc_toNat' (x := tr) (by omega),
      t32_toNat (n := trips L - 1) (by omega),
    hl', hl, Nat.cast_inj, decide_true, decide_false, six, six', ne_eq, not_true_eq_false,
        not_false_eq_true]

private theorem run_elC11_skip_w_e (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat)
    (hw : kvSlot L i (1 + 2 * tr) = 5) (ht : tr + 1 = trips L) (_hwi : work L g i < totOf L) (hr0
        : rank L g = 0)
    (hl : ¬ work L g i + clusters L < totOf L) :
    Runs mlook L g ⟨.elC 11, i, tr, base⟩ ⟨.relinquish, i + 1, 0, base⟩ 1103
      [predW 133 false, (953, .bits 32 (BitVec.ofNat 64 ld))]
      ([1103, 1104, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hp1 := kvPar_lt L i (1 + 2 * tr)
  have hpp := pPar_lt L i tr
  have hsu := kvSlot_succ L i (1 + 2 * tr)
  have hpu := kvPar_succ L i (1 + 2 * tr)
  rw [← kvSlot_item ht] at hsu
  rw [← kvPar_item ht] at hpu
  simp only [hw, ↓reduceIte] at hsu hpu
  have hps := pPar_item (i := i) ht
  have hwk := work_succ' L g i
  have htot := totOf_lt hpre
  have htt := totOf_eq hpre
  have hsr := hpre.scheduleRange
  rw [totOf_eq hpre] at hl htot
  have hcl : clusters L = P.clusters := by simp only [clusters, hpre.grid, hpre.cluster]; omega
  rw [hcl] at hwk hl
  have hrk : ctaOf L g % 2 = 0 := hr0
  have hl' : ((work L g i + P.clusters : Nat) : Int) < ((P.items % 2 ^ 64 : Nat) : Int) ↔
      work L g i + P.clusters < P.items % 2 ^ 64 := Nat.cast_lt
  mma_run [inc_toNat (x := 5) (by decide), hw,
      add_word (a := work L g i) (b := P.clusters) (by omega),
    ts_ofNat (n := work L g i + P.clusters) (by omega), ts_ofNat (n := P.items % 2 ^ 64) (by omega),
    hl', hl, hrk, t32_toNat (n := 0) (by omega), t32_zero, hcl, totOf_eq hpre, Nat.cast_inj,
        decide_true, decide_false, six, six', ne_eq, not_true_eq_false, not_false_eq_true]

private theorem run_elC11_skip_w_c (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat)
    (hw : kvSlot L i (1 + 2 * tr) = 5) (ht : tr + 1 = trips L) (_hwi : work L g i < totOf L) (hr0
        : rank L g = 0)
    (hl : work L g i + clusters L < totOf L) :
    Runs mlook L g ⟨.elC 11, i, tr, base⟩ ⟨.qWait 0, i + 1, 0, base⟩ 1103
      [predW 133 false, (953, .bits 32 (BitVec.ofNat 64 ld))]
      ([1103, 1104, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115, 593, 594]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hp1 := kvPar_lt L i (1 + 2 * tr)
  have hpp := pPar_lt L i tr
  have hsu := kvSlot_succ L i (1 + 2 * tr)
  have hpu := kvPar_succ L i (1 + 2 * tr)
  rw [← kvSlot_item ht] at hsu
  rw [← kvPar_item ht] at hpu
  simp only [hw, ↓reduceIte] at hsu hpu
  have hps := pPar_item (i := i) ht
  have hwk := work_succ' L g i
  have htot := totOf_lt hpre
  have htt := totOf_eq hpre
  have hsr := hpre.scheduleRange
  rw [totOf_eq hpre] at hl htot
  have hcl : clusters L = P.clusters := by simp only [clusters, hpre.grid, hpre.cluster]; omega
  rw [hcl] at hwk hl
  have hrk : ctaOf L g % 2 = 0 := hr0
  have hl' : ((work L g i + P.clusters : Nat) : Int) < ((P.items % 2 ^ 64 : Nat) : Int) ↔
      work L g i + P.clusters < P.items % 2 ^ 64 := Nat.cast_lt
  mma_run [inc_toNat (x := 5) (by decide), hw,
      add_word (a := work L g i) (b := P.clusters) (by omega),
    ts_ofNat (n := work L g i + P.clusters) (by omega), ts_ofNat (n := P.items % 2 ^ 64) (by omega),
    hl', hl, hrk, t32_toNat (n := 0) (by omega), t32_zero, hcl, totOf_eq hpre, Nat.cast_inj,
        decide_true, decide_false, six, six', ne_eq, not_true_eq_false, not_false_eq_true]

private theorem run_elC11_skip_n_e (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat)
    (hw : ¬ kvSlot L i (1 + 2 * tr) = 5) (ht : tr + 1 = trips L) (_hwi : work L g i < totOf L)
        (hr0 : rank L g = 0)
    (hl : ¬ work L g i + clusters L < totOf L) :
    Runs mlook L g ⟨.elC 11, i, tr, base⟩ ⟨.relinquish, i + 1, 0, base⟩ 1103
      [predW 133 false, (953, .bits 32 (BitVec.ofNat 64 ld))]
      ([1103, 1104, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hp1 := kvPar_lt L i (1 + 2 * tr)
  have hpp := pPar_lt L i tr
  have hsu := kvSlot_succ L i (1 + 2 * tr)
  have hpu := kvPar_succ L i (1 + 2 * tr)
  rw [← kvSlot_item ht] at hsu
  rw [← kvPar_item ht] at hpu
  simp only [hw, ↓reduceIte] at hsu hpu
  have hps := pPar_item (i := i) ht
  have hwk := work_succ' L g i
  have hne : ¬ kvSlot L i (1 + 2 * tr) + 1 = 6 := by omega
  have htot := totOf_lt hpre
  have htt := totOf_eq hpre
  have hsr := hpre.scheduleRange
  rw [totOf_eq hpre] at hl htot
  have hcl : clusters L = P.clusters := by simp only [clusters, hpre.grid, hpre.cluster]; omega
  rw [hcl] at hwk hl
  have hrk : ctaOf L g % 2 = 0 := hr0
  have hl' : ((work L g i + P.clusters : Nat) : Int) < ((P.items % 2 ^ 64 : Nat) : Int) ↔
      work L g i + P.clusters < P.items % 2 ^ 64 := Nat.cast_lt
  mma_run [inc_toNat hs1, hne, add_word (a := work L g i) (b := P.clusters) (by omega),
    ts_ofNat (n := work L g i + P.clusters) (by omega), ts_ofNat (n := P.items % 2 ^ 64) (by omega),
    hl', hl, hrk, t32_toNat (n := 0) (by omega), t32_zero, hcl, totOf_eq hpre, Nat.cast_inj,
        decide_true, decide_false, six, six', ne_eq, not_true_eq_false, not_false_eq_true]

private theorem run_elC11_skip_n_c (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat)
    (hw : ¬ kvSlot L i (1 + 2 * tr) = 5) (ht : tr + 1 = trips L) (_hwi : work L g i < totOf L)
        (hr0 : rank L g = 0)
    (hl : work L g i + clusters L < totOf L) :
    Runs mlook L g ⟨.elC 11, i, tr, base⟩ ⟨.qWait 0, i + 1, 0, base⟩ 1103
      [predW 133 false, (953, .bits 32 (BitVec.ofNat 64 ld))]
      ([1103, 1104, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115, 593, 594]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hp1 := kvPar_lt L i (1 + 2 * tr)
  have hpp := pPar_lt L i tr
  have hsu := kvSlot_succ L i (1 + 2 * tr)
  have hpu := kvPar_succ L i (1 + 2 * tr)
  rw [← kvSlot_item ht] at hsu
  rw [← kvPar_item ht] at hpu
  simp only [hw, ↓reduceIte] at hsu hpu
  have hps := pPar_item (i := i) ht
  have hwk := work_succ' L g i
  have hne : ¬ kvSlot L i (1 + 2 * tr) + 1 = 6 := by omega
  have htot := totOf_lt hpre
  have htt := totOf_eq hpre
  have hsr := hpre.scheduleRange
  rw [totOf_eq hpre] at hl htot
  have hcl : clusters L = P.clusters := by simp only [clusters, hpre.grid, hpre.cluster]; omega
  rw [hcl] at hwk hl
  have hrk : ctaOf L g % 2 = 0 := hr0
  have hl' : ((work L g i + P.clusters : Nat) : Int) < ((P.items % 2 ^ 64 : Nat) : Int) ↔
      work L g i + P.clusters < P.items % 2 ^ 64 := Nat.cast_lt
  mma_run [inc_toNat hs1, hne, add_word (a := work L g i) (b := P.clusters) (by omega),
    ts_ofNat (n := work L g i + P.clusters) (by omega), ts_ofNat (n := P.items % 2 ^ 64) (by omega),
    hl', hl, hrk, t32_toNat (n := 0) (by omega), t32_zero, hcl, totOf_eq hpre, Nat.cast_inj,
        decide_true, decide_false, six, six', ne_eq, not_true_eq_false, not_false_eq_true]

private theorem run_commit11_w_e (hpre : Pre P L mem0) (i tr : Nat) (base : Value)
    (hw : kvSlot L i (1 + 2 * tr) = 5) (ht : tr + 1 = trips L) (_hwi : work L g i < totOf L) (hr0
        : rank L g = 0)
    (hl : ¬ work L g i + clusters L < totOf L) :
    Runs mlook L g ⟨.commit 11, i, tr, base⟩ ⟨.relinquish, i + 1, 0, base⟩ 1106
      []
      ([1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hp1 := kvPar_lt L i (1 + 2 * tr)
  have hpp := pPar_lt L i tr
  have hsu := kvSlot_succ L i (1 + 2 * tr)
  have hpu := kvPar_succ L i (1 + 2 * tr)
  rw [← kvSlot_item ht] at hsu
  rw [← kvPar_item ht] at hpu
  simp only [hw, ↓reduceIte] at hsu hpu
  have hps := pPar_item (i := i) ht
  have hwk := work_succ' L g i
  have htot := totOf_lt hpre
  have htt := totOf_eq hpre
  have hsr := hpre.scheduleRange
  rw [totOf_eq hpre] at hl htot
  have hcl : clusters L = P.clusters := by simp only [clusters, hpre.grid, hpre.cluster]; omega
  rw [hcl] at hwk hl
  have hrk : ctaOf L g % 2 = 0 := hr0
  have hl' : ((work L g i + P.clusters : Nat) : Int) < ((P.items % 2 ^ 64 : Nat) : Int) ↔
      work L g i + P.clusters < P.items % 2 ^ 64 := Nat.cast_lt
  mma_run [inc_toNat (x := 5) (by decide), hw,
      add_word (a := work L g i) (b := P.clusters) (by omega),
    ts_ofNat (n := work L g i + P.clusters) (by omega), ts_ofNat (n := P.items % 2 ^ 64) (by omega),
    hl', hl, hrk, t32_toNat (n := 0) (by omega), t32_zero, hcl, totOf_eq hpre, Nat.cast_inj,
        decide_true, decide_false, six, six', ne_eq, not_true_eq_false, not_false_eq_true]

private theorem run_commit11_w_c (hpre : Pre P L mem0) (i tr : Nat) (base : Value)
    (hw : kvSlot L i (1 + 2 * tr) = 5) (ht : tr + 1 = trips L) (_hwi : work L g i < totOf L) (hr0
        : rank L g = 0)
    (hl : work L g i + clusters L < totOf L) :
    Runs mlook L g ⟨.commit 11, i, tr, base⟩ ⟨.qWait 0, i + 1, 0, base⟩ 1106
      []
      ([1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115, 593, 594]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hp1 := kvPar_lt L i (1 + 2 * tr)
  have hpp := pPar_lt L i tr
  have hsu := kvSlot_succ L i (1 + 2 * tr)
  have hpu := kvPar_succ L i (1 + 2 * tr)
  rw [← kvSlot_item ht] at hsu
  rw [← kvPar_item ht] at hpu
  simp only [hw, ↓reduceIte] at hsu hpu
  have hps := pPar_item (i := i) ht
  have hwk := work_succ' L g i
  have htot := totOf_lt hpre
  have htt := totOf_eq hpre
  have hsr := hpre.scheduleRange
  rw [totOf_eq hpre] at hl htot
  have hcl : clusters L = P.clusters := by simp only [clusters, hpre.grid, hpre.cluster]; omega
  rw [hcl] at hwk hl
  have hrk : ctaOf L g % 2 = 0 := hr0
  have hl' : ((work L g i + P.clusters : Nat) : Int) < ((P.items % 2 ^ 64 : Nat) : Int) ↔
      work L g i + P.clusters < P.items % 2 ^ 64 := Nat.cast_lt
  mma_run [inc_toNat (x := 5) (by decide), hw,
      add_word (a := work L g i) (b := P.clusters) (by omega),
    ts_ofNat (n := work L g i + P.clusters) (by omega), ts_ofNat (n := P.items % 2 ^ 64) (by omega),
    hl', hl, hrk, t32_toNat (n := 0) (by omega), t32_zero, hcl, totOf_eq hpre, Nat.cast_inj,
        decide_true, decide_false, six, six', ne_eq, not_true_eq_false, not_false_eq_true]

private theorem run_commit11_n_e (hpre : Pre P L mem0) (i tr : Nat) (base : Value)
    (hw : ¬ kvSlot L i (1 + 2 * tr) = 5) (ht : tr + 1 = trips L) (_hwi : work L g i < totOf L)
        (hr0 : rank L g = 0)
    (hl : ¬ work L g i + clusters L < totOf L) :
    Runs mlook L g ⟨.commit 11, i, tr, base⟩ ⟨.relinquish, i + 1, 0, base⟩ 1106
      []
      ([1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hp1 := kvPar_lt L i (1 + 2 * tr)
  have hpp := pPar_lt L i tr
  have hsu := kvSlot_succ L i (1 + 2 * tr)
  have hpu := kvPar_succ L i (1 + 2 * tr)
  rw [← kvSlot_item ht] at hsu
  rw [← kvPar_item ht] at hpu
  simp only [hw, ↓reduceIte] at hsu hpu
  have hps := pPar_item (i := i) ht
  have hwk := work_succ' L g i
  have hne : ¬ kvSlot L i (1 + 2 * tr) + 1 = 6 := by omega
  have htot := totOf_lt hpre
  have htt := totOf_eq hpre
  have hsr := hpre.scheduleRange
  rw [totOf_eq hpre] at hl htot
  have hcl : clusters L = P.clusters := by simp only [clusters, hpre.grid, hpre.cluster]; omega
  rw [hcl] at hwk hl
  have hrk : ctaOf L g % 2 = 0 := hr0
  have hl' : ((work L g i + P.clusters : Nat) : Int) < ((P.items % 2 ^ 64 : Nat) : Int) ↔
      work L g i + P.clusters < P.items % 2 ^ 64 := Nat.cast_lt
  mma_run [inc_toNat hs1, hne, add_word (a := work L g i) (b := P.clusters) (by omega),
    ts_ofNat (n := work L g i + P.clusters) (by omega), ts_ofNat (n := P.items % 2 ^ 64) (by omega),
    hl', hl, hrk, t32_toNat (n := 0) (by omega), t32_zero, hcl, totOf_eq hpre, Nat.cast_inj,
        decide_true, decide_false, six, six', ne_eq, not_true_eq_false, not_false_eq_true]

private theorem run_commit11_n_c (hpre : Pre P L mem0) (i tr : Nat) (base : Value)
    (hw : ¬ kvSlot L i (1 + 2 * tr) = 5) (ht : tr + 1 = trips L) (_hwi : work L g i < totOf L)
        (hr0 : rank L g = 0)
    (hl : work L g i + clusters L < totOf L) :
    Runs mlook L g ⟨.commit 11, i, tr, base⟩ ⟨.qWait 0, i + 1, 0, base⟩ 1106
      []
      ([1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115, 593, 594]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hp1 := kvPar_lt L i (1 + 2 * tr)
  have hpp := pPar_lt L i tr
  have hsu := kvSlot_succ L i (1 + 2 * tr)
  have hpu := kvPar_succ L i (1 + 2 * tr)
  rw [← kvSlot_item ht] at hsu
  rw [← kvPar_item ht] at hpu
  simp only [hw, ↓reduceIte] at hsu hpu
  have hps := pPar_item (i := i) ht
  have hwk := work_succ' L g i
  have hne : ¬ kvSlot L i (1 + 2 * tr) + 1 = 6 := by omega
  have htot := totOf_lt hpre
  have htt := totOf_eq hpre
  have hsr := hpre.scheduleRange
  rw [totOf_eq hpre] at hl htot
  have hcl : clusters L = P.clusters := by simp only [clusters, hpre.grid, hpre.cluster]; omega
  rw [hcl] at hwk hl
  have hrk : ctaOf L g % 2 = 0 := hr0
  have hl' : ((work L g i + P.clusters : Nat) : Int) < ((P.items % 2 ^ 64 : Nat) : Int) ↔
      work L g i + P.clusters < P.items % 2 ^ 64 := Nat.cast_lt
  mma_run [inc_toNat hs1, hne, add_word (a := work L g i) (b := P.clusters) (by omega),
    ts_ofNat (n := work L g i + P.clusters) (by omega), ts_ofNat (n := P.items % 2 ^ 64) (by omega),
    hl', hl, hrk, t32_toNat (n := 0) (by omega), t32_zero, hcl, totOf_eq hpre, Nat.cast_inj,
        decide_true, decide_false, six, six', ne_eq, not_true_eq_false, not_false_eq_true]



private theorem run_elC2_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 2, i, tr, base⟩ ⟨.commit 2, i, tr, base⟩ 734
      [predW 110 true, (888, .bits 32 (BitVec.ofNat 64 ld))] [734, 735] := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_elC6_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 6, i, tr, base⟩ ⟨.commit 6, i, tr, base⟩ 979
      [predW 121 true, (926, .bits 32 (BitVec.ofNat 64 ld))] [979, 980] := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_elC11_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 11, i, tr, base⟩ ⟨.commit 11, i, tr, base⟩ 1103
      [predW 133 true, (953, .bits 32 (BitVec.ofNat 64 ld))] [1103, 1104] := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_elC2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elC 2, i, tr, base⟩ := by
  have hc := code_at (pc := 733) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl0 : laneOf L g = ld
  · have hu := elect_mk (L := L) (g := g) (ld := ld) (b := true) (p := 110) (dst := some 888)
      (show t.pc = 733 from hat.1) hat.2.2.2.1
      (by simp [hl0])
    refine post_runs mlook_ok ?_ ?_ ?_ (run_elC2_lead hpre i tr base ld) hat hu
    · simp [next, he, hl0]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · have he' : next L g ⟨.elC 2, i, tr, base⟩ e =
        some (some (afterCommit L g ⟨.elC 2, i, tr, base⟩ 2)) := by
      simp [next, he, hl0]
    have hu := elect_mk (L := L) (g := g) (ld := ld) (b := false) (p := 110) (dst := some 888)
        (show t.pc = 733 from hat.1) hat.2.2.2.1
        (by simpa using hl0)
    obtain rfl : tr = 0 := hi.1.trip
    have hpos : 0 < trips L := by
      have := hpre.skPos; simp only [trips, skOf_eq hpre]; omega
    by_cases hw : kvSlot L i 0 = 5 <;> by_cases hl : trips L - 1 < 1
    · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC2_skip_w_l hpre i base ld hw (by omega)) hat hu
      · simp [he', afterCommit, hl]
      · decide
      · exact ⟨⟨Or.inl rfl, hi.1.i, show 0 + 1 = trips L by omega⟩, nofun⟩
    · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC2_skip_w_k hpre i base ld hw (by omega)) hat hu
      · simp [he', afterCommit, hl]
      · decide
      · exact ⟨⟨Or.inl rfl, hi.1.i, show 0 + 1 < trips L by omega⟩, nofun⟩
    · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC2_skip_n_l hpre i base ld hw (by omega)) hat hu
      · simp [he', afterCommit, hl]
      · decide
      · exact ⟨⟨Or.inl rfl, hi.1.i, show 0 + 1 = trips L by omega⟩, nofun⟩
    · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC2_skip_n_k hpre i base ld hw (by omega)) hat hu
      · simp [he', afterCommit, hl]
      · decide
      · exact ⟨⟨Or.inl rfl, hi.1.i, show 0 + 1 < trips L by omega⟩, nofun⟩

theorem step_commit2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.commit 2, i, tr, base⟩ := by
  have hc := code_at (pc := 736) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  have he : True := trivial
  have hu := next_mk (show t.pc = 736 from hat.1) hat.2.2.2.1
  obtain rfl : tr = 0 := hi.1.trip
  have hpos : 0 < trips L := by
    have := hpre.skPos; simp only [trips, skOf_eq hpre]; omega
  by_cases hw : kvSlot L i 0 = 5 <;> by_cases hl : trips L - 1 < 1
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_commit2_w_l hpre i base hw (by omega)) hat hu
    · simp [next, he, afterCommit, hl]
    · decide
    · exact ⟨⟨Or.inl rfl, hi.1.i, show 0 + 1 = trips L by omega⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_commit2_w_k hpre i base hw (by omega)) hat hu
    · simp [next, he, afterCommit, hl]
    · decide
    · exact ⟨⟨Or.inl rfl, hi.1.i, show 0 + 1 < trips L by omega⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_commit2_n_l hpre i base hw (by omega)) hat hu
    · simp [next, he, afterCommit, hl]
    · decide
    · exact ⟨⟨Or.inl rfl, hi.1.i, show 0 + 1 = trips L by omega⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_commit2_n_k hpre i base hw (by omega)) hat hu
    · simp [next, he, afterCommit, hl]
    · decide
    · exact ⟨⟨Or.inl rfl, hi.1.i, show 0 + 1 < trips L by omega⟩, nofun⟩

theorem step_elC6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elC 6, i, tr, base⟩ := by
  have hc := code_at (pc := 978) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl0 : laneOf L g = ld
  · have hu := elect_mk (L := L) (g := g) (ld := ld) (b := true) (p := 121) (dst := some 926)
      (show t.pc = 978 from hat.1) hat.2.2.2.1
      (by simp [hl0])
    refine post_runs mlook_ok ?_ ?_ ?_ (run_elC6_lead hpre i tr base ld) hat hu
    · simp [next, he, hl0]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · have he' : next L g ⟨.elC 6, i, tr, base⟩ e =
        some (some (afterCommit L g ⟨.elC 6, i, tr, base⟩ 6)) := by
      simp [next, he, hl0]
    have hu := elect_mk (L := L) (g := g) (ld := ld) (b := false) (p := 121) (dst := some 926)
        (show t.pc = 978 from hat.1) hat.2.2.2.1
        (by simpa using hl0)
    have htl : tr + 1 < trips L := hi.1.trip
    by_cases hw : kvSlot L i (2 + 2 * tr) = 5 <;> by_cases hl : tr + 1 = trips L - 1
    · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC6_skip_w_l hpre i tr base ld hw htl hl) hat hu
      · simp [he', afterCommit, hl]
      · decide
      · exact ⟨⟨Or.inr htl, hi.1.i, show tr + 1 + 1 = trips L by omega⟩, nofun⟩
    · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC6_skip_w_k hpre i tr base ld hw htl hl) hat hu
      · simp [he', afterCommit, show tr + 1 < trips L - 1 by omega]
      · decide
      · exact ⟨⟨Or.inr htl, hi.1.i, show tr + 1 + 1 < trips L by omega⟩, nofun⟩
    · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC6_skip_n_l hpre i tr base ld hw htl hl) hat hu
      · simp [he', afterCommit, hl]
      · decide
      · exact ⟨⟨Or.inr htl, hi.1.i, show tr + 1 + 1 = trips L by omega⟩, nofun⟩
    · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC6_skip_n_k hpre i tr base ld hw htl hl) hat hu
      · simp [he', afterCommit, show tr + 1 < trips L - 1 by omega]
      · decide
      · exact ⟨⟨Or.inr htl, hi.1.i, show tr + 1 + 1 < trips L by omega⟩, nofun⟩

theorem step_commit6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.commit 6, i, tr, base⟩ := by
  have hc := code_at (pc := 981) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  have he : True := trivial
  have hu := next_mk (show t.pc = 981 from hat.1) hat.2.2.2.1
  have htl : tr + 1 < trips L := hi.1.trip
  by_cases hw : kvSlot L i (2 + 2 * tr) = 5 <;> by_cases hl : tr + 1 = trips L - 1
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_commit6_w_l hpre i tr base hw htl hl) hat hu
    · simp [next, he, afterCommit, hl]
    · decide
    · exact ⟨⟨Or.inr htl, hi.1.i, show tr + 1 + 1 = trips L by omega⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_commit6_w_k hpre i tr base hw htl hl) hat hu
    · simp [next, he, afterCommit, show tr + 1 < trips L - 1 by omega]
    · decide
    · exact ⟨⟨Or.inr htl, hi.1.i, show tr + 1 + 1 < trips L by omega⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_commit6_n_l hpre i tr base hw htl hl) hat hu
    · simp [next, he, afterCommit, hl]
    · decide
    · exact ⟨⟨Or.inr htl, hi.1.i, show tr + 1 + 1 = trips L by omega⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_commit6_n_k hpre i tr base hw htl hl) hat hu
    · simp [next, he, afterCommit, show tr + 1 < trips L - 1 by omega]
    · decide
    · exact ⟨⟨Or.inr htl, hi.1.i, show tr + 1 + 1 < trips L by omega⟩, nofun⟩

theorem step_elC11 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elC 11, i, tr, base⟩ := by
  have hc := code_at (pc := 1102) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl0 : laneOf L g = ld
  · have hu := elect_mk (L := L) (g := g) (ld := ld) (b := true) (p := 133) (dst := some 953)
      (show t.pc = 1102 from hat.1) hat.2.2.2.1
      (by simp [hl0])
    refine post_runs mlook_ok ?_ ?_ ?_ (run_elC11_lead hpre i tr base ld) hat hu
    · simp [next, he, hl0]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · have he' : next L g ⟨.elC 11, i, tr, base⟩ e =
        some (some (afterCommit L g ⟨.elC 11, i, tr, base⟩ 11)) := by
      simp [next, he, hl0]
    have hu := elect_mk (L := L) (g := g) (ld := ld) (b := false) (p := 133) (dst := some 953)
        (show t.pc = 1102 from hat.1) hat.2.2.2.1
        (by simpa using hl0)
    have ht : tr + 1 = trips L := hi.1.trip
    obtain ⟨hwi, hr0⟩ := hi.1.i trivial
    by_cases hw : kvSlot L i (1 + 2 * tr) = 5 <;> by_cases hl : work L g i + clusters L < totOf L
    · refine post_runs mlook_ok ?_ ?_ ?_
        (run_elC11_skip_w_c hpre i tr base ld hw ht hwi hr0 hl) hat hu
      · simp [he', afterCommit, work_succ', hl]
      · decide
      · exact ⟨⟨Or.inl rfl, fun _ => ⟨by rw [work_succ']; exact hl, hr0⟩, rfl⟩, nofun⟩
    · refine post_runs mlook_ok ?_ ?_ ?_
        (run_elC11_skip_w_e hpre i tr base ld hw ht hwi hr0 hl) hat hu
      · simp [he', afterCommit, work_succ', hl]
      · decide
      · exact ⟨⟨Or.inl rfl, nofun, trivial⟩, nofun⟩
    · refine post_runs mlook_ok ?_ ?_ ?_
        (run_elC11_skip_n_c hpre i tr base ld hw ht hwi hr0 hl) hat hu
      · simp [he', afterCommit, work_succ', hl]
      · decide
      · exact ⟨⟨Or.inl rfl, fun _ => ⟨by rw [work_succ']; exact hl, hr0⟩, rfl⟩, nofun⟩
    · refine post_runs mlook_ok ?_ ?_ ?_
        (run_elC11_skip_n_e hpre i tr base ld hw ht hwi hr0 hl) hat hu
      · simp [he', afterCommit, work_succ', hl]
      · decide
      · exact ⟨⟨Or.inl rfl, nofun, trivial⟩, nofun⟩

theorem step_commit11 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.commit 11, i, tr, base⟩ := by
  have hc := code_at (pc := 1105) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  have he : True := trivial
  have hu := next_mk (show t.pc = 1105 from hat.1) hat.2.2.2.1
  have ht : tr + 1 = trips L := hi.1.trip
  obtain ⟨hwi, hr0⟩ := hi.1.i trivial
  by_cases hw : kvSlot L i (1 + 2 * tr) = 5 <;> by_cases hl : work L g i + clusters L < totOf L
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_commit11_w_c hpre i tr base hw ht hwi hr0 hl) hat hu
    · simp [next, he, afterCommit, work_succ', hl]
    · decide
    · exact ⟨⟨Or.inl rfl, fun _ => ⟨by rw [work_succ']; exact hl, hr0⟩, rfl⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_commit11_w_e hpre i tr base hw ht hwi hr0 hl) hat hu
    · simp [next, he, afterCommit, work_succ', hl]
    · decide
    · exact ⟨⟨Or.inl rfl, nofun, trivial⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_commit11_n_c hpre i tr base hw ht hwi hr0 hl) hat hu
    · simp [next, he, afterCommit, work_succ', hl]
    · decide
    · exact ⟨⟨Or.inl rfl, fun _ => ⟨by rw [work_succ']; exact hl, hr0⟩, rfl⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_commit11_n_e hpre i tr base hw ht hwi hr0 hl) hat hu
    · simp [next, he, afterCommit, work_succ', hl]
    · decide
    · exact ⟨⟨Or.inl rfl, nofun, trivial⟩, nofun⟩

end Steps
end
end PTX.Kernels.FlashAttn4Fwd.Proof.Mma
