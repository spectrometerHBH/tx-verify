-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tc
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.Domain.Trace
public import Lemmas.Execution.EventFrameSource
public import Tactics.PccClose
public import Kernels.FlashAttn4Fwd.Proof.Ref.MmaDef
import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
public meta import Lean
import Mathlib.Tactic.FinCases
public import Lemmas.V5.ThreadKit

public section

/-! # The MMA warp's steps (V5), part 2

The asm blocks of the MMA warp (the elections, the MMAs, the inner P-ready polls), the role's
first site and the Q descriptor's broadcast; then every state steps (`steps`), the dispatch's
hand-off is the first state (`entry`), and the event of every state is its site's (`site_event`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Mma
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step Mma.V5

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The instruction at `pc` in the shards the MMA warp's paths cross. -/
private def mlook (pc : Nat) : Option Instr :=
  if pc < 1024 then shardInstr Cert.Shard1.shardCode 512 pc
  else if pc < 1536 then shardInstr Cert.Shard2.shardCode 1024 pc
  else if pc < 4096 then shardInstr Cert.Shard7.shardCode 3584 pc
  else shardInstr Cert.Shard9.shardCode 4608 pc

private theorem mlook_ok : LkOk mlook := fun {pc ins} h => by
  unfold mlook at h
  split at h
  · exact shard_code Cert.Shard1.shardCode_ok h
  · split at h
    · exact shard_code Cert.Shard2.shardCode_ok h
    · split at h
      · exact shard_code Cert.Shard7.shardCode_ok h
      · exact shard_code Cert.Shard9.shardCode_ok h

open Lean Meta in
dsimproc_decl reduceMPathB (lkPath mlook _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← withTransparency .all (reduce e))

open Lean Meta in
dsimproc_decl reduceMCodeB (lkCode mlook _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← withTransparency .all (reduce e))

private theorem code_at {pc : Nat} (h : (mlook pc).isSome = true) :
    kernel.code[pc]? = some (lkCode mlook pc) := lk_code mlook_ok h

-- Run the path from the continuation to the target state and close its registers.
set_option hygiene false in
local macro "mma_land" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [reduceMPathB, Int.ofNat_eq_natCast, Nat.cast_ofNat]
  apply Exists.intro; constructor
  · mma_steps [hR, hB.sk, hB.smem, hB.warp, hB.parity, hB.rank, hB.mask, hB.lead, hB.cluster,
      hB.bar16, hB.bar128, hB.bar160, hB.bar192, hB.bar240, hB.bar256, hB.bar272, hB.bar320,
      Prologue.sb, $ts,*]
  · refine atD_over hB ?_ (by dsimp only <;> decide +kernel)
      (by first | (rw [hs] <;> rfl) | rfl) (by first | rfl | exact ha) ?_
    · simp only [List.map_cons, List.map_nil] <;> decide
    unfold_goal
    all_goals try simp only [PTX.V5.Tactics.reduceToRegsOver, hR, hB.smem, Prologue.sb,
      and_true, true_and]
    all_goals try and_intros
    all_goals reg_close [$ts,*]))

-- Open a site's concrete state.
set_option hygiene false in
local macro "mma_open" : tactic => `(tactic| (
  obtain ⟨hpc, hs, ha, hflt, hB, hR⟩ := hat
  unfold_tbl hR))

-- Prove a `Runs` obligation.
set_option hygiene false in
local macro "mma_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro t hat
  mma_open
  mma_land [$ts,*]))

private theorem guard_true {t : TState} {p : Nat} (h : t.regs p = some (.pred true)) :
    guardHolds t (some (p, false)) = .ok true := by
  simp [guardHolds, readReg, h, bind, Except.bind, pure, Except.pure]


section Steps
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}


private theorem run_setMaxReg (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.setMaxReg, i, tr, base⟩ ⟨.alloc, i, tr, base⟩ 542 [] [542] := by
  mma_run []

theorem step_setMaxReg (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.setMaxReg, i, tr, base⟩ := by
  have hc := code_at (pc := 541) (by decide)
  simp only [reduceMCodeB] at hc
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
  simp only [reduceMPathB, Int.ofNat_eq_natCast, Nat.cast_ofNat]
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
  simp only [reduceMCodeB] at hc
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
  simp only [reduceMCodeB] at hc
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
  simp only [reduceMCodeB] at hc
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
  simp only [reduceMCodeB] at hc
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
  simp only [reduceMCodeB] at hc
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
  simp only [reduceMCodeB] at hc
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
  simp only [reduceMCodeB] at hc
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

private theorem run_elM0_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.elM 0, i, tr, base⟩ ⟨.mma 0 0, i, tr, base⟩ 614
      [predW 5355 true]
      (List.range' 614 43) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run [split_desc, desc_bytes, join_bits]

private theorem run_elM0_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.elM 0, i, tr, base⟩ ⟨.elC 0, i, tr, base⟩ 614
      [predW 5355 false]
      (List.range' 614 51) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run [split_desc, desc_bytes, join_bits]

theorem step_elM0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elM 0, i, tr, base⟩ := by
  have hc := code_at (pc := 613) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elM0_lead hpre i tr base) hat
      (elect_mk (dst := none) (show t.pc = 613 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elM0_skip hpre i tr base) hat
      (elect_mk (dst := none) (show t.pc = 613 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma0_0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 0 0, i, tr, base⟩ ⟨.mma 0 1, i, tr, base⟩ 658
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma0_0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 0 0, i, tr, base⟩ := by
  have hc := code_at (pc := 657) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma0_0 hpre i tr base) hat
    (next_mk (show t.pc = 657 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma0_1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 0 1, i, tr, base⟩ ⟨.mma 0 2, i, tr, base⟩ 659
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma0_1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 0 1, i, tr, base⟩ := by
  have hc := code_at (pc := 658) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma0_1 hpre i tr base) hat
    (next_mk (show t.pc = 658 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma0_2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 0 2, i, tr, base⟩ ⟨.mma 0 3, i, tr, base⟩ 660
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma0_2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 0 2, i, tr, base⟩ := by
  have hc := code_at (pc := 659) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma0_2 hpre i tr base) hat
    (next_mk (show t.pc = 659 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma0_3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 0 3, i, tr, base⟩ ⟨.mma 0 4, i, tr, base⟩ 661
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma0_3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 0 3, i, tr, base⟩ := by
  have hc := code_at (pc := 660) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma0_3 hpre i tr base) hat
    (next_mk (show t.pc = 660 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma0_4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 0 4, i, tr, base⟩ ⟨.mma 0 5, i, tr, base⟩ 662
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma0_4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 0 4, i, tr, base⟩ := by
  have hc := code_at (pc := 661) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma0_4 hpre i tr base) hat
    (next_mk (show t.pc = 661 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma0_5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 0 5, i, tr, base⟩ ⟨.mma 0 6, i, tr, base⟩ 663
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma0_5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 0 5, i, tr, base⟩ := by
  have hc := code_at (pc := 662) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma0_5 hpre i tr base) hat
    (next_mk (show t.pc = 662 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma0_6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 0 6, i, tr, base⟩ ⟨.mma 0 7, i, tr, base⟩ 664
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma0_6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 0 6, i, tr, base⟩ := by
  have hc := code_at (pc := 663) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma0_6 hpre i tr base) hat
    (next_mk (show t.pc = 663 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma0_7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 0 7, i, tr, base⟩ ⟨.elC 0, i, tr, base⟩ 665
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma0_7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 0 7, i, tr, base⟩ := by
  have hc := code_at (pc := 664) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma0_7 hpre i tr base) hat
    (next_mk (show t.pc = 664 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elM1_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.elM 1, i, tr, base⟩ ⟨.mma 1 0, i, tr, base⟩ 677
      [predW 5372 true]
      (List.range' 677 43) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run [split_desc, desc_bytes, join_bits]

private theorem run_elM1_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.elM 1, i, tr, base⟩ ⟨.elC 1, i, tr, base⟩ 677
      [predW 5372 false]
      (List.range' 677 51) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run [split_desc, desc_bytes, join_bits]

theorem step_elM1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elM 1, i, tr, base⟩ := by
  have hc := code_at (pc := 676) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elM1_lead hpre i tr base) hat
      (elect_mk (dst := none) (show t.pc = 676 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elM1_skip hpre i tr base) hat
      (elect_mk (dst := none) (show t.pc = 676 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma1_0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 1 0, i, tr, base⟩ ⟨.mma 1 1, i, tr, base⟩ 721
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma1_0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 1 0, i, tr, base⟩ := by
  have hc := code_at (pc := 720) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma1_0 hpre i tr base) hat
    (next_mk (show t.pc = 720 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma1_1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 1 1, i, tr, base⟩ ⟨.mma 1 2, i, tr, base⟩ 722
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma1_1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 1 1, i, tr, base⟩ := by
  have hc := code_at (pc := 721) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma1_1 hpre i tr base) hat
    (next_mk (show t.pc = 721 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma1_2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 1 2, i, tr, base⟩ ⟨.mma 1 3, i, tr, base⟩ 723
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma1_2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 1 2, i, tr, base⟩ := by
  have hc := code_at (pc := 722) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma1_2 hpre i tr base) hat
    (next_mk (show t.pc = 722 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma1_3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 1 3, i, tr, base⟩ ⟨.mma 1 4, i, tr, base⟩ 724
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma1_3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 1 3, i, tr, base⟩ := by
  have hc := code_at (pc := 723) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma1_3 hpre i tr base) hat
    (next_mk (show t.pc = 723 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma1_4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 1 4, i, tr, base⟩ ⟨.mma 1 5, i, tr, base⟩ 725
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma1_4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 1 4, i, tr, base⟩ := by
  have hc := code_at (pc := 724) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma1_4 hpre i tr base) hat
    (next_mk (show t.pc = 724 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma1_5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 1 5, i, tr, base⟩ ⟨.mma 1 6, i, tr, base⟩ 726
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma1_5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 1 5, i, tr, base⟩ := by
  have hc := code_at (pc := 725) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma1_5 hpre i tr base) hat
    (next_mk (show t.pc = 725 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma1_6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 1 6, i, tr, base⟩ ⟨.mma 1 7, i, tr, base⟩ 727
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma1_6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 1 6, i, tr, base⟩ := by
  have hc := code_at (pc := 726) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma1_6 hpre i tr base) hat
    (next_mk (show t.pc = 726 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma1_7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 1 7, i, tr, base⟩ ⟨.elC 1, i, tr, base⟩ 728
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma1_7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 1 7, i, tr, base⟩ := by
  have hc := code_at (pc := 727) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma1_7 hpre i tr base) hat
    (next_mk (show t.pc = 727 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elM3_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.elM 3, i, tr, base⟩ ⟨.mma 3 0, i, tr, base⟩ 820
      [predW 5401 true]
      (List.range' 820 43) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run [split_desc, desc_bytes, join_bits]

private theorem run_elM3_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.elM 3, i, tr, base⟩ ⟨.elC 3, i, tr, base⟩ 820
      [predW 5401 false]
      (List.range' 820 51) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run [split_desc, desc_bytes, join_bits]

theorem step_elM3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elM 3, i, tr, base⟩ := by
  have hc := code_at (pc := 819) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elM3_lead hpre i tr base) hat
      (elect_mk (dst := none) (show t.pc = 819 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elM3_skip hpre i tr base) hat
      (elect_mk (dst := none) (show t.pc = 819 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma3_0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 3 0, i, tr, base⟩ ⟨.mma 3 1, i, tr, base⟩ 864
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma3_0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 3 0, i, tr, base⟩ := by
  have hc := code_at (pc := 863) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma3_0 hpre i tr base) hat
    (next_mk (show t.pc = 863 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma3_1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 3 1, i, tr, base⟩ ⟨.mma 3 2, i, tr, base⟩ 865
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma3_1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 3 1, i, tr, base⟩ := by
  have hc := code_at (pc := 864) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma3_1 hpre i tr base) hat
    (next_mk (show t.pc = 864 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma3_2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 3 2, i, tr, base⟩ ⟨.mma 3 3, i, tr, base⟩ 866
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma3_2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 3 2, i, tr, base⟩ := by
  have hc := code_at (pc := 865) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma3_2 hpre i tr base) hat
    (next_mk (show t.pc = 865 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma3_3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 3 3, i, tr, base⟩ ⟨.mma 3 4, i, tr, base⟩ 867
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma3_3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 3 3, i, tr, base⟩ := by
  have hc := code_at (pc := 866) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma3_3 hpre i tr base) hat
    (next_mk (show t.pc = 866 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma3_4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 3 4, i, tr, base⟩ ⟨.mma 3 5, i, tr, base⟩ 868
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma3_4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 3 4, i, tr, base⟩ := by
  have hc := code_at (pc := 867) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma3_4 hpre i tr base) hat
    (next_mk (show t.pc = 867 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma3_5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 3 5, i, tr, base⟩ ⟨.mma 3 6, i, tr, base⟩ 869
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma3_5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 3 5, i, tr, base⟩ := by
  have hc := code_at (pc := 868) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma3_5 hpre i tr base) hat
    (next_mk (show t.pc = 868 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma3_6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 3 6, i, tr, base⟩ ⟨.mma 3 7, i, tr, base⟩ 870
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma3_6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 3 6, i, tr, base⟩ := by
  have hc := code_at (pc := 869) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma3_6 hpre i tr base) hat
    (next_mk (show t.pc = 869 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma3_7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 3 7, i, tr, base⟩ ⟨.elC 3, i, tr, base⟩ 871
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma3_7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 3 7, i, tr, base⟩ := by
  have hc := code_at (pc := 870) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma3_7 hpre i tr base) hat
    (next_mk (show t.pc = 870 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elM5_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.elM 5, i, tr, base⟩ ⟨.mma 5 0, i, tr, base⟩ 922
      [predW 5428 true]
      (List.range' 922 43) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run [split_desc, desc_bytes, join_bits]

private theorem run_elM5_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.elM 5, i, tr, base⟩ ⟨.elC 5, i, tr, base⟩ 922
      [predW 5428 false]
      (List.range' 922 51) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run [split_desc, desc_bytes, join_bits]

theorem step_elM5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elM 5, i, tr, base⟩ := by
  have hc := code_at (pc := 921) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elM5_lead hpre i tr base) hat
      (elect_mk (dst := none) (show t.pc = 921 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elM5_skip hpre i tr base) hat
      (elect_mk (dst := none) (show t.pc = 921 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma5_0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 5 0, i, tr, base⟩ ⟨.mma 5 1, i, tr, base⟩ 966
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma5_0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 5 0, i, tr, base⟩ := by
  have hc := code_at (pc := 965) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma5_0 hpre i tr base) hat
    (next_mk (show t.pc = 965 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma5_1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 5 1, i, tr, base⟩ ⟨.mma 5 2, i, tr, base⟩ 967
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma5_1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 5 1, i, tr, base⟩ := by
  have hc := code_at (pc := 966) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma5_1 hpre i tr base) hat
    (next_mk (show t.pc = 966 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma5_2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 5 2, i, tr, base⟩ ⟨.mma 5 3, i, tr, base⟩ 968
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma5_2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 5 2, i, tr, base⟩ := by
  have hc := code_at (pc := 967) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma5_2 hpre i tr base) hat
    (next_mk (show t.pc = 967 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma5_3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 5 3, i, tr, base⟩ ⟨.mma 5 4, i, tr, base⟩ 969
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma5_3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 5 3, i, tr, base⟩ := by
  have hc := code_at (pc := 968) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma5_3 hpre i tr base) hat
    (next_mk (show t.pc = 968 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma5_4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 5 4, i, tr, base⟩ ⟨.mma 5 5, i, tr, base⟩ 970
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma5_4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 5 4, i, tr, base⟩ := by
  have hc := code_at (pc := 969) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma5_4 hpre i tr base) hat
    (next_mk (show t.pc = 969 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma5_5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 5 5, i, tr, base⟩ ⟨.mma 5 6, i, tr, base⟩ 971
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma5_5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 5 5, i, tr, base⟩ := by
  have hc := code_at (pc := 970) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma5_5 hpre i tr base) hat
    (next_mk (show t.pc = 970 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma5_6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 5 6, i, tr, base⟩ ⟨.mma 5 7, i, tr, base⟩ 972
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma5_6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 5 6, i, tr, base⟩ := by
  have hc := code_at (pc := 971) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma5_6 hpre i tr base) hat
    (next_mk (show t.pc = 971 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma5_7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 5 7, i, tr, base⟩ ⟨.elC 5, i, tr, base⟩ 973
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma5_7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 5 7, i, tr, base⟩ := by
  have hc := code_at (pc := 972) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma5_7 hpre i tr base) hat
    (next_mk (show t.pc = 972 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elM2_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.elM 2, i, tr, base⟩ ⟨.mma 2 0, i, tr, base⟩ 768
      [predW 5390 true]
      (List.range' 768 7) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run [split_desc, desc_bytes, join_bits]

private theorem run_elM2_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.elM 2, i, tr, base⟩ ⟨.p2Wait 0 false, i, tr, base⟩ 768
      [predW 5390 false]
      (List.range' 768 23) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run [split_desc, desc_bytes, join_bits]

theorem step_elM2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elM 2, i, tr, base⟩ := by
  have hc := code_at (pc := 767) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elM2_lead hpre i tr base) hat
      (elect_mk (dst := none) (show t.pc = 767 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elM2_skip hpre i tr base) hat
      (elect_mk (dst := none) (show t.pc = 767 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma2_0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 2 0, i, tr, base⟩ ⟨.mma 2 1, i, tr, base⟩ 776
      []
      ([776, 777]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma2_0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 2 0, i, tr, base⟩ := by
  have hc := code_at (pc := 775) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma2_0 hpre i tr base) hat
    (next_mk (show t.pc = 775 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma2_1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 2 1, i, tr, base⟩ ⟨.mma 2 2, i, tr, base⟩ 779
      []
      ([779, 780]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma2_1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 2 1, i, tr, base⟩ := by
  have hc := code_at (pc := 778) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma2_1 hpre i tr base) hat
    (next_mk (show t.pc = 778 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma2_2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 2 2, i, tr, base⟩ ⟨.mma 2 3, i, tr, base⟩ 782
      []
      ([782, 783]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma2_2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 2 2, i, tr, base⟩ := by
  have hc := code_at (pc := 781) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma2_2 hpre i tr base) hat
    (next_mk (show t.pc = 781 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma2_3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 2 3, i, tr, base⟩ ⟨.mma 2 4, i, tr, base⟩ 785
      []
      ([785, 786]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma2_3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 2 3, i, tr, base⟩ := by
  have hc := code_at (pc := 784) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma2_3 hpre i tr base) hat
    (next_mk (show t.pc = 784 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma2_4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 2 4, i, tr, base⟩ ⟨.mma 2 5, i, tr, base⟩ 788
      []
      ([788, 789]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma2_4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 2 4, i, tr, base⟩ := by
  have hc := code_at (pc := 787) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma2_4 hpre i tr base) hat
    (next_mk (show t.pc = 787 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma2_5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 2 5, i, tr, base⟩ ⟨.p2Wait 0 true, i, tr, base⟩ 791
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma2_5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 2 5, i, tr, base⟩ := by
  have hc := code_at (pc := 790) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma2_5 hpre i tr base) hat
    (next_mk (show t.pc = 790 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma2_6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 2 6, i, tr, base⟩ ⟨.mma 2 7, i, tr, base⟩ 797
      []
      ([797, 798]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma2_6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 2 6, i, tr, base⟩ := by
  have hc := code_at (pc := 796) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma2_6 hpre i tr base) hat
    (next_mk (show t.pc = 796 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma2_7_w (hpre : Pre P L mem0) (i tr : Nat) (base : Value)
    (hw : kvSlot L i (1 + 2 * tr) = 5) :
    Runs mlook L g ⟨.mma 2 7, i, tr, base⟩ ⟨.kvWait 2, i, tr, base⟩ 800
      []
      ([800, 801, 802, 803, 804, 805, 806, 807]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  have hp1 := kvPar_lt L i (1 + 2 * tr)
  have hsu := kvSlot_succ L i (1 + 2 * tr)
  have hpu := kvPar_succ L i (1 + 2 * tr)
  rw [show 1 + 2 * tr + 1 = 2 + 2 * tr by omega] at hsu hpu
  simp only [hw, ↓reduceIte] at hsu hpu
  mma_run [inc_toNat (x := 5) (by decide), hw, Nat.cast_inj, decide_true, decide_false, six,
      six', ne_eq, not_true_eq_false, not_false_eq_true]

private theorem run_mma2_7_n (hpre : Pre P L mem0) (i tr : Nat) (base : Value)
    (hw : ¬ kvSlot L i (1 + 2 * tr) = 5) :
    Runs mlook L g ⟨.mma 2 7, i, tr, base⟩ ⟨.kvWait 2, i, tr, base⟩ 800
      []
      ([800, 801, 802, 803, 804, 805, 806, 807]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  have hp1 := kvPar_lt L i (1 + 2 * tr)
  have hsu := kvSlot_succ L i (1 + 2 * tr)
  have hpu := kvPar_succ L i (1 + 2 * tr)
  rw [show 1 + 2 * tr + 1 = 2 + 2 * tr by omega] at hsu hpu
  simp only [hw, ↓reduceIte] at hsu hpu
  have hne : ¬ kvSlot L i (1 + 2 * tr) + 1 = 6 := by omega
  mma_run [inc_toNat hs1, hne, Nat.cast_inj, decide_true, decide_false, six, six', ne_eq,
      not_true_eq_false, not_false_eq_true]

private theorem run_mma2_7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 2 7, i, tr, base⟩ ⟨.kvWait 2, i, tr, base⟩ 800
      []
      ([800, 801, 802, 803, 804, 805, 806, 807]) := fun t hat => by
  by_cases hw : kvSlot L i (1 + 2 * tr) = 5
  · exact run_mma2_7_w hpre i tr base hw t hat
  · exact run_mma2_7_n hpre i tr base hw t hat

theorem step_mma2_7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 2 7, i, tr, base⟩ := by
  have hc := code_at (pc := 799) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma2_7 hpre i tr base) hat
    (next_mk (show t.pc = 799 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_p2Wait0_lead_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.p2Wait 0 true, i, tr, base⟩ ⟨.mma 2 6, i, tr, base⟩ 792
      [predW 5399 true]
      ([792, 794, 795]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_p2Wait0_lead_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.p2Wait 0 true, i, tr, base⟩ ⟨.p2Wait 0 true, i, tr, base⟩ 792
      [predW 5399 false]
      ([792, 793]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_p2Wait0_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.p2Wait 0 true, i, tr, base⟩ := by
  have hc := code_at (pc := 791) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_p2Wait0_lead_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 791 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_p2Wait0_lead_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 791 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_p2Wait0_skip_ok_w (hpre : Pre P L mem0) (i tr : Nat) (base : Value)
    (hw : kvSlot L i (1 + 2 * tr) = 5) :
    Runs mlook L g ⟨.p2Wait 0 false, i, tr, base⟩ ⟨.kvWait 2, i, tr, base⟩ 792
      [predW 5399 true]
      ([792, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  have hp1 := kvPar_lt L i (1 + 2 * tr)
  have hsu := kvSlot_succ L i (1 + 2 * tr)
  have hpu := kvPar_succ L i (1 + 2 * tr)
  rw [show 1 + 2 * tr + 1 = 2 + 2 * tr by omega] at hsu hpu
  simp only [hw, ↓reduceIte] at hsu hpu
  mma_run [inc_toNat (x := 5) (by decide), hw, Nat.cast_inj, decide_true, decide_false, six,
      six', ne_eq, not_true_eq_false, not_false_eq_true]

private theorem run_p2Wait0_skip_ok_n (hpre : Pre P L mem0) (i tr : Nat) (base : Value)
    (hw : ¬ kvSlot L i (1 + 2 * tr) = 5) :
    Runs mlook L g ⟨.p2Wait 0 false, i, tr, base⟩ ⟨.kvWait 2, i, tr, base⟩ 792
      [predW 5399 true]
      ([792, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  have hp1 := kvPar_lt L i (1 + 2 * tr)
  have hsu := kvSlot_succ L i (1 + 2 * tr)
  have hpu := kvPar_succ L i (1 + 2 * tr)
  rw [show 1 + 2 * tr + 1 = 2 + 2 * tr by omega] at hsu hpu
  simp only [hw, ↓reduceIte] at hsu hpu
  have hne : ¬ kvSlot L i (1 + 2 * tr) + 1 = 6 := by omega
  mma_run [inc_toNat hs1, hne, Nat.cast_inj, decide_true, decide_false, six, six', ne_eq,
      not_true_eq_false, not_false_eq_true]

private theorem run_p2Wait0_skip_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.p2Wait 0 false, i, tr, base⟩ ⟨.kvWait 2, i, tr, base⟩ 792
      [predW 5399 true]
      ([792, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807]) :=
  fun t hat => by
  by_cases hw : kvSlot L i (1 + 2 * tr) = 5
  · exact run_p2Wait0_skip_ok_w hpre i tr base hw t hat
  · exact run_p2Wait0_skip_ok_n hpre i tr base hw t hat

private theorem run_p2Wait0_skip_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.p2Wait 0 false, i, tr, base⟩ ⟨.p2Wait 0 false, i, tr, base⟩ 792
      [predW 5399 false]
      ([792, 793]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_p2Wait0_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.p2Wait 0 false, i, tr, base⟩ := by
  have hc := code_at (pc := 791) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_p2Wait0_skip_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 791 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_p2Wait0_skip_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 791 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elM4_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.elM 4, i, tr, base⟩ ⟨.mma 4 0, i, tr, base⟩ 884
      [predW 5418 true]
      (List.range' 884 7) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run [split_desc, desc_bytes, join_bits]

private theorem run_elM4_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.elM 4, i, tr, base⟩ ⟨.p2Wait 1 false, i, tr, base⟩ 884
      [predW 5418 false]
      (List.range' 884 23) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run [split_desc, desc_bytes, join_bits]

theorem step_elM4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elM 4, i, tr, base⟩ := by
  have hc := code_at (pc := 883) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elM4_lead hpre i tr base) hat
      (elect_mk (dst := none) (show t.pc = 883 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elM4_skip hpre i tr base) hat
      (elect_mk (dst := none) (show t.pc = 883 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma4_0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 4 0, i, tr, base⟩ ⟨.mma 4 1, i, tr, base⟩ 892
      []
      ([892, 893]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma4_0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 4 0, i, tr, base⟩ := by
  have hc := code_at (pc := 891) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma4_0 hpre i tr base) hat
    (next_mk (show t.pc = 891 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma4_1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 4 1, i, tr, base⟩ ⟨.mma 4 2, i, tr, base⟩ 895
      []
      ([895, 896]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma4_1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 4 1, i, tr, base⟩ := by
  have hc := code_at (pc := 894) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma4_1 hpre i tr base) hat
    (next_mk (show t.pc = 894 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma4_2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 4 2, i, tr, base⟩ ⟨.mma 4 3, i, tr, base⟩ 898
      []
      ([898, 899]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma4_2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 4 2, i, tr, base⟩ := by
  have hc := code_at (pc := 897) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma4_2 hpre i tr base) hat
    (next_mk (show t.pc = 897 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma4_3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 4 3, i, tr, base⟩ ⟨.mma 4 4, i, tr, base⟩ 901
      []
      ([901, 902]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma4_3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 4 3, i, tr, base⟩ := by
  have hc := code_at (pc := 900) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma4_3 hpre i tr base) hat
    (next_mk (show t.pc = 900 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma4_4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 4 4, i, tr, base⟩ ⟨.mma 4 5, i, tr, base⟩ 904
      []
      ([904, 905]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma4_4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 4 4, i, tr, base⟩ := by
  have hc := code_at (pc := 903) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma4_4 hpre i tr base) hat
    (next_mk (show t.pc = 903 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma4_5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 4 5, i, tr, base⟩ ⟨.p2Wait 1 true, i, tr, base⟩ 907
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma4_5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 4 5, i, tr, base⟩ := by
  have hc := code_at (pc := 906) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma4_5 hpre i tr base) hat
    (next_mk (show t.pc = 906 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma4_6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 4 6, i, tr, base⟩ ⟨.mma 4 7, i, tr, base⟩ 913
      []
      ([913, 914]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma4_6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 4 6, i, tr, base⟩ := by
  have hc := code_at (pc := 912) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma4_6 hpre i tr base) hat
    (next_mk (show t.pc = 912 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma4_7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 4 7, i, tr, base⟩ ⟨.elC 4, i, tr, base⟩ 916
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma4_7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 4 7, i, tr, base⟩ := by
  have hc := code_at (pc := 915) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma4_7 hpre i tr base) hat
    (next_mk (show t.pc = 915 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_p2Wait1_lead_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.p2Wait 1 true, i, tr, base⟩ ⟨.mma 4 6, i, tr, base⟩ 908
      [predW 5427 true]
      ([908, 910, 911]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_p2Wait1_lead_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.p2Wait 1 true, i, tr, base⟩ ⟨.p2Wait 1 true, i, tr, base⟩ 908
      [predW 5427 false]
      ([908, 909]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_p2Wait1_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.p2Wait 1 true, i, tr, base⟩ := by
  have hc := code_at (pc := 907) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_p2Wait1_lead_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 907 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_p2Wait1_lead_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 907 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_p2Wait1_skip_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.p2Wait 1 false, i, tr, base⟩ ⟨.elC 4, i, tr, base⟩ 908
      [predW 5427 true]
      ([908, 910, 911, 912, 913, 914, 915]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_p2Wait1_skip_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.p2Wait 1 false, i, tr, base⟩ ⟨.p2Wait 1 false, i, tr, base⟩ 908
      [predW 5427 false]
      ([908, 909]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_p2Wait1_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.p2Wait 1 false, i, tr, base⟩ := by
  have hc := code_at (pc := 907) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_p2Wait1_skip_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 907 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_p2Wait1_skip_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 907 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elM6_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.elM 6, i, tr, base⟩ ⟨.mma 6 0, i, tr, base⟩ 1020
      [predW 5446 true]
      (List.range' 1020 7) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run [split_desc, desc_bytes, join_bits]

private theorem run_elM6_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.elM 6, i, tr, base⟩ ⟨.p2Wait 2 false, i, tr, base⟩ 1020
      [predW 5446 false]
      (List.range' 1020 23) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run [split_desc, desc_bytes, join_bits]

theorem step_elM6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elM 6, i, tr, base⟩ := by
  have hc := code_at (pc := 1019) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elM6_lead hpre i tr base) hat
      (elect_mk (dst := none) (show t.pc = 1019 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elM6_skip hpre i tr base) hat
      (elect_mk (dst := none) (show t.pc = 1019 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma6_0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 6 0, i, tr, base⟩ ⟨.mma 6 1, i, tr, base⟩ 1028
      []
      ([1028, 1029]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma6_0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 6 0, i, tr, base⟩ := by
  have hc := code_at (pc := 1027) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma6_0 hpre i tr base) hat
    (next_mk (show t.pc = 1027 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma6_1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 6 1, i, tr, base⟩ ⟨.mma 6 2, i, tr, base⟩ 1031
      []
      ([1031, 1032]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma6_1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 6 1, i, tr, base⟩ := by
  have hc := code_at (pc := 1030) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma6_1 hpre i tr base) hat
    (next_mk (show t.pc = 1030 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma6_2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 6 2, i, tr, base⟩ ⟨.mma 6 3, i, tr, base⟩ 1034
      []
      ([1034, 1035]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma6_2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 6 2, i, tr, base⟩ := by
  have hc := code_at (pc := 1033) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma6_2 hpre i tr base) hat
    (next_mk (show t.pc = 1033 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma6_3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 6 3, i, tr, base⟩ ⟨.mma 6 4, i, tr, base⟩ 1037
      []
      ([1037, 1038]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma6_3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 6 3, i, tr, base⟩ := by
  have hc := code_at (pc := 1036) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma6_3 hpre i tr base) hat
    (next_mk (show t.pc = 1036 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma6_4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 6 4, i, tr, base⟩ ⟨.mma 6 5, i, tr, base⟩ 1040
      []
      ([1040, 1041]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma6_4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 6 4, i, tr, base⟩ := by
  have hc := code_at (pc := 1039) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma6_4 hpre i tr base) hat
    (next_mk (show t.pc = 1039 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma6_5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 6 5, i, tr, base⟩ ⟨.p2Wait 2 true, i, tr, base⟩ 1043
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma6_5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 6 5, i, tr, base⟩ := by
  have hc := code_at (pc := 1042) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma6_5 hpre i tr base) hat
    (next_mk (show t.pc = 1042 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma6_6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 6 6, i, tr, base⟩ ⟨.mma 6 7, i, tr, base⟩ 1049
      []
      ([1049, 1050]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma6_6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 6 6, i, tr, base⟩ := by
  have hc := code_at (pc := 1048) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma6_6 hpre i tr base) hat
    (next_mk (show t.pc = 1048 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma6_7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 6 7, i, tr, base⟩ ⟨.elC 9, i, tr, base⟩ 1052
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma6_7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 6 7, i, tr, base⟩ := by
  have hc := code_at (pc := 1051) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma6_7 hpre i tr base) hat
    (next_mk (show t.pc = 1051 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_p2Wait2_lead_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.p2Wait 2 true, i, tr, base⟩ ⟨.mma 6 6, i, tr, base⟩ 1044
      [predW 5455 true]
      ([1044, 1046, 1047]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_p2Wait2_lead_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.p2Wait 2 true, i, tr, base⟩ ⟨.p2Wait 2 true, i, tr, base⟩ 1044
      [predW 5455 false]
      ([1044, 1045]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_p2Wait2_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.p2Wait 2 true, i, tr, base⟩ := by
  have hc := code_at (pc := 1043) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_p2Wait2_lead_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 1043 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_p2Wait2_lead_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 1043 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_p2Wait2_skip_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.p2Wait 2 false, i, tr, base⟩ ⟨.elC 9, i, tr, base⟩ 1044
      [predW 5455 true]
      ([1044, 1046, 1047, 1048, 1049, 1050, 1051]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_p2Wait2_skip_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.p2Wait 2 false, i, tr, base⟩ ⟨.p2Wait 2 false, i, tr, base⟩ 1044
      [predW 5455 false]
      ([1044, 1045]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_p2Wait2_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.p2Wait 2 false, i, tr, base⟩ := by
  have hc := code_at (pc := 1043) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_p2Wait2_skip_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 1043 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_p2Wait2_skip_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 1043 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elM7_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.elM 7, i, tr, base⟩ ⟨.mma 7 0, i, tr, base⟩ 1065
      [predW 5457 true]
      (List.range' 1065 7) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run [split_desc, desc_bytes, join_bits]

private theorem run_elM7_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.elM 7, i, tr, base⟩ ⟨.p2Wait 3 false, i, tr, base⟩ 1065
      [predW 5457 false]
      (List.range' 1065 23) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run [split_desc, desc_bytes, join_bits]

theorem step_elM7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elM 7, i, tr, base⟩ := by
  have hc := code_at (pc := 1064) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elM7_lead hpre i tr base) hat
      (elect_mk (dst := none) (show t.pc = 1064 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elM7_skip hpre i tr base) hat
      (elect_mk (dst := none) (show t.pc = 1064 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma7_0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 7 0, i, tr, base⟩ ⟨.mma 7 1, i, tr, base⟩ 1073
      []
      ([1073, 1074]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma7_0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 7 0, i, tr, base⟩ := by
  have hc := code_at (pc := 1072) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma7_0 hpre i tr base) hat
    (next_mk (show t.pc = 1072 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma7_1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 7 1, i, tr, base⟩ ⟨.mma 7 2, i, tr, base⟩ 1076
      []
      ([1076, 1077]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma7_1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 7 1, i, tr, base⟩ := by
  have hc := code_at (pc := 1075) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma7_1 hpre i tr base) hat
    (next_mk (show t.pc = 1075 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma7_2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 7 2, i, tr, base⟩ ⟨.mma 7 3, i, tr, base⟩ 1079
      []
      ([1079, 1080]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma7_2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 7 2, i, tr, base⟩ := by
  have hc := code_at (pc := 1078) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma7_2 hpre i tr base) hat
    (next_mk (show t.pc = 1078 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma7_3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 7 3, i, tr, base⟩ ⟨.mma 7 4, i, tr, base⟩ 1082
      []
      ([1082, 1083]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma7_3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 7 3, i, tr, base⟩ := by
  have hc := code_at (pc := 1081) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma7_3 hpre i tr base) hat
    (next_mk (show t.pc = 1081 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma7_4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 7 4, i, tr, base⟩ ⟨.mma 7 5, i, tr, base⟩ 1085
      []
      ([1085, 1086]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma7_4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 7 4, i, tr, base⟩ := by
  have hc := code_at (pc := 1084) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma7_4 hpre i tr base) hat
    (next_mk (show t.pc = 1084 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma7_5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 7 5, i, tr, base⟩ ⟨.p2Wait 3 true, i, tr, base⟩ 1088
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma7_5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 7 5, i, tr, base⟩ := by
  have hc := code_at (pc := 1087) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma7_5 hpre i tr base) hat
    (next_mk (show t.pc = 1087 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma7_6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 7 6, i, tr, base⟩ ⟨.mma 7 7, i, tr, base⟩ 1094
      []
      ([1094, 1095]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma7_6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 7 6, i, tr, base⟩ := by
  have hc := code_at (pc := 1093) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma7_6 hpre i tr base) hat
    (next_mk (show t.pc = 1093 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_mma7_7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.mma 7 7, i, tr, base⟩ ⟨.elC 10, i, tr, base⟩ 1097
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_mma7_7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.mma 7 7, i, tr, base⟩ := by
  have hc := code_at (pc := 1096) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun t hat => guard_true (RegsHold.mem hat.2.2.2.2.2 (by
    simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl,
      qkTbl, pvTbl, blk]))) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_mma7_7 hpre i tr base) hat
    (next_mk (show t.pc = 1096 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_p2Wait3_lead_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.p2Wait 3 true, i, tr, base⟩ ⟨.mma 7 6, i, tr, base⟩ 1089
      [predW 5466 true]
      ([1089, 1091, 1092]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_p2Wait3_lead_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.p2Wait 3 true, i, tr, base⟩ ⟨.p2Wait 3 true, i, tr, base⟩ 1089
      [predW 5466 false]
      ([1089, 1090]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_p2Wait3_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.p2Wait 3 true, i, tr, base⟩ := by
  have hc := code_at (pc := 1088) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_p2Wait3_lead_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 1088 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_p2Wait3_lead_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 1088 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_p2Wait3_skip_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.p2Wait 3 false, i, tr, base⟩ ⟨.elC 10, i, tr, base⟩ 1089
      [predW 5466 true]
      ([1089, 1091, 1092, 1093, 1094, 1095, 1096]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_p2Wait3_skip_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.p2Wait 3 false, i, tr, base⟩ ⟨.p2Wait 3 false, i, tr, base⟩ 1089
      [predW 5466 false]
      ([1089, 1090]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_p2Wait3_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.p2Wait 3 false, i, tr, base⟩ := by
  have hc := code_at (pc := 1088) (by decide)
  simp only [reduceMCodeB] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_p2Wait3_skip_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 1088 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_p2Wait3_skip_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 1088 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩


end Steps

/-! ### Every state steps -/

section Main
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- **Every state of the MMA warp discharges its step obligation.** -/
theorem steps (hpre : Pre P L mem0) (hg : g < L.threads) : ∀ d, (machine L g).StepAt d := by
  rintro ⟨s, i, tr, base⟩
  cases s with
  | setMaxReg => exact step_setMaxReg i tr base
  | alloc => exact step_alloc i tr base
  | allocWrite => exact step_allocWrite i tr base
  | bar0 => exact step_bar0 hpre i tr base
  | ldBase => exact step_ldBase hpre i tr base
  | shflQ => exact step_shflQ hpre hg i tr base
  | relinquish => exact step_relinquish hpre i tr base
  | bar1 => exact step_bar1 hpre hg i tr base
  | arrivePeer => exact step_arrivePeer hpre i tr base
  | waitDealloc => exact step_waitDealloc hpre i tr base
  | dealloc => exact step_dealloc i tr base
  | exit => exact step_exit i tr base
  | qWait k =>
    fin_cases k
    · exact step_qWait0 hpre i tr base
    · exact step_qWait1 hpre i tr base
  | kvWait k =>
    fin_cases k
    · exact step_kvWait0 hpre i tr base
    · exact step_kvWait1 hpre i tr base
    · exact step_kvWait2 hpre i tr base
    · exact step_kvWait3 hpre i tr base
  | pWait k =>
    fin_cases k
    · exact step_pWait0 hpre i tr base
    · exact step_pWait1 hpre i tr base
    · exact step_pWait2 hpre i tr base
    · exact step_pWait3 hpre i tr base
  | p2Wait k lead =>
    fin_cases k <;> cases lead
    · exact step_p2Wait0_skip hpre i tr base
    · exact step_p2Wait0_lead hpre i tr base
    · exact step_p2Wait1_skip hpre i tr base
    · exact step_p2Wait1_lead hpre i tr base
    · exact step_p2Wait2_skip hpre i tr base
    · exact step_p2Wait2_lead hpre i tr base
    · exact step_p2Wait3_skip hpre i tr base
    · exact step_p2Wait3_lead hpre i tr base
  | shfl k =>
    fin_cases k
    · exact step_shfl0 hpre i tr base
    · exact step_shfl1 hpre i tr base
    · exact step_shfl2 hpre i tr base
    · exact step_shfl3 hpre i tr base
    · exact step_shfl4 hpre i tr base
    · exact step_shfl5 hpre i tr base
    · exact step_shfl6 hpre i tr base
    · exact step_shfl7 hpre i tr base
    · exact step_shfl8 hpre i tr base
    · exact step_shfl9 hpre i tr base
    · exact step_shfl10 hpre i tr base
    · exact step_shfl11 hpre i tr base
    · exact step_shfl12 hpre i tr base
    · exact step_shfl13 hpre i tr base
  | elM b =>
    fin_cases b
    · exact step_elM0 hpre i tr base
    · exact step_elM1 hpre i tr base
    · exact step_elM2 hpre i tr base
    · exact step_elM3 hpre i tr base
    · exact step_elM4 hpre i tr base
    · exact step_elM5 hpre i tr base
    · exact step_elM6 hpre i tr base
    · exact step_elM7 hpre i tr base
  | mma b j =>
    fin_cases b <;> fin_cases j
    · exact step_mma0_0 hpre i tr base
    · exact step_mma0_1 hpre i tr base
    · exact step_mma0_2 hpre i tr base
    · exact step_mma0_3 hpre i tr base
    · exact step_mma0_4 hpre i tr base
    · exact step_mma0_5 hpre i tr base
    · exact step_mma0_6 hpre i tr base
    · exact step_mma0_7 hpre i tr base
    · exact step_mma1_0 hpre i tr base
    · exact step_mma1_1 hpre i tr base
    · exact step_mma1_2 hpre i tr base
    · exact step_mma1_3 hpre i tr base
    · exact step_mma1_4 hpre i tr base
    · exact step_mma1_5 hpre i tr base
    · exact step_mma1_6 hpre i tr base
    · exact step_mma1_7 hpre i tr base
    · exact step_mma2_0 hpre i tr base
    · exact step_mma2_1 hpre i tr base
    · exact step_mma2_2 hpre i tr base
    · exact step_mma2_3 hpre i tr base
    · exact step_mma2_4 hpre i tr base
    · exact step_mma2_5 hpre i tr base
    · exact step_mma2_6 hpre i tr base
    · exact step_mma2_7 hpre i tr base
    · exact step_mma3_0 hpre i tr base
    · exact step_mma3_1 hpre i tr base
    · exact step_mma3_2 hpre i tr base
    · exact step_mma3_3 hpre i tr base
    · exact step_mma3_4 hpre i tr base
    · exact step_mma3_5 hpre i tr base
    · exact step_mma3_6 hpre i tr base
    · exact step_mma3_7 hpre i tr base
    · exact step_mma4_0 hpre i tr base
    · exact step_mma4_1 hpre i tr base
    · exact step_mma4_2 hpre i tr base
    · exact step_mma4_3 hpre i tr base
    · exact step_mma4_4 hpre i tr base
    · exact step_mma4_5 hpre i tr base
    · exact step_mma4_6 hpre i tr base
    · exact step_mma4_7 hpre i tr base
    · exact step_mma5_0 hpre i tr base
    · exact step_mma5_1 hpre i tr base
    · exact step_mma5_2 hpre i tr base
    · exact step_mma5_3 hpre i tr base
    · exact step_mma5_4 hpre i tr base
    · exact step_mma5_5 hpre i tr base
    · exact step_mma5_6 hpre i tr base
    · exact step_mma5_7 hpre i tr base
    · exact step_mma6_0 hpre i tr base
    · exact step_mma6_1 hpre i tr base
    · exact step_mma6_2 hpre i tr base
    · exact step_mma6_3 hpre i tr base
    · exact step_mma6_4 hpre i tr base
    · exact step_mma6_5 hpre i tr base
    · exact step_mma6_6 hpre i tr base
    · exact step_mma6_7 hpre i tr base
    · exact step_mma7_0 hpre i tr base
    · exact step_mma7_1 hpre i tr base
    · exact step_mma7_2 hpre i tr base
    · exact step_mma7_3 hpre i tr base
    · exact step_mma7_4 hpre i tr base
    · exact step_mma7_5 hpre i tr base
    · exact step_mma7_6 hpre i tr base
    · exact step_mma7_7 hpre i tr base
  | elC c =>
    fin_cases c
    · exact step_elC0 hpre i tr base
    · exact step_elC1 hpre i tr base
    · exact step_elC2 hpre i tr base
    · exact step_elC3 hpre i tr base
    · exact step_elC4 hpre i tr base
    · exact step_elC5 hpre i tr base
    · exact step_elC6 hpre i tr base
    · exact step_elC7 hpre i tr base
    · exact step_elC8 hpre i tr base
    · exact step_elC9 hpre i tr base
    · exact step_elC10 hpre i tr base
    · exact step_elC11 hpre i tr base
  | commit c =>
    fin_cases c
    · exact step_commit0 hpre i tr base
    · exact step_commit1 hpre i tr base
    · exact step_commit2 hpre i tr base
    · exact step_commit3 hpre i tr base
    · exact step_commit4 hpre i tr base
    · exact step_commit5 hpre i tr base
    · exact step_commit6 hpre i tr base
    · exact step_commit7 hpre i tr base
    · exact step_commit8 hpre i tr base
    · exact step_commit9 hpre i tr base
    · exact step_commit10 hpre i tr base
    · exact step_commit11 hpre i tr base

private theorem warp_mma {w : Nat} (h : RoleKind.ofWarp w = .mma) : w = 12 := by
  unfold RoleKind.ofWarp at h
  split_ifs at h
  simp_all

/-- **The MMA warp's entry**: the prologue's hand-off is a state of `start`. -/
theorem entry (_hpre : Pre P L mem0) (_hg : g < L.threads)
    (hw : RoleKind.ofWarp (warpOf L g) = .mma) {t : TState} (he : Entry L g .mma t) :
    (machine L g).AtD start t ∧ (machine L g).inv start := by
  have hb := he.base
  rw [warp_mma hw] at hb
  exact ⟨⟨he.pc, he.sub, he.acc, he.fault, hb, he.tot 3904 rfl, trivial⟩,
    ⟨⟨.inl rfl, nofun, trivial⟩, nofun⟩⟩

/-! ### Defined templates -/

private theorem code_eqB {pc : Nat} {ins : Instr} (hs : (mlook pc).isSome = true)
    (hc : kernel.code[pc]? = some ins) : ins = lkCode mlook pc :=
  Option.some.inj (hc.symm.trans (code_at hs))

private theorem readBits_base {t : TState} {r : Nat} {v : Value} (h : t.regs r = some v)
    (hb : (bitsOf v).isSome = true) : ∃ x, readBits L g t 32 (.reg r) = .ok x := by
  cases v <;> simp_all [bitsOf, readBits, readReg, pure, Except.pure, bind, Except.bind]
  all_goals first
    | (obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hb; rw [hn]; exact ⟨_, rfl⟩)
    | simp [Value.bitPattern] at hb

/-- The registers of a state's table. -/
local macro "reg_tblB" h:ident : term => `(RegsHold.mem $h (by
  simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl,
    lastTbl, qkTbl, pvTbl, blk, rQDesc, shflDst, shflSrc, rCMask, qLow]))

private theorem shfl_ok {A : List Assumption} {t : TState} {mode : ShflMode}
    {ty : Option DType} {d a : Nat} {b c : Int} {f : Fault}
    (hsrc : (t.regs a).map Value.bytes = some 4) (hbl : L.block % 32 = 0)
    (htm : eventTmpl A L g t (.warp ⟨.shfl mode, ty, [some d], [.reg a, .imm b, .imm c],
      some (.imm (-1))⟩) = .ub f) : False := by
  have hrule : WarpInstr.rule ⟨.shfl mode, ty, [some d], [.reg a, .imm b, .imm c],
      some (.imm (-1))⟩ = some .threadShfl := by cases mode <;> rfl
  simp only [eventTmpl, warpTmpl, hrule, shflTmpl] at htm
  cases hv : t.regs a with
  | none => simp [hv] at hsrc
  | some v =>
    simp only [hv, Option.map_some, Option.some.injEq] at hsrc
    simp [readBits, readValue, readReg, hv, hsrc, hbl, truncBits, pure, Except.pure, bind,
      Except.bind] at htm

private theorem elect_ok {A : List Assumption} {t : TState} {ty : Option DType}
    {dst : Option Nat} {p : Nat} {f : Fault} (hlane : laneOf L g < 32)
    (htm : eventTmpl A L g t (.warp ⟨.elect, ty, [dst, some p], [], some (.imm (-1))⟩) =
      .ub f) : False := by
  simp only [eventTmpl, warpTmpl_elect, electTmpl] at htm
  simp [readBits, truncBits, electMember, hlane, pure, Except.pure] at htm
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one] at htm
  simp [hlane] at htm

private theorem tm_shfl {k : Fin 14} {i tt : Nat} {base : Value} {t : TState} {ins : Instr}
    {f : Fault} (h : AtD L g ⟨.shfl k, i, tt, base⟩ t)
    (hc : kernel.code[(Site.shfl k).pc]? = some ins)
    (htm : eventTmpl asms L g t ins.op = .ub f) (hbl : L.block % 32 = 0) : False := by
  have hR := atD_regs h
  fin_cases k <;> (have hx := code_eqB (by decide) hc; subst hx) <;>
    simp only [reduceMCodeB, Int.ofNat_eq_natCast] at htm
  · have hr : t.regs (shflSrc 0) = some (b32 (kLo L (kvSlot L i 0))) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 1) = some (b32 0) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 2) = some (b32 128) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 3) = some (b32 64) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 4) = some (b32 (vLo L (kvSlot L i (1 + 2 * tt)))) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 5) = some (b32 256) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 6) = some (b32 (kLo L (kvSlot L i (2 + 2 * tt)))) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 7) = some (b32 192) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 8) = some (b32 384) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 9) = some (b32 64) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 10) = some (b32 (vLo L (kvSlot L i (1 + 2 * tt)))) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 11) = some (b32 256) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 12) = some (b32 192) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 13) = some (b32 384) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm

private theorem tm_elM {b : Fin 8} {t : TState} {ins : Instr} {f : Fault}
    (hc : kernel.code[(Site.elM b).pc]? = some ins)
    (htm : eventTmpl asms L g t ins.op = .ub f) (hlane : laneOf L g < 32) : False := by
  fin_cases b <;> (have hx := code_eqB (by decide) hc; subst hx) <;>
    simp only [reduceMCodeB] at htm <;> exact elect_ok hlane htm

private theorem tm_elC {c : Fin 12} {t : TState} {ins : Instr} {f : Fault}
    (hc : kernel.code[(Site.elC c).pc]? = some ins)
    (htm : eventTmpl asms L g t ins.op = .ub f) (hlane : laneOf L g < 32) : False := by
  fin_cases c <;> (have hx := code_eqB (by decide) hc; subst hx) <;>
    simp only [reduceMCodeB] at htm <;> exact elect_ok hlane htm

/-- **No MMA site's template is undefined behaviour.** -/
theorem tmplOk (hpre : Pre P L mem0) (hg : g < L.threads) : (machine L g).TmplOk := by
  rintro ⟨site, i, tt, base⟩ t ins hat hi hc f htm
  change AtD L g ⟨site, i, tt, base⟩ t at hat
  change kernel.code[site.pc]? = some ins at hc
  have hev : Ev L g ⟨site, i, tt, base⟩ ⟨site.pc, .ub f⟩ :=
    site_event hpre hg (d := ⟨site, i, tt, base⟩) (o := none) hat hi hc
      (by rw [htm]; exact ⟨rfl, rfl⟩)
  have hbl : L.block % 32 = 0 := by rw [hpre.block]
  have hlane : laneOf L g < 32 := by unfold laneOf; omega
  obtain ⟨hsb, hal⟩ := shb hpre
  have hv512 : Tmem.validColumns 512 = true := by decide
  obtain ⟨hpc, hs, ha, hflt, hB, hR⟩ := hat
  cases site with
  | shfl k => exact tm_shfl ⟨hpc, hs, ha, hflt, hB, hR⟩ hc htm hbl
  | elM b => exact tm_elM hc htm hlane
  | elC c => exact tm_elC hc htm hlane
  | setMaxReg =>
    have hx := code_eqB (by decide) hc; subst hx; simp only [reduceMCodeB, Int.ofNat_eq_natCast]
        at htm
    simp [eventTmpl, SetMaxNReg.tmpl, SetMaxNReg.validCount] at htm
  | alloc =>
    have hx := code_eqB (by decide) hc; subst hx; simp only [reduceMCodeB, Int.ofNat_eq_natCast]
        at htm
    have h337 : t.regs 337 = some (b32 (L.sharedBase + 0)) := by rw [hB.smem, Prologue.sb]
    have he := effAddr_shared_off (L := L) (g := g) (k := 328) h337
      (show L.sharedBase + 0 + 328 < 2 ^ 32 by omega)
    have h861 : t.regs rCols = some (b32 512) := reg_tblB hR
    simp only [eventTmpl, tcTmpl, he] at htm
    simp [
      readBits_b32 h861 (by decide), hbl, ofExec, bind, Except.bind, pure, Except.pure, hv512,
      show (L.sharedBase + 0 + 328) % 4 = 0 by omega] at htm
    split_ifs at htm <;> cases htm
  | allocWrite =>
    have hx := code_eqB (by decide) hc; subst hx; simp only [reduceMCodeB, Int.ofNat_eq_natCast]
        at htm
    have h337 : t.regs 337 = some (b32 (L.sharedBase + 0)) := by rw [hB.smem, Prologue.sb]
    have he := effAddr_shared_off (L := L) (g := g) (k := 328) h337
      (show L.sharedBase + 0 + 328 < 2 ^ 32 by omega)
    have h861 : t.regs rCols = some (b32 512) := reg_tblB hR
    simp only [eventTmpl, tcTmpl, he] at htm
    simp [
      readBits_b32 h861 (by decide), hbl, ofExec, bind, Except.bind, pure, Except.pure, hv512,
      show (L.sharedBase + 0 + 328) % 4 = 0 by omega] at htm
    split_ifs at htm <;> cases htm
  | bar0 =>
    have hx := code_eqB (by decide) hc; subst hx; simp only [reduceMCodeB, Int.ofNat_eq_natCast]
        at htm
    rw [barSyncN_imm_tmpl (id := 2) (cnt := 416) (by decide) (by decide)] at htm
    cases htm
  | bar1 =>
    have hx := code_eqB (by decide) hc; subst hx; simp only [reduceMCodeB, Int.ofNat_eq_natCast]
        at htm
    rw [barSyncN_imm_tmpl (id := 2) (cnt := 416) (by decide) (by decide)] at htm
    cases htm
  | relinquish =>
    have hx := code_eqB (by decide) hc; subst hx; simp only [reduceMCodeB, Int.ofNat_eq_natCast]
        at htm
    simp [eventTmpl, tcTmpl, hbl, ofExec, pure, Except.pure] at htm
  | exit =>
    have hx := code_eqB (by decide) hc; subst hx; simp only [reduceMCodeB, Int.ofNat_eq_natCast]
        at htm
    cases htm
  | ldBase =>
    have hx := code_eqB (by decide) hc; subst hx; simp only [reduceMCodeB, Int.ofNat_eq_natCast]
        at htm
    have h337 : t.regs 337 = some (b32 (L.sharedBase + 0)) := by rw [hB.smem, Prologue.sb]
    have he := effAddr_shared_off (L := L) (g := g) (k := 328) h337
      (show L.sharedBase + 0 + 328 < 2 ^ 32 by omega)
    simp only [eventTmpl] at htm
    rw [memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at htm
    simp only [loadTmpl, he, bind, Except.bind] at htm
    rw [elemAcc_ok (by decide) (by show (L.sharedBase + 0 + 328) % 4 = 0; omega)] at htm
    simp at htm
  | dealloc =>
    have hx := code_eqB (by decide) hc; subst hx; simp only [reduceMCodeB, Int.ofNat_eq_natCast]
        at htm
    have h960 : t.regs rDeCols = some (b32 512) := reg_tblB hR
    have h379 : t.regs rBase = some base := reg_tblB hR
    obtain ⟨x, hx⟩ := readBits_base (L := L) (g := g) h379 (hi.2 rfl)
    unfold eventTmpl at htm
    simp [tcTmpl, hx, readBits_b32 h960 (by decide), hbl, ofExec, bind, Except.bind, pure,
      Except.pure, hv512] at htm
  | shflQ =>
    have hx := code_eqB (by decide) hc; subst hx; simp only [reduceMCodeB, Int.ofNat_eq_natCast]
        at htm
    have hr : t.regs rQSrc = some (b32 (qLo L false)) := reg_tblB hR
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  | _ => simp [Ev, isMma] at hev

end Main
end
end PTX.Kernels.FlashAttn4Fwd.Proof.Mma
