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

/-! # MMA warp PV groups and probability waits -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Mma
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step Mma.V5

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section Steps
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
end
end PTX.Kernels.FlashAttn4Fwd.Proof.Mma
