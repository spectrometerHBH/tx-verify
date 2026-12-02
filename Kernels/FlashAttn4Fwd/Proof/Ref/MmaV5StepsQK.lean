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

/-! # MMA warp QK groups -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Mma
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step Mma.V5

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section Steps
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}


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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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
  simp only [reduceMCode] at hc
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

end Steps
end
end PTX.Kernels.FlashAttn4Fwd.Proof.Mma
