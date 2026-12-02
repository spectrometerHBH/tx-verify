-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.MmaDef
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Lemmas.Hw.Isa.Tmpl
import Lemmas.V5.Core.Tmpl
import Mathlib.Tactic.FinCases
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tc
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.Domain.Trace
public import Lemmas.Exec.Execution.EventFrameSource
public import Tactics.PccClose
public meta import Lean
public import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5Common

public section

/-! # MMA warp synchronization and hand-off steps -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Mma
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step Mma.V5

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section Steps
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

private theorem run_qWait0_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.qWait 0, i, tr, base⟩ ⟨.kvWait 0, i, tr, base⟩ 596
      [predW 5353 true]
      ([596, 598, 599, 600]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_qWait0_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.qWait 0, i, tr, base⟩ ⟨.qWait 0, i, tr, base⟩ 596
      [predW 5353 false]
      ([596, 597]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_qWait0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.qWait 0, i, tr, base⟩ := by
  have hc := code_at (pc := 595) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_qWait0_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 595 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_qWait0_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 595 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_qWait1_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.qWait 1, i, tr, base⟩ ⟨.shfl 2, i, tr, base⟩ 671
      [predW 5371 true]
      ([671, 673]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_qWait1_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.qWait 1, i, tr, base⟩ ⟨.qWait 1, i, tr, base⟩ 671
      [predW 5371 false]
      ([671, 672]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_qWait1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.qWait 1, i, tr, base⟩ := by
  have hc := code_at (pc := 670) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_qWait1_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 670 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_qWait1_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 670 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_kvWait0_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.kvWait 0, i, tr, base⟩ ⟨.shfl 0, i, tr, base⟩ 602
      [predW 5354 true]
      ([602, 604, 605, 606, 607, 608, 609]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_kvWait0_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.kvWait 0, i, tr, base⟩ ⟨.kvWait 0, i, tr, base⟩ 602
      [predW 5354 false]
      ([602, 603]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_kvWait0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.kvWait 0, i, tr, base⟩ := by
  have hc := code_at (pc := 601) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_kvWait0_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 601 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_kvWait0_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 601 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_kvWait1_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.kvWait 1, i, tr, base⟩ ⟨.pWait 0, i, tr, base⟩ 752
      [predW 5388 true]
      ([752]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_kvWait1_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.kvWait 1, i, tr, base⟩ ⟨.kvWait 1, i, tr, base⟩ 752
      [predW 5388 false]
      ([752, 753]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_kvWait1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.kvWait 1, i, tr, base⟩ := by
  have hc := code_at (pc := 751) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_kvWait1_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 751 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_kvWait1_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 751 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_kvWait2_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.kvWait 2, i, tr, base⟩ ⟨.shfl 6, i, tr, base⟩ 809
      [predW 5400 true]
      ([809, 811, 812, 813, 814, 815, 816]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_kvWait2_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.kvWait 2, i, tr, base⟩ ⟨.kvWait 2, i, tr, base⟩ 809
      [predW 5400 false]
      ([809, 810]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_kvWait2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.kvWait 2, i, tr, base⟩ := by
  have hc := code_at (pc := 808) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_kvWait2_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 808 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_kvWait2_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 808 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_kvWait3_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.kvWait 3, i, tr, base⟩ ⟨.pWait 2, i, tr, base⟩ 1004
      [predW 5444 true]
      ([1004]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_kvWait3_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.kvWait 3, i, tr, base⟩ ⟨.kvWait 3, i, tr, base⟩ 1004
      [predW 5444 false]
      ([1004, 1005]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_kvWait3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.kvWait 3, i, tr, base⟩ := by
  have hc := code_at (pc := 1003) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_kvWait3_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 1003 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_kvWait3_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 1003 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_pWait0_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.pWait 0, i, tr, base⟩ ⟨.shfl 3, i, tr, base⟩ 755
      [predW 5389 true]
      ([755, 757, 758, 759, 760, 761, 762]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_pWait0_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.pWait 0, i, tr, base⟩ ⟨.pWait 0, i, tr, base⟩ 755
      [predW 5389 false]
      ([755, 756]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_pWait0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.pWait 0, i, tr, base⟩ := by
  have hc := code_at (pc := 754) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_pWait0_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 754 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_pWait0_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 754 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_pWait1_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.pWait 1, i, tr, base⟩ ⟨.shfl 7, i, tr, base⟩ 877
      [predW 5417 true]
      ([877, 879]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_pWait1_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.pWait 1, i, tr, base⟩ ⟨.pWait 1, i, tr, base⟩ 877
      [predW 5417 false]
      ([877, 878]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_pWait1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.pWait 1, i, tr, base⟩ := by
  have hc := code_at (pc := 876) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_pWait1_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 876 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_pWait1_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 876 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_pWait2_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.pWait 2, i, tr, base⟩ ⟨.shfl 9, i, tr, base⟩ 1007
      [predW 5445 true]
      ([1007, 1009, 1010, 1011, 1012, 1013, 1014]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_pWait2_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.pWait 2, i, tr, base⟩ ⟨.pWait 2, i, tr, base⟩ 1007
      [predW 5445 false]
      ([1007, 1008]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_pWait2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.pWait 2, i, tr, base⟩ := by
  have hc := code_at (pc := 1006) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_pWait2_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 1006 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_pWait2_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 1006 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_pWait3_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.pWait 3, i, tr, base⟩ ⟨.shfl 12, i, tr, base⟩ 1058
      [predW 5456 true]
      ([1058, 1060]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_pWait3_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.pWait 3, i, tr, base⟩ ⟨.pWait 3, i, tr, base⟩ 1058
      [predW 5456 false]
      ([1058, 1059]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_pWait3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.pWait 3, i, tr, base⟩ := by
  have hc := code_at (pc := 1057) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_pWait3_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 1057 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_pWait3_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 1057 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_shfl0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 0, i, tr, base⟩ ⟨.shfl 1, i, tr, base⟩ 611
      [(rSh0, b32 (kLo L (kvSlot L i 0)))]
      ([611]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 0, i, tr, base⟩ := by
  have hc := code_at (pc := 610) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 (kLo L (kvSlot L i 0))
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl0 hpre i tr base) hat
      (next_set_mk (show t.pc = 610 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 1, i, tr, base⟩ ⟨.elM 0, i, tr, base⟩ 613
      [(rSh1, b32 0)]
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 1, i, tr, base⟩ := by
  have hc := code_at (pc := 612) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 0
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl1 hpre i tr base) hat
      (next_set_mk (show t.pc = 612 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 2, i, tr, base⟩ ⟨.elM 1, i, tr, base⟩ 675
      [(rSh2, b32 128)]
      ([675]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 2, i, tr, base⟩ := by
  have hc := code_at (pc := 674) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 128
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl2 hpre i tr base) hat
      (next_set_mk (show t.pc = 674 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 3, i, tr, base⟩ ⟨.shfl 4, i, tr, base⟩ 764
      [(rSh3, b32 64)]
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 3, i, tr, base⟩ := by
  have hc := code_at (pc := 763) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 64
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl3 hpre i tr base) hat
      (next_set_mk (show t.pc = 763 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 4, i, tr, base⟩ ⟨.shfl 5, i, tr, base⟩ 765
      [(rSh4, b32 (vLo L (kvSlot L i (1 + 2 * tr))))]
      ([765]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 4, i, tr, base⟩ := by
  have hc := code_at (pc := 764) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 (vLo L (kvSlot L i (1 + 2 * tr)))
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl4 hpre i tr base) hat
      (next_set_mk (show t.pc = 764 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 5, i, tr, base⟩ ⟨.elM 2, i, tr, base⟩ 767
      [(rSh5, b32 256)]
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 5, i, tr, base⟩ := by
  have hc := code_at (pc := 766) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 256
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl5 hpre i tr base) hat
      (next_set_mk (show t.pc = 766 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 6, i, tr, base⟩ ⟨.elM 3, i, tr, base⟩ 818
      [(rSh6, b32 (kLo L (kvSlot L i (2 + 2 * tr))))]
      ([818]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 6, i, tr, base⟩ := by
  have hc := code_at (pc := 817) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 (kLo L (kvSlot L i (2 + 2 * tr)))
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl6 hpre i tr base) hat
      (next_set_mk (show t.pc = 817 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 7, i, tr, base⟩ ⟨.shfl 8, i, tr, base⟩ 881
      [(rSh7, b32 192)]
      ([881]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 7, i, tr, base⟩ := by
  have hc := code_at (pc := 880) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 192
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl7 hpre i tr base) hat
      (next_set_mk (show t.pc = 880 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl8 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 8, i, tr, base⟩ ⟨.elM 4, i, tr, base⟩ 883
      [(rSh8, b32 384)]
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl8 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 8, i, tr, base⟩ := by
  have hc := code_at (pc := 882) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 384
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl8 hpre i tr base) hat
      (next_set_mk (show t.pc = 882 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl9 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 9, i, tr, base⟩ ⟨.shfl 10, i, tr, base⟩ 1016
      [(rSh9, b32 64)]
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl9 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 9, i, tr, base⟩ := by
  have hc := code_at (pc := 1015) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 64
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl9 hpre i tr base) hat
      (next_set_mk (show t.pc = 1015 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl10 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 10, i, tr, base⟩ ⟨.shfl 11, i, tr, base⟩ 1017
      [(rSh10, b32 (vLo L (kvSlot L i (1 + 2 * tr))))]
      ([1017]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl10 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 10, i, tr, base⟩ := by
  have hc := code_at (pc := 1016) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 (vLo L (kvSlot L i (1 + 2 * tr)))
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl10 hpre i tr base) hat
      (next_set_mk (show t.pc = 1016 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl11 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 11, i, tr, base⟩ ⟨.elM 6, i, tr, base⟩ 1019
      [(rSh11, b32 256)]
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl11 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 11, i, tr, base⟩ := by
  have hc := code_at (pc := 1018) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 256
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl11 hpre i tr base) hat
      (next_set_mk (show t.pc = 1018 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl12 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 12, i, tr, base⟩ ⟨.shfl 13, i, tr, base⟩ 1062
      [(rSh12, b32 192)]
      ([1062]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl12 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 12, i, tr, base⟩ := by
  have hc := code_at (pc := 1061) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 192
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl12 hpre i tr base) hat
      (next_set_mk (show t.pc = 1061 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl13 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 13, i, tr, base⟩ ⟨.elM 7, i, tr, base⟩ 1064
      [(rSh13, b32 384)]
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl13 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 13, i, tr, base⟩ := by
  have hc := code_at (pc := 1063) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 384
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl13 hpre i tr base) hat
      (next_set_mk (show t.pc = 1063 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_elC0_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 0, i, tr, base⟩ ⟨.commit 0, i, tr, base⟩ 666
      [predW 106 true, (882, .bits 32 (BitVec.ofNat 64 ld))]
      ([666, 667, 668]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_elC0_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 0, i, tr, base⟩ ⟨.qWait 1, i, tr, base⟩ 666
      [predW 106 false, (882, .bits 32 (BitVec.ofNat 64 ld))]
      ([666, 667]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_elC0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elC 0, i, tr, base⟩ := by
  have hc := code_at (pc := 665) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC0_lead hpre i tr base ld) hat
      (elect_mk (dst := (some 882)) (show t.pc = 665 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC0_skip hpre i tr base ld) hat
      (elect_mk (dst := (some 882)) (show t.pc = 665 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elC1_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 1, i, tr, base⟩ ⟨.commit 1, i, tr, base⟩ 729
      [predW 108 true, (887, .bits 32 (BitVec.ofNat 64 ld))]
      ([729, 730, 731]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_elC1_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 1, i, tr, base⟩ ⟨.elC 2, i, tr, base⟩ 729
      [predW 108 false, (887, .bits 32 (BitVec.ofNat 64 ld))]
      ([729, 730]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_elC1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elC 1, i, tr, base⟩ := by
  have hc := code_at (pc := 728) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC1_lead hpre i tr base ld) hat
      (elect_mk (dst := (some 887)) (show t.pc = 728 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC1_skip hpre i tr base ld) hat
      (elect_mk (dst := (some 887)) (show t.pc = 728 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elC3_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 3, i, tr, base⟩ ⟨.commit 3, i, tr, base⟩ 872
      [predW 115 true, (915, .bits 32 (BitVec.ofNat 64 ld))]
      ([872, 873, 874]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_elC3_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 3, i, tr, base⟩ ⟨.pWait 1, i, tr, base⟩ 872
      [predW 115 false, (915, .bits 32 (BitVec.ofNat 64 ld))]
      ([872, 873]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_elC3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elC 3, i, tr, base⟩ := by
  have hc := code_at (pc := 871) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC3_lead hpre i tr base ld) hat
      (elect_mk (dst := (some 915)) (show t.pc = 871 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC3_skip hpre i tr base ld) hat
      (elect_mk (dst := (some 915)) (show t.pc = 871 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elC4_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 4, i, tr, base⟩ ⟨.commit 4, i, tr, base⟩ 917
      [predW 117 true, (921, .bits 32 (BitVec.ofNat 64 ld))]
      ([917, 918]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_elC4_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 4, i, tr, base⟩ ⟨.elM 5, i, tr, base⟩ 917
      [predW 117 false, (921, .bits 32 (BitVec.ofNat 64 ld))]
      ([917, 918, 920]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_elC4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elC 4, i, tr, base⟩ := by
  have hc := code_at (pc := 916) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC4_lead hpre i tr base ld) hat
      (elect_mk (dst := (some 921)) (show t.pc = 916 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC4_skip hpre i tr base ld) hat
      (elect_mk (dst := (some 921)) (show t.pc = 916 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elC5_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 5, i, tr, base⟩ ⟨.commit 5, i, tr, base⟩ 974
      [predW 119 true, (925, .bits 32 (BitVec.ofNat 64 ld))]
      ([974, 975, 976]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_elC5_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 5, i, tr, base⟩ ⟨.elC 6, i, tr, base⟩ 974
      [predW 119 false, (925, .bits 32 (BitVec.ofNat 64 ld))]
      ([974, 975]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_elC5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elC 5, i, tr, base⟩ := by
  have hc := code_at (pc := 973) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC5_lead hpre i tr base ld) hat
      (elect_mk (dst := (some 925)) (show t.pc = 973 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC5_skip hpre i tr base ld) hat
      (elect_mk (dst := (some 925)) (show t.pc = 973 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elC7_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 7, i, tr, base⟩ ⟨.commit 7, i, tr, base⟩ 993
      [predW 125 true, (929, .bits 32 (BitVec.ofNat 64 ld))]
      ([993, 994]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_elC7_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 7, i, tr, base⟩ ⟨.elC 8, i, tr, base⟩ 993
      [predW 125 false, (929, .bits 32 (BitVec.ofNat 64 ld))]
      ([993, 994]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_elC7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elC 7, i, tr, base⟩ := by
  have hc := code_at (pc := 992) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC7_lead hpre i tr base ld) hat
      (elect_mk (dst := (some 929)) (show t.pc = 992 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC7_skip hpre i tr base ld) hat
      (elect_mk (dst := (some 929)) (show t.pc = 992 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elC8_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 8, i, tr, base⟩ ⟨.commit 8, i, tr, base⟩ 997
      [predW 127 true, (930, .bits 32 (BitVec.ofNat 64 ld))]
      ([997, 998]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_elC8_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 8, i, tr, base⟩ ⟨.kvWait 3, i, tr, base⟩ 997
      [predW 127 false, (930, .bits 32 (BitVec.ofNat 64 ld))]
      ([997, 998, 1000, 1001, 1002]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_elC8 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elC 8, i, tr, base⟩ := by
  have hc := code_at (pc := 996) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC8_lead hpre i tr base ld) hat
      (elect_mk (dst := (some 930)) (show t.pc = 996 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC8_skip hpre i tr base ld) hat
      (elect_mk (dst := (some 930)) (show t.pc = 996 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elC9_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 9, i, tr, base⟩ ⟨.commit 9, i, tr, base⟩ 1053
      [predW 129 true, (944, .bits 32 (BitVec.ofNat 64 ld))]
      ([1053, 1054, 1055]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_elC9_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 9, i, tr, base⟩ ⟨.pWait 3, i, tr, base⟩ 1053
      [predW 129 false, (944, .bits 32 (BitVec.ofNat 64 ld))]
      ([1053, 1054]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_elC9 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elC 9, i, tr, base⟩ := by
  have hc := code_at (pc := 1052) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC9_lead hpre i tr base ld) hat
      (elect_mk (dst := (some 944)) (show t.pc = 1052 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC9_skip hpre i tr base ld) hat
      (elect_mk (dst := (some 944)) (show t.pc = 1052 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elC10_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 10, i, tr, base⟩ ⟨.commit 10, i, tr, base⟩ 1098
      [predW 131 true, (952, .bits 32 (BitVec.ofNat 64 ld))]
      ([1098, 1099, 1100]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_elC10_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 10, i, tr, base⟩ ⟨.elC 11, i, tr, base⟩ 1098
      [predW 131 false, (952, .bits 32 (BitVec.ofNat 64 ld))]
      ([1098, 1099]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_elC10 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elC 10, i, tr, base⟩ := by
  have hc := code_at (pc := 1097) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC10_lead hpre i tr base ld) hat
      (elect_mk (dst := (some 952)) (show t.pc = 1097 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC10_skip hpre i tr base ld) hat
      (elect_mk (dst := (some 952)) (show t.pc = 1097 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_commit0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.commit 0, i, tr, base⟩ ⟨.qWait 1, i, tr, base⟩ 670
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_commit0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.commit 0, i, tr, base⟩ := by
  have hc := code_at (pc := 669) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_commit0 hpre i tr base) hat
    (next_mk (show t.pc = 669 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_commit1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.commit 1, i, tr, base⟩ ⟨.elC 2, i, tr, base⟩ 733
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_commit1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.commit 1, i, tr, base⟩ := by
  have hc := code_at (pc := 732) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_commit1 hpre i tr base) hat
    (next_mk (show t.pc = 732 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_commit3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.commit 3, i, tr, base⟩ ⟨.pWait 1, i, tr, base⟩ 876
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_commit3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.commit 3, i, tr, base⟩ := by
  have hc := code_at (pc := 875) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_commit3 hpre i tr base) hat
    (next_mk (show t.pc = 875 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_commit4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.commit 4, i, tr, base⟩ ⟨.elM 5, i, tr, base⟩ 920
      []
      ([920]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_commit4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.commit 4, i, tr, base⟩ := by
  have hc := code_at (pc := 919) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_commit4 hpre i tr base) hat
    (next_mk (show t.pc = 919 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_commit5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.commit 5, i, tr, base⟩ ⟨.elC 6, i, tr, base⟩ 978
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_commit5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.commit 5, i, tr, base⟩ := by
  have hc := code_at (pc := 977) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_commit5 hpre i tr base) hat
    (next_mk (show t.pc = 977 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_commit7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.commit 7, i, tr, base⟩ ⟨.elC 8, i, tr, base⟩ 996
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_commit7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.commit 7, i, tr, base⟩ := by
  have hc := code_at (pc := 995) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_commit7 hpre i tr base) hat
    (next_mk (show t.pc = 995 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_commit8 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.commit 8, i, tr, base⟩ ⟨.kvWait 3, i, tr, base⟩ 1000
      []
      ([1000, 1001, 1002]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_commit8 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.commit 8, i, tr, base⟩ := by
  have hc := code_at (pc := 999) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_commit8 hpre i tr base) hat
    (next_mk (show t.pc = 999 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_commit9 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.commit 9, i, tr, base⟩ ⟨.pWait 3, i, tr, base⟩ 1057
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_commit9 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.commit 9, i, tr, base⟩ := by
  have hc := code_at (pc := 1056) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_commit9 hpre i tr base) hat
    (next_mk (show t.pc = 1056 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_commit10 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.commit 10, i, tr, base⟩ ⟨.elC 11, i, tr, base⟩ 1102
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_commit10 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.commit 10, i, tr, base⟩ := by
  have hc := code_at (pc := 1101) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_commit10 hpre i tr base) hat
    (next_mk (show t.pc = 1101 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_relinquish (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.relinquish, i, tr, base⟩ ⟨.bar1, i, tr, base⟩ 1117
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_relinquish (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.relinquish, i, tr, base⟩ := by
  have hc := code_at (pc := 1116) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_relinquish hpre i tr base) hat
    (next_mk (show t.pc = 1116 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_arrivePeer (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.arrivePeer, i, tr, base⟩ ⟨.waitDealloc, i, tr, base⟩ 1122
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_arrivePeer (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.arrivePeer, i, tr, base⟩ := by
  have hc := code_at (pc := 1121) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_arrive hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_arrivePeer hpre i tr base) hat
    (next_mk (show t.pc = 1121 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_bar0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.bar0, i, tr, base⟩ ⟨.ldBase, i, tr, base⟩ 545
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_bar0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.bar0, i, tr, base⟩ := by
  have hc := code_at (pc := 544) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_bar0 hpre i tr base) hat
    (next_mk (show t.pc = 544 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩



/-! ### Head and end sites -/

theorem step_exit (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.exit, i, tr, base⟩ := by
  have hc := code_at (pc := 4896) (by decide)
  simp only [reduceMCode] at hc
  exact stepAt_exit hc (by simp) (fun _ _ => rfl)

private theorem fires_ldBase {A : List Assumption} {t u : TState} {e : Event} {pc : Nat}
    (hf : Fires pc (eventTmpl A L g t (lkCode mlook 545).op) e (some u)) :
    ∃ a bs, e.kind = .rd a bs ∧ u = afterLoad t [379] bs := by
  simp only [reduceMCode, eventTmpl] at hf
  rw [memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
  simp only [loadTmpl] at hf
  split at hf
  · simp [Fires] at hf
  · obtain ⟨bs, -, rfl, hu⟩ := hf
    exact ⟨_, bs, rfl, Option.some.inj hu⟩

private theorem run_ldBase (hpre : Pre P L mem0) (i tr : Nat) (base v : Value) :
    Runs mlook L g ⟨.ldBase, i, tr, base⟩ ⟨.shflQ, i, tr, v⟩ 546 [(379, v)]
      [546, 547, 548, 549] := by
  obtain ⟨hsb, hal⟩ := shb hpre
  intro t hat
  obtain ⟨hpc, hs, ha, hflt, hB, hR⟩ := hat
  unfold_tbl hR
  mma_land []

theorem step_ldBase (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.ldBase, i, tr, base⟩ := by
  have hc := code_at (pc := 545) (by decide)
  refine stepAt_of_post hc (by simp only [reduceMCode]; rfl)
    (fun _ _ => by simp only [reduceMCode]; rfl) ?_
  intro t e u hat hi hf
  obtain ⟨a, bs, he, rfl⟩ := fires_ldBase hf
  cases hrb : rebuild 3 bs with
  | error f =>
    exact Step.Post.fault (f := f) (by simp [next, he, hrb]) (by simp [afterLoad, hrb])
  | ok v =>
    refine post_runs mlook_ok (d' := ⟨.shflQ, i, tr, v⟩) ?_ (by decide)
      ⟨⟨hi.1.t, nofun, trivial⟩, nofun⟩ (run_ldBase hpre i tr base v) hat ?_
    · simp [next, he, hrb]
    · obtain ⟨pc, regs, cf, sub, acc, f⟩ := t
      obtain ⟨hpc, hs, ha, hflt, -⟩ := hat
      simp only at hpc hs ha hflt
      subst hpc hs ha hflt
      simp only [afterLoad, hrb, setRegs, List.nil_append, List.length_singleton, Nat.zero_add,
        Nat.lt_irrefl, ↓reduceIte, setReg, Site.pc, Site.sub, TState.mk.injEq, true_and, and_true]
      try and_intros
      all_goals first
        | rfl
        | (funext k; by_cases hk : k = 379 <;> simp [toRegsOver, Function.update, hk])

private theorem fires_alloc {A : List Assumption} {t u : TState} {e : Event} {pc : Nat}
    (hs : t.sub = 0) (hf : Fires pc (eventTmpl A L g t (lkCode mlook 543).op) e (some u)) :
    u = if laneOf L g = 0 then { t with sub := 1 } else PTX.next t := by
  simp only [reduceMCode, eventTmpl, tcTmpl, hs] at hf
  refine EventFrame.callbackFrame_fires
    (P := fun x => x = if laneOf L g = 0 then { t with sub := 1 } else PTX.next t) ?_ hf
  repeat' first
    | rfl
    | apply EventFrame.ofExec_frame
    | (apply EventFrame.allOk_bind; intro v)
    | (dsimp only; done)
    | split

private theorem fires_allocW {A : List Assumption} {t u : TState} {e : Event} {pc : Nat}
    (hs : t.sub = 1) (hf : Fires pc (eventTmpl A L g t (lkCode mlook 543).op) e (some u)) :
    u = { t with pc := t.pc + 1, sub := 0 } := by
  simp only [reduceMCode, eventTmpl, tcTmpl, hs] at hf
  refine EventFrame.callbackFrame_fires
    (P := fun x => x = { t with pc := t.pc + 1, sub := 0 }) ?_ hf
  repeat' first
    | rfl
    | apply EventFrame.ofExec_frame
    | (apply EventFrame.allOk_bind; intro v)
    | (dsimp only; done)
    | split

theorem step_alloc (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.alloc, i, tr, base⟩ := by
  have hc := code_at (pc := 543) (by decide)
  refine stepAt_of_post hc (by simp only [reduceMCode]; rfl)
    (fun _ _ => by simp only [reduceMCode]; rfl) ?_
  intro t e u hat hi hf
  rw [fires_alloc hat.2.1 hf]
  obtain ⟨hpc, hs, ha, hflt, hB, hR⟩ := hat
  by_cases hl : laneOf L g = 0
  · simp only [hl, ↓reduceIte]
    refine Step.Post.here (C := machine L g) (d' := ⟨.allocWrite, i, tr, base⟩)
      (by simp [next, hl]) ⟨hpc, rfl, ha, hflt, base_frame hB (fun _ _ => rfl), ?_⟩ ⟨⟨hi.1.t,
          nofun, trivial⟩, nofun⟩
    exact hR
  · simp only [hl, ↓reduceIte]
    refine post_runs mlook_ok (d' := ⟨.bar0, i, tr, base⟩) (pcs := []) (by simp [next, hl])
      (by decide) ⟨⟨hi.1.t, nofun, trivial⟩, nofun⟩ ?_ ⟨hpc, hs, ha, hflt, hB, hR⟩
      (next_mk (show t.pc = 543 from hpc) hflt)
    intro t hat
    mma_open
    mma_land []

theorem step_allocWrite (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.allocWrite, i, tr, base⟩ := by
  have hc := code_at (pc := 543) (by decide)
  refine stepAt_of_post hc (by simp only [reduceMCode]; rfl)
    (fun _ _ => by simp only [reduceMCode]; rfl) ?_
  intro t e u hat hi hf
  rw [fires_allocW hat.2.1 hf]
  obtain ⟨hpc, hs, ha, hflt, hB, hR⟩ := hat
  refine Step.Post.here (C := machine L g) (d' := ⟨.bar0, i, tr, base⟩)
    (by simp [next]) ⟨by simp only [hpc]; rfl, rfl, ha, hflt, base_frame hB (fun _ _ => rfl), ?_⟩
    ⟨⟨hi.1.t, nofun, trivial⟩, nofun⟩
  simp only [regTbl, RegsHold] at hR ⊢
  exact ⟨hR.1, trivial⟩

private theorem run_dealloc (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.dealloc, i, tr, base⟩ ⟨.exit, i, tr, base⟩ 1127 []
      [1127, 1128, 1203, 1204, 3750, 3751, 3752] := by
  mma_run [truncBits, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false]

theorem step_dealloc (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.dealloc, i, tr, base⟩ := by
  have hc := code_at (pc := 1126) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_dealloc i tr base) hat
    (next_mk (show t.pc = 1126 from hat.1) hat.2.2.2.1)
  · simp [next]
  · decide
  · exact ⟨⟨hi.1.t, nofun, trivial⟩, nofun⟩


/-! ### The hand-off pointer (`mapa`) -/

private theorem rank_eq (hpre : Pre P L mem0) : rankOf L g = ctaOf L g % 2 := by
  simp only [rankOf, Launch.oneDim_rankOfCta hpre.oneDimLaunch.1, hpre.cluster]

private theorem peer_ok (hpre : Pre P L mem0) (hg : g < L.threads) :
    L.peerCta (g / L.block) (1 - ctaOf L g % 2) = some (peer L g) := by
  have hcl := hpre.cluster
  have hgr := hpre.grid
  have h1 := hpre.oneDimLaunch.1
  have hcta : g / L.block < L.grid := cta_lt hg
  simp only [Launch.peerCta, Launch.oneDim_clusterOfCta h1, Launch.oneDim_clusterStart h1,
    Launch.oneDim_clusterSizeOf h1, hcl, peer, clusterOf, ctaOf, rank]
  have hX : g / L.block / 2 * 2 + (1 - g / L.block % 2) < L.grid := by
    rw [hgr]; rw [hgr] at hcta; omega
  have hlt : 1 - g / L.block % 2 < 2 := by omega
  simp [hcta, hlt, hX]

private theorem mapa_step (hpre : Pre P L mem0) (hg : g < L.threads) {s : TState}
    {X : BitVec 64} (hf : s.fault = none)
    (h956 : s.regs 956 = some (b32 (L.sharedBase + 320))) (h957 : s.regs 957 = some (.bits 32 X))
    (hX : (truncBits 32 X).toNat = 1 - ctaOf L g % 2) :
    execInstr [] L g ⟨none, .addr (.mapa false 32 958 (.reg 956) (.reg 957))⟩ s =
      some (PTX.next (setReg s 958 (peerPtr L g))) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  apply execInstr_unguarded hf rfl
  rw [PTX.V5.Core.execLocalA_nil, execLocal_mapa_cluster (n := L.sharedBase + 320)
    (peer := peer L g) h956 (by omega) hg (cta_lt hg)
    (rb := truncBits 32 X) (by simp [readBits, readReg, h957, bind, Except.bind, pure,
      Except.pure]) (by rw [hX]; exact peer_ok hpre hg)]
  rfl

private theorem run_bar1 (hpre : Pre P L mem0) (hg : g < L.threads) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.bar1, i, tr, base⟩ ⟨.arrivePeer, i, tr, base⟩ 1118 []
      [1118, 1119, 1120] := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hrk := rank_eq (g := g) hpre
  have hr2 : ctaOf L g % 2 < 2 := Nat.mod_lt _ (by decide)
  intro t hat
  mma_open
  simp only [reduceMPath, Int.ofNat_eq_natCast, Nat.cast_ofNat]
  apply Exists.intro; constructor
  · pcc_unroll_step [hR, hB.rank, hB.bar320, Prologue.sb, hrk]
    have hX : (truncBits 32 (truncBits 32 (BitVec.ofNat 64 (ctaOf L g % 2)) ^^^
        truncBits 32 (BitVec.ofInt 64 ((1 : Nat) : Int)))).toNat = 1 - ctaOf L g % 2 := by
      simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_xor, BitVec.toNat_ofInt,
        Nat.cast_one, Int.reduceMod, Int.reduceToNat, Nat.reducePow, Nat.reduceMod]
      simp (disch := omega) only [Nat.cast_ofNat, Int.reduceMod, Int.reduceToNat, Nat.reduceMod,
        Nat.mod_eq_of_lt, xor_one]
    apply PTX.V5.Cert.execPath_step rfl (mapa_step hpre hg rfl
      (by simp [toRegsOver, hB.bar320, Prologue.sb]) (by simp [toRegsOver]) hX)
    simp only [PTX.V5.Cert.setReg_mk_toRegsOver, PTX.V5.Cert.next_mk]
    mma_steps [hR, hB.smem, Prologue.sb]
  · refine atD_over hB ?_ (by first | (dsimp only; decide +kernel) | rfl)
      (by first | (rw [hs]; rfl) | rw [hs]) (by first | rfl | exact ha) ?_
    · simp only [List.map_cons, List.map_nil, PTX.V5.Tactics.reduceInsReg]; decide
    unfold_goal
    simp only [PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Tactics.reduceInsReg, hR, and_true,
      true_and]
    try and_intros
    all_goals reg_close []

theorem step_bar1 (hpre : Pre P L mem0) (hg : g < L.threads) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.bar1, i, tr, base⟩ := by
  have hc := code_at (pc := 1117) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_bar1 hpre hg i tr base) hat
    (next_mk (show t.pc = 1117 from hat.1) hat.2.2.2.1)
  · simp [next]
  · decide
  · exact ⟨⟨hi.1.t, nofun, trivial⟩, nofun⟩

/-! ### The hand-off poll -/

private theorem run_waitDealloc_ok (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.waitDealloc, i, tr, base⟩ ⟨.dealloc, i, tr, base⟩ 1123
      [predW 5467 true] [1123, 1125] := by
  mma_run []

private theorem run_waitDealloc_fail (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.waitDealloc, i, tr, base⟩ ⟨.waitDealloc, i, tr, base⟩ 1123
      [predW 5467 false] [1123, 1124] := by
  mma_run []

private theorem readBits_none {t : TState} {r : Nat} {v : Value} (h : t.regs r = some v)
    (hb : bitsOf v = none) : ∃ f, readBits L g t 32 (.reg r) = .error f := by
  cases v with
  | bits w x => simp [bitsOf] at hb
  | ptr w gen tg off =>
    exact ⟨_, by simp [readBits, readReg, h, bind, Except.bind, pure, Except.pure]; rfl⟩
  | _ =>
    simp only [bitsOf, Option.map_eq_none_iff] at hb
    exact ⟨_, by simp [readBits, readReg, h, hb, bind, Except.bind, pure, Except.pure]; rfl⟩

theorem step_waitDealloc (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.waitDealloc, i, tr, base⟩ := by
  have hc := code_at (pc := 1122) (by decide)
  simp only [reduceMCode] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  have hu := next_set_mk (r := 5467) (v := .pred ok) (show t.pc = 1122 from hat.1) hat.2.2.2.1
  cases ok
  · refine post_runs mlook_ok ?_ ?_ hi (run_waitDealloc_fail i tr base) hat hu
    · simp [next, he]
    · decide
  · by_cases hb : (bitsOf base).isSome = true
    · refine post_runs mlook_ok (d' := ⟨.dealloc, i, tr, base⟩) ?_ ?_
        ⟨⟨hi.1.t, nofun, trivial⟩, fun _ => hb⟩
        (run_waitDealloc_ok i tr base) hat hu
      · simp [next, he, hb]
      · decide
    · refine Step.Post.dead (by simp [next, he, hb]) ?_
      rw [hu]
      obtain ⟨t', hx, hat'⟩ := run_waitDealloc_ok (L := L) (g := g) i tr base t hat
      have hgp : goodPath mlook [1123, 1125] = true := by decide
      have hr := runPath_generic (goodPath_table mlook_ok hgp)
        (by rw [goodPath_exec hgp]; exact hx)
      obtain ⟨hpc, -, -, hflt, -, hR⟩ := hat'
      simp only [regTbl, RegsHold] at hR
      obtain ⟨f, hrf⟩ := readBits_none (L := L) (g := g) hR.1
        (by simpa [Option.isSome_iff_ne_none] using hb)
      refine ⟨t', f, run_rtg hr, ?_⟩
      have hc' := code_at (pc := 1126) (by decide)
      simp only [reduceMCode] at hc'
      have hbl : L.block % 32 = 0 := by rw [hpre.block]
      simp [out, hflt, show t'.pc = 1126 from hpc, hc', guardHolds, eventTmpl, tcTmpl, hbl, hrf,
        ofExec, bind, Except.bind, pure, Except.pure, Op.isLocal]


end Steps

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Mma
