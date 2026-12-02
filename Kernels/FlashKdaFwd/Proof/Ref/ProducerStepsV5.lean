-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.Thread_Code
import Kernels.FlashKdaFwd.Proof.Ref.ReplaySegmentV5
import Kernels.FlashKdaFwd.Proof.Ref.TransitionEquationsV5
import Kernels.FlashKdaFwd.Proof.Ref.InstructionLookup
import Kernels.FlashKdaFwd.Proof.Cert.Shard0
import Kernels.FlashKdaFwd.Proof.Cert.Shard1
import Kernels.FlashKdaFwd.Proof.Cert.Shard2
import Kernels.FlashKdaFwd.Proof.Cert.Shard3
import Kernels.FlashKdaFwd.Proof.Cert.Shard4
import Kernels.FlashKdaFwd.Proof.Cert.Shard5
import Kernels.FlashKdaFwd.Proof.Cert.Shard6
import Kernels.FlashKdaFwd.Proof.Cert.Shard7
import Tactics.KernelRfl

public section

/-! # Producer event step obligations -/

section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
-- The sites at the end of a loop body have long segments with several branches.
set_option maxRecDepth 100000

variable {L : Launch} {g : Nat} {d0 : D} (w : Nat → BitVec 64) (p : Nat → Bool)
  (x : Nat → Value)

theorem stepAt_tensorCopy_35 : (codeFrom L g d0).StepAt ⟨.tensorCopy 35, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_35]

theorem stepAt_tensorCopy_36 : (codeFrom L g d0).StepAt ⟨.tensorCopy 36, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_36]

theorem stepAt_tensorCopy_37 : (codeFrom L g d0).StepAt ⟨.tensorCopy 37, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_37]

theorem stepAt_tensorCopy_38 : (codeFrom L g d0).StepAt ⟨.tensorCopy 38, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_38]

theorem stepAt_tensorCopy_39 : (codeFrom L g d0).StepAt ⟨.tensorCopy 39, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_39]

theorem stepAt_tensorCopy_40 : (codeFrom L g d0).StepAt ⟨.tensorCopy 40, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_40]

theorem stepAt_tensorCopy_41 : (codeFrom L g d0).StepAt ⟨.tensorCopy 41, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_41]

theorem stepAt_tensorCopy_42 : (codeFrom L g d0).StepAt ⟨.tensorCopy 42, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_42]

theorem stepAt_tensorCopy_43 : (codeFrom L g d0).StepAt ⟨.tensorCopy 43, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_43]

theorem stepAt_tensorCopy_44 : (codeFrom L g d0).StepAt ⟨.tensorCopy 44, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_44]

theorem stepAt_tensorCopy_45 : (codeFrom L g d0).StepAt ⟨.tensorCopy 45, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_45]

theorem stepAt_tensorCopy_46 : (codeFrom L g d0).StepAt ⟨.tensorCopy 46, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_46]

theorem stepAt_tensorCopy_47 : (codeFrom L g d0).StepAt ⟨.tensorCopy 47, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_47]

theorem stepAt_tensorCopy_48 : (codeFrom L g d0).StepAt ⟨.tensorCopy 48, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_48]

theorem stepAt_tensorCopy_49 : (codeFrom L g d0).StepAt ⟨.tensorCopy 49, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_49]

theorem stepAt_tensorCopy_50 : (codeFrom L g d0).StepAt ⟨.tensorCopy 50, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_50]

theorem stepAt_tensorCopy_51 : (codeFrom L g d0).StepAt ⟨.tensorCopy 51, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_51]

theorem stepAt_tensorCopy_52 : (codeFrom L g d0).StepAt ⟨.tensorCopy 52, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_52]

theorem stepAt_tensorCopy_53 : (codeFrom L g d0).StepAt ⟨.tensorCopy 53, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_53]

theorem stepAt_tensorCopy_54 : (codeFrom L g d0).StepAt ⟨.tensorCopy 54, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_54]

theorem stepAt_tensorCopy_55 : (codeFrom L g d0).StepAt ⟨.tensorCopy 55, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_55]

theorem stepAt_tensorCopy_56 : (codeFrom L g d0).StepAt ⟨.tensorCopy 56, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_56]

theorem stepAt_tensorCopy_57 : (codeFrom L g d0).StepAt ⟨.tensorCopy 57, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_57]

theorem stepAt_tensorCopy_58 : (codeFrom L g d0).StepAt ⟨.tensorCopy 58, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_58]

theorem stepAt_tensorCopy_59 : (codeFrom L g d0).StepAt ⟨.tensorCopy 59, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_59]

theorem stepAt_tensorCopy_60 : (codeFrom L g d0).StepAt ⟨.tensorCopy 60, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_60]

theorem stepAt_tensorCopy_61 : (codeFrom L g d0).StepAt ⟨.tensorCopy 61, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_61]

theorem stepAt_tensorCopy_62 : (codeFrom L g d0).StepAt ⟨.tensorCopy 62, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_62]

theorem stepAt_tensorCopy_63 : (codeFrom L g d0).StepAt ⟨.tensorCopy 63, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_63]

theorem stepAt_tensorCopy_64 : (codeFrom L g d0).StepAt ⟨.tensorCopy 64, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_64]

theorem stepAt_tensorCopy_65 : (codeFrom L g d0).StepAt ⟨.tensorCopy 65, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_65]

theorem stepAt_tensorCopy_66 : (codeFrom L g d0).StepAt ⟨.tensorCopy 66, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_66]

theorem stepAt_tensorCopy_67 : (codeFrom L g d0).StepAt ⟨.tensorCopy 67, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_67]

theorem stepAt_tensorCopy_68 : (codeFrom L g d0).StepAt ⟨.tensorCopy 68, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_68]

theorem stepAt_tensorCopy_69 : (codeFrom L g d0).StepAt ⟨.tensorCopy 69, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_69]

theorem stepAt_tensorCopy_70 : (codeFrom L g d0).StepAt ⟨.tensorCopy 70, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_70]

theorem stepAt_tensorCopy_71 : (codeFrom L g d0).StepAt ⟨.tensorCopy 71, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_71]

theorem stepAt_tensorCopy_72 : (codeFrom L g d0).StepAt ⟨.tensorCopy 72, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_72]

theorem stepAt_tensorCopy_73 : (codeFrom L g d0).StepAt ⟨.tensorCopy 73, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_73]

theorem stepAt_tensorCopy_74 : (codeFrom L g d0).StepAt ⟨.tensorCopy 74, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_74]

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end

section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
-- The sites at the end of a loop body have long segments with several branches.
set_option maxRecDepth 100000

variable {L : Launch} {g : Nat} {d0 : D} (w : Nat → BitVec 64) (p : Nat → Bool)
  (x : Nat → Value)

theorem stepAt_tensorCopy_75 : (codeFrom L g d0).StepAt ⟨.tensorCopy 75, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_75]

theorem stepAt_tensorCopy_76 : (codeFrom L g d0).StepAt ⟨.tensorCopy 76, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_76]

theorem stepAt_tensorCopy_77 : (codeFrom L g d0).StepAt ⟨.tensorCopy 77, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_77]

theorem stepAt_tensorCopy_78 : (codeFrom L g d0).StepAt ⟨.tensorCopy 78, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_78]

theorem stepAt_tensorCopy_79 : (codeFrom L g d0).StepAt ⟨.tensorCopy 79, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_79]

theorem stepAt_tensorCopy_80 : (codeFrom L g d0).StepAt ⟨.tensorCopy 80, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_80]

theorem stepAt_tensorCopy_81 : (codeFrom L g d0).StepAt ⟨.tensorCopy 81, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_81]

theorem stepAt_tensorCopy_82 : (codeFrom L g d0).StepAt ⟨.tensorCopy 82, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_82]

theorem stepAt_tensorCopy_83 : (codeFrom L g d0).StepAt ⟨.tensorCopy 83, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_83]

theorem stepAt_tensorCopy_84 : (codeFrom L g d0).StepAt ⟨.tensorCopy 84, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_84]

private theorem local_tensorCopy_85_seg1a (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.tensorCopy 85).pc + 1)
      (factsAt (Site.tensorCopy 85).pc ⟨.tensorCopy 85, w, p, x⟩) 1643
      (factsAt 1643 ⟨.tensorCopy 85,
        setW [(795, addi (w 2105) 1)] w,
        setP [(38, scmpi .eq .b (addi (w 2105) 1) 3)] p, x⟩) := by
  lseg

private theorem local_tensorCopy_85_seg1b (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) :
    ∃ n, Seg kernel Assumptions.all L g n 1643
      (factsAt 1643 ⟨.tensorCopy 85, w, p, x⟩) 1645
      (factsAt 1645 ⟨.tensorCopy 85,
        setW [(323, sel (p 38) (i32 0) (w 795)),
          (796, sel (p 38) (i32 1) (i32 0))] w, p, x⟩) := by
  lseg

private theorem local_tensorCopy_85_seg2 (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) :
    Local (codeFrom L g d0) 1645
      (factsAt 1645 ⟨.tensorCopy 85,
        setW [(323, sel (scmpi .eq .b (addi (w 2105) 1) 3) (i32 0) (addi (w 2105) 1)),
          (796, sel (scmpi .eq .b (addi (w 2105) 1) 3) (i32 1) (i32 0))] w, p, x⟩)
      (some (some (after_tensorCopy_85 L g ⟨.tensorCopy 85, w, p, x⟩))) := by
  unfold after_tensorCopy_85
  dsimp only
  lsite

theorem stepAt_tensorCopy_85 : (codeFrom L g d0).StepAt ⟨.tensorCopy 85, w, p, x⟩ := by
  ev_issue (some (some (after_tensorCopy_85 L g ⟨.tensorCopy 85, w, p, x⟩)))
    (Local.cut (local_tensorCopy_85_seg1a w p x)
      (Local.cut (local_tensorCopy_85_seg1b _ _ x) (local_tensorCopy_85_seg2 w p x)))
    trans [next_tensorCopy_85]

private theorem local_mbarWait_2_f (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value) :
    Local (codeFrom L g d0) ((Site.mbarWait 2).pc + 1)
      ((3427, Value.pred false) :: factsAt (Site.mbarWait 2).pc ⟨.mbarWait 2, w, p, x⟩)
      (some (some (after_mbarWait_2 L g ⟨.mbarWait 2, w, p, x⟩ false))) := by
  simp only [after_mbarWait_2, Bool.false_eq_true, ↓reduceIte]
  lsite

private theorem local_mbarWait_2_t_f (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h88 : p 88 = false) :
    Local (codeFrom L g d0) ((Site.mbarWait 2).pc + 1)
      ((3427, Value.pred true) :: factsAt (Site.mbarWait 2).pc ⟨.mbarWait 2, w, p, x⟩)
      (some (some (after_mbarWait_2 L g ⟨.mbarWait 2, w, p, x⟩ true))) := by
  simp only [after_mbarWait_2, h88, Bool.false_eq_true, ↓reduceIte]
  lsite

private theorem local_mbarWait_2_t_t_f (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h88 : p 88 = true) (h37 : p 37 = false) :
    Local (codeFrom L g d0) ((Site.mbarWait 2).pc + 1)
      ((3427, Value.pred true) :: factsAt (Site.mbarWait 2).pc ⟨.mbarWait 2, w, p, x⟩)
      (some (some (after_mbarWait_2 L g ⟨.mbarWait 2, w, p, x⟩ true))) := by
  simp only [after_mbarWait_2, h88, h37, Bool.false_eq_true, ↓reduceIte]
  lsite

private theorem local_mbarWait_2_t_t_t_f (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h88 : p 88 = true) (h37 : p 37 = true) (h2 : p 2 = false) :
    Local (codeFrom L g d0) ((Site.mbarWait 2).pc + 1)
      ((3427, Value.pred true) :: factsAt (Site.mbarWait 2).pc ⟨.mbarWait 2, w, p, x⟩)
      (some (some (after_mbarWait_2 L g ⟨.mbarWait 2, w, p, x⟩ true))) := by
  simp only [after_mbarWait_2, h88, h37, h2, Bool.false_eq_true, ↓reduceIte]
  lsite

private theorem local_mbarWait_2_t_t_t_t_seg1a (w : Nat → BitVec 64) (p : Nat → Bool)
    (x : Nat → Value) (h88 : p 88 = true) (h37 : p 37 = true) (h2 : p 2 = true) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.mbarWait 2).pc + 1)
      ((3427, Value.pred true) :: factsAt (Site.mbarWait 2).pc ⟨.mbarWait 2, w, p, x⟩) 1663
      (factsAt 1663 ⟨.mbarWait 2, w, p, x⟩) := by
  lseg

private theorem local_mbarWait_2_t_t_t_t_seg1b (w : Nat → BitVec 64) (p : Nat → Bool)
    (x : Nat → Value) :
    ∃ n, Seg kernel Assumptions.all L g n 1663
      (factsAt 1663 ⟨.mbarWait 2, w, p, x⟩) 1670
      (factsAt 1670 ⟨.mbarWait 2,
        setW [(841, addi (add32 (w 322) (w 2103)) 1),
          (806, addi (add32 (shl (w 2103) 4) (low32 (w 2248))) 16),
          (913, shl (w 323) 3)] w, p, x⟩) := by
  lseg

private theorem local_mbarWait_2_t_t_t_t_seg2 (w : Nat → BitVec 64) (p : Nat → Bool)
    (x : Nat → Value) (h88 : p 88 = true) (h37 : p 37 = true) (h2 : p 2 = true) :
    Local (codeFrom L g d0) 1670
      (factsAt 1670 ⟨.mbarWait 2,
        setW [(841, addi (add32 (w 322) (w 2103)) 1),
          (806, addi (add32 (shl (w 2103) 4) (low32 (w 2248))) 16),
          (913, shl (w 323) 3)] w, p, x⟩)
      (some (some (after_mbarWait_2 L g ⟨.mbarWait 2, w, p, x⟩ true))) := by
  simp only [after_mbarWait_2, h88, h37, h2, ↓reduceIte]
  lsite

private theorem local_mbarWait_2_t_t_t_t (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h88 : p 88 = true) (h37 : p 37 = true) (h2 : p 2 = true) :
    Local (codeFrom L g d0) ((Site.mbarWait 2).pc + 1)
      ((3427, Value.pred true) :: factsAt (Site.mbarWait 2).pc ⟨.mbarWait 2, w, p, x⟩)
      (some (some (after_mbarWait_2 L g ⟨.mbarWait 2, w, p, x⟩ true))) :=
  Local.cut (local_mbarWait_2_t_t_t_t_seg1a w p x h88 h37 h2)
    (Local.cut (local_mbarWait_2_t_t_t_t_seg1b w p x)
      (local_mbarWait_2_t_t_t_t_seg2 w p x h88 h37 h2))

theorem stepAt_mbarWait_2 : (codeFrom L g d0).StepAt ⟨.mbarWait 2, w, p, x⟩ := by
  ev_wait (fun ok => some (some (after_mbarWait_2 L g ⟨.mbarWait 2, w, p, x⟩ ok)))
    (fun ok => by
      cases ok
      · exact local_mbarWait_2_f w p x
      · cases h88 : p 88
        · exact local_mbarWait_2_t_f w p x h88
        · cases h37 : p 37
          · exact local_mbarWait_2_t_t_f w p x h88 h37
          · cases h2 : p 2
            · exact local_mbarWait_2_t_t_t_f w p x h88 h37 h2
            · exact local_mbarWait_2_t_t_t_t w p x h88 h37 h2)
    trans [next_mbarWait_2]

private def arrive2Words (w : Nat → BitVec 64) : Nat → BitVec 64 :=
  setW [(841, addi (add32 (w 322) (w 2103)) 1),
    (806, addi (add32 (shl (w 2103) 4) (low32 (w 2248))) 16),
    (913, shl (w 323) 3)] w

private theorem arrive2_setup :
    ∃ n, Seg kernel Assumptions.all L g n 1663 (factsAt 1663 ⟨.mbarArrive 2, w, p, x⟩)
      1670 (factsAt 1670 ⟨.mbarArrive 2, arrive2Words w, p, x⟩) := by
  refine ⟨7, ?_⟩
  replay_segment

private theorem arrive2_run (h37 : p 37 = true) (h2 : p 2 = true) :
    Local (codeFrom L g d0) 1670 (factsAt 1670 ⟨.mbarArrive 2, arrive2Words w, p, x⟩)
      (some (some (after_mbarArrive_2 L g ⟨.mbarArrive 2, w, p, x⟩))) := by
  simp only [after_mbarArrive_2, h37, h2, ↓reduceIte]
  replay_to_site 8

local macro "replay_arrive_branch " pcs:term:max " using " run:tacticSeq : tactic =>
  `(tactic| (
    refine ⟨_, replaySegment (V5.Cert.checkCodeTable_pathOfPcs kernel $pcs) ?_⟩
    intro R cf
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · ($run)
    · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      holds_facts <;> rfl))

private theorem arrive2_path :
    Local (codeFrom L g d0) 1659 (factsAt 1658 ⟨.mbarArrive 2, w, p, x⟩)
      (some (some (after_mbarArrive_2 L g ⟨.mbarArrive 2, w, p, x⟩))) := by
  unfold after_mbarArrive_2
  dsimp only
  refine Local.iteD (fun h37 => ?_) (fun h37 => ?_)
  · refine Local.iteD (fun h2 => ?_) (fun h2 => ?_)
    · refine Local.cut (q' := 1663) (H := factsAt 1663 ⟨.mbarArrive 2, w, p, x⟩) ?_ ?_
      · replay_arrive_branch [1659, 1661] using
        apply V5.Cert.execPath_step rfl
        · exact V5.Cert.execInstr_guarded_take rfl
            (congrArg (fun b => some (Value.pred b)) h37) rfl rfl
        · apply V5.Cert.execPath_step rfl
          · exact V5.Cert.execInstr_guarded_take rfl
              (congrArg (fun b => some (Value.pred b)) h2) rfl rfl
          · rfl
      · exact Local.cut (arrive2_setup w p x) (by
          have he := arrive2_run (L := L) (g := g) (d0 := d0) w p x h37 h2
          simpa only [after_mbarArrive_2, h37, h2, ↓reduceIte] using he)
    · refine Local.site ?_ rfl rfl trivial
      replay_arrive_branch [1659, 1661] using
        apply V5.Cert.execPath_step rfl
        · exact V5.Cert.execInstr_guarded_take rfl
            (congrArg (fun b => some (Value.pred b)) h37) rfl rfl
        · apply V5.Cert.execPath_step rfl
          · exact V5.Cert.execInstr_guarded_false rfl
              (congrArg (fun b => some (Value.pred b)) h2) rfl
          · rfl
  · refine Local.site ?_ rfl rfl trivial
    replay_arrive_branch [1659] using
      apply V5.Cert.execPath_step rfl
      · exact V5.Cert.execInstr_guarded_false rfl
          (congrArg (fun b => some (Value.pred b)) h37) rfl
      · rfl
theorem stepAt_mbarArrive_2 : (codeFrom L g d0).StepAt ⟨.mbarArrive 2, w, p, x⟩ := by
  ev_arrive _ (arrive2_path w p x) trans [next_mbarArrive_2]

theorem stepAt_tensorCopy_101 : (codeFrom L g d0).StepAt ⟨.tensorCopy 101, w, p, x⟩ := by
  replay_issue 3 [next_tensorCopy_101]

theorem stepAt_tensorCopy_102 : (codeFrom L g d0).StepAt ⟨.tensorCopy 102, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_102]

theorem stepAt_tensorCopy_103 : (codeFrom L g d0).StepAt ⟨.tensorCopy 103, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_103]

theorem stepAt_tensorCopy_104 : (codeFrom L g d0).StepAt ⟨.tensorCopy 104, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_104]

theorem stepAt_tensorCopy_105 : (codeFrom L g d0).StepAt ⟨.tensorCopy 105, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_105]

theorem stepAt_tensorCopy_106 : (codeFrom L g d0).StepAt ⟨.tensorCopy 106, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_106]

theorem stepAt_tensorCopy_107 : (codeFrom L g d0).StepAt ⟨.tensorCopy 107, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_107]

theorem stepAt_tensorCopy_108 : (codeFrom L g d0).StepAt ⟨.tensorCopy 108, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_108]

theorem stepAt_tensorCopy_109 : (codeFrom L g d0).StepAt ⟨.tensorCopy 109, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_109]

theorem stepAt_tensorCopy_110 : (codeFrom L g d0).StepAt ⟨.tensorCopy 110, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_110]

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end

section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
-- The sites at the end of a loop body have long segments with several branches.
set_option maxRecDepth 100000

variable {L : Launch} {g : Nat} {d0 : D} (w : Nat → BitVec 64) (p : Nat → Bool)
  (x : Nat → Value)

theorem stepAt_tensorCopy_111 : (codeFrom L g d0).StepAt ⟨.tensorCopy 111, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_111]

theorem stepAt_tensorCopy_112 : (codeFrom L g d0).StepAt ⟨.tensorCopy 112, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_112]

theorem stepAt_tensorCopy_113 : (codeFrom L g d0).StepAt ⟨.tensorCopy 113, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_113]

theorem stepAt_tensorCopy_114 : (codeFrom L g d0).StepAt ⟨.tensorCopy 114, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_114]

theorem stepAt_tensorCopy_115 : (codeFrom L g d0).StepAt ⟨.tensorCopy 115, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_115]

theorem stepAt_tensorCopy_116 : (codeFrom L g d0).StepAt ⟨.tensorCopy 116, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_116]

theorem stepAt_tensorCopy_117 : (codeFrom L g d0).StepAt ⟨.tensorCopy 117, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_117]

theorem stepAt_tensorCopy_118 : (codeFrom L g d0).StepAt ⟨.tensorCopy 118, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_118]

theorem stepAt_tensorCopy_119 : (codeFrom L g d0).StepAt ⟨.tensorCopy 119, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_119]

theorem stepAt_tensorCopy_120 : (codeFrom L g d0).StepAt ⟨.tensorCopy 120, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_120]

theorem stepAt_tensorCopy_121 : (codeFrom L g d0).StepAt ⟨.tensorCopy 121, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_121]

theorem stepAt_tensorCopy_122 : (codeFrom L g d0).StepAt ⟨.tensorCopy 122, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_122]

theorem stepAt_tensorCopy_123 : (codeFrom L g d0).StepAt ⟨.tensorCopy 123, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_123]

theorem stepAt_tensorCopy_124 : (codeFrom L g d0).StepAt ⟨.tensorCopy 124, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_124]

theorem stepAt_tensorCopy_125 : (codeFrom L g d0).StepAt ⟨.tensorCopy 125, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_125]

theorem stepAt_tensorCopy_126 : (codeFrom L g d0).StepAt ⟨.tensorCopy 126, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_126]

theorem stepAt_tensorCopy_127 : (codeFrom L g d0).StepAt ⟨.tensorCopy 127, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_127]

theorem stepAt_tensorCopy_128 : (codeFrom L g d0).StepAt ⟨.tensorCopy 128, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_128]

theorem stepAt_tensorCopy_129 : (codeFrom L g d0).StepAt ⟨.tensorCopy 129, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_129]

theorem stepAt_tensorCopy_130 : (codeFrom L g d0).StepAt ⟨.tensorCopy 130, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_130]

theorem stepAt_tensorCopy_131 : (codeFrom L g d0).StepAt ⟨.tensorCopy 131, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_131]

theorem stepAt_tensorCopy_132 : (codeFrom L g d0).StepAt ⟨.tensorCopy 132, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_132]

theorem stepAt_tensorCopy_133 : (codeFrom L g d0).StepAt ⟨.tensorCopy 133, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_133]

theorem stepAt_tensorCopy_134 : (codeFrom L g d0).StepAt ⟨.tensorCopy 134, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_134]

theorem stepAt_tensorCopy_135 : (codeFrom L g d0).StepAt ⟨.tensorCopy 135, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_135]

theorem stepAt_tensorCopy_136 : (codeFrom L g d0).StepAt ⟨.tensorCopy 136, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_136]

theorem stepAt_tensorCopy_137 : (codeFrom L g d0).StepAt ⟨.tensorCopy 137, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_137]

theorem stepAt_tensorCopy_138 : (codeFrom L g d0).StepAt ⟨.tensorCopy 138, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_138]

theorem stepAt_tensorCopy_139 : (codeFrom L g d0).StepAt ⟨.tensorCopy 139, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_139]

theorem stepAt_tensorCopy_140 : (codeFrom L g d0).StepAt ⟨.tensorCopy 140, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_140]

theorem stepAt_tensorCopy_141 : (codeFrom L g d0).StepAt ⟨.tensorCopy 141, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_141]

theorem stepAt_tensorCopy_142 : (codeFrom L g d0).StepAt ⟨.tensorCopy 142, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_142]

theorem stepAt_tensorCopy_143 : (codeFrom L g d0).StepAt ⟨.tensorCopy 143, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_143]

theorem stepAt_tensorCopy_144 : (codeFrom L g d0).StepAt ⟨.tensorCopy 144, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_144]

theorem stepAt_tensorCopy_145 : (codeFrom L g d0).StepAt ⟨.tensorCopy 145, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_145]

theorem stepAt_tensorCopy_146 : (codeFrom L g d0).StepAt ⟨.tensorCopy 146, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_146]

theorem stepAt_tensorCopy_147 : (codeFrom L g d0).StepAt ⟨.tensorCopy 147, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_147]

theorem stepAt_tensorCopy_148 : (codeFrom L g d0).StepAt ⟨.tensorCopy 148, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_148]

theorem stepAt_tensorCopy_149 : (codeFrom L g d0).StepAt ⟨.tensorCopy 149, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_149]

theorem stepAt_tensorCopy_150 : (codeFrom L g d0).StepAt ⟨.tensorCopy 150, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_150]

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
