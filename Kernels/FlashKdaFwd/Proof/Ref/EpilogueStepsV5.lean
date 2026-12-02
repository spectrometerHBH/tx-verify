-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.ExecRun
public import Kernels.FlashKdaFwd.Proof.Ref.Chain
import Kernels.FlashKdaFwd.Proof.Ref.LocalTailV5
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
import Kernels.FlashKdaFwd.Proof.Cert.Paths7
import Tactics.KernelRfl
import Lemmas.V5.Step.OutRun

public section

/-! # Epilogue event step obligations -/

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

theorem stepAt_store_67 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 67, w, p, x⟩ := by
  ev_store (after_store_67 L g ⟨.store 67, w, p, x⟩)
    (by
      unfold after_store_67
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3378 hL _ _ _ _))
    trans [next_store_67]

theorem stepAt_store_68 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 68, w, p, x⟩ := by
  ev_store (after_store_68 L g ⟨.store 68, w, p, x⟩)
    (by
      unfold after_store_68
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3383 hL _ _ _ _))
    trans [next_store_68]

theorem stepAt_store_69 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 69, w, p, x⟩ := by
  ev_store (after_store_69 L g ⟨.store 69, w, p, x⟩)
    (by
      unfold after_store_69
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3388 hL _ _ _ _))
    trans [next_store_69]

theorem stepAt_store_70 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 70, w, p, x⟩ := by
  ev_store (after_store_70 L g ⟨.store 70, w, p, x⟩)
    (by
      unfold after_store_70
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3393 hL _ _ _ _))
    trans [next_store_70]

theorem stepAt_store_71 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 71, w, p, x⟩ := by
  ev_store (after_store_71 L g ⟨.store 71, w, p, x⟩)
    (by
      unfold after_store_71
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3398 hL _ _ _ _))
    trans [next_store_71]

theorem stepAt_store_72 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 72, w, p, x⟩ := by
  ev_store (after_store_72 L g ⟨.store 72, w, p, x⟩)
    (by
      unfold after_store_72
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3403 hL _ _ _ _))
    trans [next_store_72]

theorem stepAt_store_73 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 73, w, p, x⟩ := by
  ev_store (after_store_73 L g ⟨.store 73, w, p, x⟩)
    (by
      unfold after_store_73
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3408 hL _ _ _ _))
    trans [next_store_73]

theorem stepAt_store_74 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 74, w, p, x⟩ := by
  ev_store (after_store_74 L g ⟨.store 74, w, p, x⟩)
    (by
      unfold after_store_74
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3413 hL _ _ _ _))
    trans [next_store_74]

theorem stepAt_store_75 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 75, w, p, x⟩ := by
  ev_store (after_store_75 L g ⟨.store 75, w, p, x⟩)
    (by
      unfold after_store_75
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3418 hL _ _ _ _))
    trans [next_store_75]

theorem stepAt_store_76 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 76, w, p, x⟩ := by
  ev_store (after_store_76 L g ⟨.store 76, w, p, x⟩)
    (by
      unfold after_store_76
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3423 hL _ _ _ _))
    trans [next_store_76]

theorem stepAt_store_77 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 77, w, p, x⟩ := by
  ev_store (after_store_77 L g ⟨.store 77, w, p, x⟩)
    (by
      unfold after_store_77
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3428 hL _ _ _ _))
    trans [next_store_77]

theorem stepAt_store_78 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 78, w, p, x⟩ := by
  ev_store (after_store_78 L g ⟨.store 78, w, p, x⟩)
    (by
      unfold after_store_78
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3433 hL _ _ _ _))
    trans [next_store_78]

theorem stepAt_store_79 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 79, w, p, x⟩ := by
  ev_store (after_store_79 L g ⟨.store 79, w, p, x⟩)
    (by
      unfold after_store_79
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3438 hL _ _ _ _))
    trans [next_store_79]

theorem stepAt_store_80 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 80, w, p, x⟩ := by
  ev_store (after_store_80 L g ⟨.store 80, w, p, x⟩)
    (by
      unfold after_store_80
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3443 hL _ _ _ _))
    trans [next_store_80]

theorem stepAt_store_81 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 81, w, p, x⟩ := by
  ev_store (after_store_81 L g ⟨.store 81, w, p, x⟩)
    (by
      unfold after_store_81
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3448 hL _ _ _ _))
    trans [next_store_81]

theorem stepAt_store_82 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 82, w, p, x⟩ := by
  ev_store (after_store_82 L g ⟨.store 82, w, p, x⟩)
    (by
      unfold after_store_82
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3453 hL _ _ _ _))
    trans [next_store_82]

theorem stepAt_store_83 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 83, w, p, x⟩ := by
  ev_store (after_store_83 L g ⟨.store 83, w, p, x⟩)
    (by
      unfold after_store_83
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3458 hL _ _ _ _))
    trans [next_store_83]

theorem stepAt_store_84 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 84, w, p, x⟩ := by
  ev_store (after_store_84 L g ⟨.store 84, w, p, x⟩)
    (by
      unfold after_store_84
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3463 hL _ _ _ _))
    trans [next_store_84]

theorem stepAt_store_85 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 85, w, p, x⟩ := by
  ev_store (after_store_85 L g ⟨.store 85, w, p, x⟩)
    (by
      unfold after_store_85
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3468 hL _ _ _ _))
    trans [next_store_85]

theorem stepAt_store_86 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 86, w, p, x⟩ := by
  ev_store (after_store_86 L g ⟨.store 86, w, p, x⟩)
    (by
      unfold after_store_86
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3473 hL _ _ _ _))
    trans [next_store_86]

theorem stepAt_store_87 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 87, w, p, x⟩ := by
  ev_store (after_store_87 L g ⟨.store 87, w, p, x⟩)
    (by
      unfold after_store_87
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3478 hL _ _ _ _))
    trans [next_store_87]

theorem stepAt_store_88 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 88, w, p, x⟩ := by
  ev_store (after_store_88 L g ⟨.store 88, w, p, x⟩)
    (by
      unfold after_store_88
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3483 hL _ _ _ _))
    trans [next_store_88]

theorem stepAt_store_89 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 89, w, p, x⟩ := by
  ev_store (after_store_89 L g ⟨.store 89, w, p, x⟩)
    (by
      unfold after_store_89
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3488 hL _ _ _ _))
    trans [next_store_89]

theorem stepAt_store_90 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 90, w, p, x⟩ := by
  ev_store (after_store_90 L g ⟨.store 90, w, p, x⟩)
    (by
      unfold after_store_90
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3493 hL _ _ _ _))
    trans [next_store_90]

theorem stepAt_store_91 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 91, w, p, x⟩ := by
  ev_store (after_store_91 L g ⟨.store 91, w, p, x⟩)
    (by
      unfold after_store_91
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3498 hL _ _ _ _))
    trans [next_store_91]

theorem stepAt_store_92 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 92, w, p, x⟩ := by
  ev_store (after_store_92 L g ⟨.store 92, w, p, x⟩)
    (by
      unfold after_store_92
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3503 hL _ _ _ _))
    trans [next_store_92]

theorem stepAt_store_93 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 93, w, p, x⟩ := by
  ev_store (after_store_93 L g ⟨.store 93, w, p, x⟩)
    (by
      unfold after_store_93
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3508 hL _ _ _ _))
    trans [next_store_93]

theorem stepAt_store_94 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 94, w, p, x⟩ := by
  ev_store (after_store_94 L g ⟨.store 94, w, p, x⟩)
    (by
      unfold after_store_94
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3513 hL _ _ _ _))
    trans [next_store_94]

theorem stepAt_store_95 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 95, w, p, x⟩ := by
  ev_store (after_store_95 L g ⟨.store 95, w, p, x⟩)
    (by
      unfold after_store_95
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3518 hL _ _ _ _))
    trans [next_store_95]

theorem stepAt_store_96 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 96, w, p, x⟩ := by
  ev_store (after_store_96 L g ⟨.store 96, w, p, x⟩)
    (by
      unfold after_store_96
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3523 hL _ _ _ _))
    trans [next_store_96]

theorem stepAt_store_97 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 97, w, p, x⟩ := by
  ev_store (after_store_97 L g ⟨.store 97, w, p, x⟩)
    (by
      unfold after_store_97
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3528 hL _ _ _ _))
    trans [next_store_97]

theorem stepAt_store_98 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 98, w, p, x⟩ := by
  ev_store (after_store_98 L g ⟨.store 98, w, p, x⟩)
    (by
      unfold after_store_98
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3533 hL _ _ _ _))
    trans [next_store_98]

theorem stepAt_store_99 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 99, w, p, x⟩ := by
  ev_store (after_store_99 L g ⟨.store 99, w, p, x⟩)
    (by
      unfold after_store_99
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3538 hL _ _ _ _))
    trans [next_store_99]

theorem stepAt_store_100 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 100, w, p, x⟩ := by
  ev_store (after_store_100 L g ⟨.store 100, w, p, x⟩)
    (by
      unfold after_store_100
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3543 hL _ _ _ _))
    trans [next_store_100]

theorem stepAt_store_101 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 101, w, p, x⟩ := by
  ev_store (after_store_101 L g ⟨.store 101, w, p, x⟩)
    (by
      unfold after_store_101
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3548 hL _ _ _ _))
    trans [next_store_101]

theorem stepAt_store_102 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 102, w, p, x⟩ := by
  ev_store (after_store_102 L g ⟨.store 102, w, p, x⟩)
    (by
      unfold after_store_102
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3553 hL _ _ _ _))
    trans [next_store_102]

theorem stepAt_store_103 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 103, w, p, x⟩ := by
  ev_store (after_store_103 L g ⟨.store 103, w, p, x⟩)
    (by
      unfold after_store_103
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3558 hL _ _ _ _))
    trans [next_store_103]

theorem stepAt_store_104 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 104, w, p, x⟩ := by
  ev_store (after_store_104 L g ⟨.store 104, w, p, x⟩)
    (by
      unfold after_store_104
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3563 hL _ _ _ _))
    trans [next_store_104]

theorem stepAt_store_105 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 105, w, p, x⟩ := by
  ev_store (after_store_105 L g ⟨.store 105, w, p, x⟩)
    (by
      unfold after_store_105
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3568 hL _ _ _ _))
    trans [next_store_105]

theorem stepAt_store_106 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 106, w, p, x⟩ := by
  ev_store (after_store_106 L g ⟨.store 106, w, p, x⟩)
    (by
      unfold after_store_106
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3573 hL _ _ _ _))
    trans [next_store_106]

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

theorem stepAt_store_107 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 107, w, p, x⟩ := by
  ev_store (after_store_107 L g ⟨.store 107, w, p, x⟩)
    (by
      unfold after_store_107
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3578 hL _ _ _ _))
    trans [next_store_107]

theorem stepAt_store_108 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 108, w, p, x⟩ := by
  ev_store (after_store_108 L g ⟨.store 108, w, p, x⟩)
    (by
      unfold after_store_108
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3583 hL _ _ _ _))
    trans [next_store_108]

theorem stepAt_store_109 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 109, w, p, x⟩ := by
  ev_store (after_store_109 L g ⟨.store 109, w, p, x⟩)
    (by
      unfold after_store_109
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3588 hL _ _ _ _))
    trans [next_store_109]

theorem stepAt_store_110 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 110, w, p, x⟩ := by
  ev_store (after_store_110 L g ⟨.store 110, w, p, x⟩)
    (by
      unfold after_store_110
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3593 hL _ _ _ _))
    trans [next_store_110]

theorem stepAt_store_111 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 111, w, p, x⟩ := by
  ev_store (after_store_111 L g ⟨.store 111, w, p, x⟩)
    (by
      unfold after_store_111
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3598 hL _ _ _ _))
    trans [next_store_111]

theorem stepAt_store_112 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 112, w, p, x⟩ := by
  ev_store (after_store_112 L g ⟨.store 112, w, p, x⟩)
    (by
      unfold after_store_112
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3603 hL _ _ _ _))
    trans [next_store_112]

theorem stepAt_store_113 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 113, w, p, x⟩ := by
  ev_store (after_store_113 L g ⟨.store 113, w, p, x⟩)
    (by
      unfold after_store_113
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3608 hL _ _ _ _))
    trans [next_store_113]

theorem stepAt_store_114 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 114, w, p, x⟩ := by
  ev_store (after_store_114 L g ⟨.store 114, w, p, x⟩)
    (by
      unfold after_store_114
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3613 hL _ _ _ _))
    trans [next_store_114]

theorem stepAt_store_115 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 115, w, p, x⟩ := by
  ev_store (after_store_115 L g ⟨.store 115, w, p, x⟩)
    (by
      unfold after_store_115
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3618 hL _ _ _ _))
    trans [next_store_115]

theorem stepAt_store_116 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 116, w, p, x⟩ := by
  ev_store (after_store_116 L g ⟨.store 116, w, p, x⟩)
    (by
      unfold after_store_116
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3623 hL _ _ _ _))
    trans [next_store_116]

theorem stepAt_store_117 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 117, w, p, x⟩ := by
  ev_store (after_store_117 L g ⟨.store 117, w, p, x⟩)
    (by
      unfold after_store_117
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3628 hL _ _ _ _))
    trans [next_store_117]

theorem stepAt_store_118 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 118, w, p, x⟩ := by
  ev_store (after_store_118 L g ⟨.store 118, w, p, x⟩)
    (by
      unfold after_store_118
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3633 hL _ _ _ _))
    trans [next_store_118]

theorem stepAt_store_119 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 119, w, p, x⟩ := by
  ev_store (after_store_119 L g ⟨.store 119, w, p, x⟩)
    (by
      unfold after_store_119
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3638 hL _ _ _ _))
    trans [next_store_119]

theorem stepAt_store_120 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 120, w, p, x⟩ := by
  ev_store (after_store_120 L g ⟨.store 120, w, p, x⟩)
    (by
      unfold after_store_120
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3643 hL _ _ _ _))
    trans [next_store_120]

theorem stepAt_store_121 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 121, w, p, x⟩ := by
  ev_store (after_store_121 L g ⟨.store 121, w, p, x⟩)
    (by
      unfold after_store_121
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3648 hL _ _ _ _))
    trans [next_store_121]

theorem stepAt_store_122 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 122, w, p, x⟩ := by
  ev_store (after_store_122 L g ⟨.store 122, w, p, x⟩)
    (by
      unfold after_store_122
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3653 hL _ _ _ _))
    trans [next_store_122]

theorem stepAt_store_123 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 123, w, p, x⟩ := by
  ev_store (after_store_123 L g ⟨.store 123, w, p, x⟩)
    (by
      unfold after_store_123
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3658 hL _ _ _ _))
    trans [next_store_123]

theorem stepAt_store_124 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 124, w, p, x⟩ := by
  ev_store (after_store_124 L g ⟨.store 124, w, p, x⟩)
    (by
      unfold after_store_124
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3663 hL _ _ _ _))
    trans [next_store_124]

theorem stepAt_store_125 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 125, w, p, x⟩ := by
  ev_store (after_store_125 L g ⟨.store 125, w, p, x⟩)
    (by
      unfold after_store_125
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3668 hL _ _ _ _))
    trans [next_store_125]

theorem stepAt_store_126 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 126, w, p, x⟩ := by
  ev_store (after_store_126 L g ⟨.store 126, w, p, x⟩)
    (by
      unfold after_store_126
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3673 hL _ _ _ _))
    trans [next_store_126]

theorem stepAt_store_127 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 127, w, p, x⟩ := by
  ev_store (after_store_127 L g ⟨.store 127, w, p, x⟩)
    (by
      unfold after_store_127
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3678 hL _ _ _ _))
    trans [next_store_127]

theorem stepAt_store_128 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 128, w, p, x⟩ := by
  ev_store (after_store_128 L g ⟨.store 128, w, p, x⟩)
    (by
      unfold after_store_128
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3683 hL _ _ _ _))
    trans [next_store_128]

theorem stepAt_store_129 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 129, w, p, x⟩ := by
  ev_store (after_store_129 L g ⟨.store 129, w, p, x⟩)
    (by
      unfold after_store_129
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3688 hL _ _ _ _))
    trans [next_store_129]

theorem stepAt_store_130 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 130, w, p, x⟩ := by
  ev_store (after_store_130 L g ⟨.store 130, w, p, x⟩)
    (by
      unfold after_store_130
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3693 hL _ _ _ _))
    trans [next_store_130]

theorem stepAt_store_131 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 131, w, p, x⟩ := by
  ev_store (after_store_131 L g ⟨.store 131, w, p, x⟩)
    (by
      unfold after_store_131
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3698 hL _ _ _ _))
    trans [next_store_131]

theorem stepAt_store_132 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 132, w, p, x⟩ := by
  ev_store (after_store_132 L g ⟨.store 132, w, p, x⟩)
    (by
      unfold after_store_132
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3703 hL _ _ _ _))
    trans [next_store_132]

theorem stepAt_store_133 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 133, w, p, x⟩ := by
  ev_store (after_store_133 L g ⟨.store 133, w, p, x⟩)
    (by
      unfold after_store_133
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3708 hL _ _ _ _))
    trans [next_store_133]

theorem stepAt_store_134 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 134, w, p, x⟩ := by
  ev_store (after_store_134 L g ⟨.store 134, w, p, x⟩)
    (by
      unfold after_store_134
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3713 hL _ _ _ _))
    trans [next_store_134]

theorem stepAt_store_135 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 135, w, p, x⟩ := by
  ev_store (after_store_135 L g ⟨.store 135, w, p, x⟩)
    (by
      unfold after_store_135
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3718 hL _ _ _ _))
    trans [next_store_135]

theorem stepAt_store_136 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 136, w, p, x⟩ := by
  ev_store (after_store_136 L g ⟨.store 136, w, p, x⟩)
    (by
      unfold after_store_136
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3723 hL _ _ _ _))
    trans [next_store_136]

theorem stepAt_store_137 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 137, w, p, x⟩ := by
  ev_store (after_store_137 L g ⟨.store 137, w, p, x⟩)
    (by
      unfold after_store_137
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3728 hL _ _ _ _))
    trans [next_store_137]

theorem stepAt_store_138 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 138, w, p, x⟩ := by
  ev_store (after_store_138 L g ⟨.store 138, w, p, x⟩)
    (by
      unfold after_store_138
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3733 hL _ _ _ _))
    trans [next_store_138]

theorem stepAt_store_139 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 139, w, p, x⟩ := by
  ev_store (after_store_139 L g ⟨.store 139, w, p, x⟩)
    (by
      unfold after_store_139
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3738 hL _ _ _ _))
    trans [next_store_139]

theorem stepAt_store_140 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 140, w, p, x⟩ := by
  ev_store (after_store_140 L g ⟨.store 140, w, p, x⟩)
    (by
      unfold after_store_140
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3743 hL _ _ _ _))
    trans [next_store_140]

theorem stepAt_store_141 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 141, w, p, x⟩ := by
  ev_store (after_store_141 L g ⟨.store 141, w, p, x⟩)
    (by
      unfold after_store_141
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3748 hL _ _ _ _))
    trans [next_store_141]

theorem stepAt_store_142 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 142, w, p, x⟩ := by
  ev_store (after_store_142 L g ⟨.store 142, w, p, x⟩)
    (by
      unfold after_store_142
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3753 hL _ _ _ _))
    trans [next_store_142]

theorem stepAt_store_143 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 143, w, p, x⟩ := by
  ev_store (after_store_143 L g ⟨.store 143, w, p, x⟩)
    (by
      unfold after_store_143
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3758 hL _ _ _ _))
    trans [next_store_143]

theorem stepAt_store_144 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 144, w, p, x⟩ := by
  ev_store (after_store_144 L g ⟨.store 144, w, p, x⟩)
    (by
      unfold after_store_144
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3763 hL _ _ _ _))
    trans [next_store_144]

theorem stepAt_store_145 : (codeFrom L g d0).StepAt ⟨.store 145, w, p, x⟩ := by
  ev_store (some (some (after_store_145 L g ⟨.store 145, w, p, x⟩)))
    (by
      refine Local.site ⟨6, replaySegment Paths7.path_store_145_to_fence_6_ok ?_⟩
        rfl rfl trivial
      intro R cf
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 3
          apply V5.Cert.execPath_step rfl
          · apply V5.Cert.execInstr_unguarded rfl rfl
            rw [Rules.exec_core (Rules.all_none rfl rfl rfl rfl)]
            pcc_local_eval_sym []
        iterate 2
          apply V5.Cert.execPath_step rfl
          · apply V5.Cert.execInstr_unguarded rfl rfl
            rw [Rules.exec_core (Rules.all_none rfl rfl rfl rfl)]
            apply Eq.trans
            · apply V5.Step.execLocal_selp_of (va := .bits 32 _) (vb := .bits 32 _)
              all_goals rfl
            · simp only [V5.Cert.ite_bits, V5.Cert.setReg_mk_toRegsOver, V5.Cert.next_mk]
              rfl
        apply V5.Cert.execPath_step rfl
        · apply V5.Cert.execInstr_unguarded rfl rfl
          rw [Rules.exec_core (Rules.all_none rfl rfl rfl rfl)]
          pcc_local_eval_sym []
        · rfl
      · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        holds_facts <;> try rfl
        change _ = Value.pred (scmpi .ne .b
          (sel (scmpi .lt .u (w 2042) 128) (i32 0)
            (sel (scmpi .lt .u (w 2042) 160) (i32 1) (i32 2))) 2)
        simp only [scmpi, sel, r32, i32, PTX.compare, Int.ofNat_lt]
        rfl)
    trans [next_store_145]

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
