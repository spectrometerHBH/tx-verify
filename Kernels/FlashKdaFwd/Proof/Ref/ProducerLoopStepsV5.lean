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
import Kernels.FlashKdaFwd.Proof.Cert.Paths4
import Kernels.FlashKdaFwd.Proof.Cert.Shard5
import Kernels.FlashKdaFwd.Proof.Cert.Shard6
import Kernels.FlashKdaFwd.Proof.Cert.Shard7
import Tactics.KernelRfl
import Lemmas.V5.Step.OutRun

public section

/-! # ProducerLoop event step obligations -/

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

theorem stepAt_tensorCopy_151 : (codeFrom L g d0).StepAt ⟨.tensorCopy 151, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_151]

theorem stepAt_tensorCopy_152 : (codeFrom L g d0).StepAt ⟨.tensorCopy 152, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_152]

theorem stepAt_tensorCopy_153 : (codeFrom L g d0).StepAt ⟨.tensorCopy 153, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_153]

theorem stepAt_tensorCopy_154 : (codeFrom L g d0).StepAt ⟨.tensorCopy 154, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_154]

private theorem local_tensorCopy_155_seg1a (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.tensorCopy 155).pc + 1)
      (factsAt (Site.tensorCopy 155).pc ⟨.tensorCopy 155, w, p, x⟩) 1851
      (factsAt 1851 ⟨.tensorCopy 155,
        setW [(918, addi (w 323) 1)] w,
        setP [(39, scmpi .eq .b (addi (w 323) 1) 3)] p, x⟩) := by
  lseg

private theorem local_tensorCopy_155_seg1b (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) :
    ∃ n, Seg kernel Assumptions.all L g n 1851
      (factsAt 1851 ⟨.tensorCopy 155, w, p, x⟩) 1854
      (factsAt 1854 ⟨.tensorCopy 155,
        setW [(2105, sel (p 39) (i32 0) (w 918)),
          (2104, xor32 (w 786) (sel (p 39) (i32 1) (i32 0)))] w, p, x⟩) := by
  lseg

private theorem local_tensorCopy_155_seg2_t (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h40 : scmp .ne .b (addi (w 2102) 2) (andi (max32 (w 315) (i32 1)) 134217726) = true) :
    Local (codeFrom L g d0) 1854
      (factsAt 1854 ⟨.tensorCopy 155,
        setW [(2105, sel (scmpi .eq .b (addi (w 323) 1) 3) (i32 0) (addi (w 323) 1)),
          (2104, xor32 (w 786) (sel (scmpi .eq .b (addi (w 323) 1) 3) (i32 1) (i32 0)))] w,
        p, x⟩)
      (some (some (after_tensorCopy_155 L g ⟨.tensorCopy 155, w, p, x⟩))) := by
  unfold after_tensorCopy_155
  dsimp only
  simp only [h40, ↓reduceIte]
  lsite

private theorem local_tensorCopy_155_seg2_f_f (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h40 : scmp .ne .b (addi (w 2102) 2) (andi (max32 (w 315) (i32 1)) 134217726) = false)
    (h41 : scmpi .ne .b (andi (max32 (w 315) (i32 1)) 1) 0 = true) :
    Local (codeFrom L g d0) 1854
      (factsAt 1854 ⟨.tensorCopy 155,
        setW [(2105, sel (scmpi .eq .b (addi (w 323) 1) 3) (i32 0) (addi (w 323) 1)),
          (2104, xor32 (w 786) (sel (scmpi .eq .b (addi (w 323) 1) 3) (i32 1) (i32 0)))] w,
        p, x⟩)
      (some (some (after_tensorCopy_155 L g ⟨.tensorCopy 155, w, p, x⟩))) := by
  unfold after_tensorCopy_155
  dsimp only
  simp only [h40, h41, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  lsite

private theorem local_tensorCopy_155_seg2_f_t_f (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h40 : scmp .ne .b (addi (w 2102) 2) (andi (max32 (w 315) (i32 1)) 134217726) = false)
    (h41 : scmpi .ne .b (andi (max32 (w 315) (i32 1)) 1) 0 = false)
    (h87 : p 87 = true) :
    Local (codeFrom L g d0) 1854
      (factsAt 1854 ⟨.tensorCopy 155,
        setW [(2105, sel (scmpi .eq .b (addi (w 323) 1) 3) (i32 0) (addi (w 323) 1)),
          (2104, xor32 (w 786) (sel (scmpi .eq .b (addi (w 323) 1) 3) (i32 1) (i32 0)))] w,
        p, x⟩)
      (some (some (after_tensorCopy_155 L g ⟨.tensorCopy 155, w, p, x⟩))) := by
  unfold after_tensorCopy_155
  dsimp only
  simp only [h40, h41, h87, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  lsite

private theorem local_tensorCopy_155_seg2_f_t_t_a (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h40 : scmp .ne .b (addi (w 2102) 2) (andi (max32 (w 315) (i32 1)) 134217726) = false)
    (h41 : scmpi .ne .b (andi (max32 (w 315) (i32 1)) 1) 0 = false)
    (h87 : p 87 = false) :
    ∃ n, Seg kernel Assumptions.all L g n 1854
      (factsAt 1854 ⟨.tensorCopy 155,
        setW [(2105, sel (scmpi .eq .b (addi (w 323) 1) 3) (i32 0) (addi (w 323) 1)),
          (2104, xor32 (w 786) (sel (scmpi .eq .b (addi (w 323) 1) 3) (i32 1) (i32 0)))] w,
        p, x⟩) 2076
      (factsAt 2076 ⟨.tensorCopy 155,
        setW [(2105, sel (scmpi .eq .b (addi (w 323) 1) 3) (i32 0) (addi (w 323) 1)),
          (2104, xor32 (w 786) (sel (scmpi .eq .b (addi (w 323) 1) 3) (i32 1) (i32 0)))] w,
        p, x⟩) := by
  lseg

private theorem local_tensorCopy_155_seg2_f_t_t_b (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h40 : scmp .ne .b (addi (w 2102) 2) (andi (max32 (w 315) (i32 1)) 134217726) = false)
    (h41 : scmpi .ne .b (andi (max32 (w 315) (i32 1)) 1) 0 = false)
    (h87 : p 87 = false) :
    Local (codeFrom L g d0) 2076
      (factsAt 2076 ⟨.tensorCopy 155,
        setW [(2105, sel (scmpi .eq .b (addi (w 323) 1) 3) (i32 0) (addi (w 323) 1)),
          (2104, xor32 (w 786) (sel (scmpi .eq .b (addi (w 323) 1) 3) (i32 1) (i32 0)))] w,
        p, x⟩)
      (some (some (after_tensorCopy_155 L g ⟨.tensorCopy 155, w, p, x⟩))) := by
  unfold after_tensorCopy_155
  dsimp only
  simp only [h40, h41, h87, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  lsite

private theorem local_tensorCopy_155_seg2_f_t_t (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h40 : scmp .ne .b (addi (w 2102) 2) (andi (max32 (w 315) (i32 1)) 134217726) = false)
    (h41 : scmpi .ne .b (andi (max32 (w 315) (i32 1)) 1) 0 = false)
    (h87 : p 87 = false) :
    Local (codeFrom L g d0) 1854
      (factsAt 1854 ⟨.tensorCopy 155,
        setW [(2105, sel (scmpi .eq .b (addi (w 323) 1) 3) (i32 0) (addi (w 323) 1)),
          (2104, xor32 (w 786) (sel (scmpi .eq .b (addi (w 323) 1) 3) (i32 1) (i32 0)))] w,
        p, x⟩)
      (some (some (after_tensorCopy_155 L g ⟨.tensorCopy 155, w, p, x⟩))) :=
  Local.cut (local_tensorCopy_155_seg2_f_t_t_a w p x h40 h41 h87)
    (local_tensorCopy_155_seg2_f_t_t_b w p x h40 h41 h87)

theorem stepAt_tensorCopy_155 : (codeFrom L g d0).StepAt ⟨.tensorCopy 155, w, p, x⟩ := by
  ev_issue (some (some (after_tensorCopy_155 L g ⟨.tensorCopy 155, w, p, x⟩)))
    (Local.cut (local_tensorCopy_155_seg1a w p x)
      (Local.cut (local_tensorCopy_155_seg1b _ _ x) (by
        cases h40 : scmp .ne .b (addi (w 2102) 2) (andi (max32 (w 315) (i32 1)) 134217726)
        · cases h41 : scmpi .ne .b (andi (max32 (w 315) (i32 1)) 1) 0
          · cases h87 : p 87
            · exact local_tensorCopy_155_seg2_f_t_t w p x h40 h41 h87
            · exact local_tensorCopy_155_seg2_f_t_f w p x h40 h41 h87
          · exact local_tensorCopy_155_seg2_f_f w p x h40 h41
        · exact local_tensorCopy_155_seg2_t w p x h40)))
    trans [next_tensorCopy_155]

private theorem local_mbarWait_3_f (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value) :
    Local (codeFrom L g d0) ((Site.mbarWait 3).pc + 1)
      ((3428, Value.pred false) :: factsAt (Site.mbarWait 3).pc ⟨.mbarWait 3, w, p, x⟩)
      (some (some (after_mbarWait_3 L g ⟨.mbarWait 3, w, p, x⟩ false))) := by
  simp only [after_mbarWait_3, Bool.false_eq_true, ↓reduceIte]
  lsite

private theorem local_mbarWait_3_t_f (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h88 : p 88 = false) :
    Local (codeFrom L g d0) ((Site.mbarWait 3).pc + 1)
      ((3428, Value.pred true) :: factsAt (Site.mbarWait 3).pc ⟨.mbarWait 3, w, p, x⟩)
      (some (some (after_mbarWait_3 L g ⟨.mbarWait 3, w, p, x⟩ true))) := by
  simp only [after_mbarWait_3, h88, Bool.false_eq_true, ↓reduceIte]
  lsite

private theorem local_mbarWait_3_t_t (hL : Launched L) (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) (h88 : p 88 = true) :
    Local (codeFrom L g d0) ((Site.mbarWait 3).pc + 1)
      ((3428, Value.pred true) :: factsAt (Site.mbarWait 3).pc ⟨.mbarWait 3, w, p, x⟩)
      (some (some (after_mbarWait_3 L g ⟨.mbarWait 3, w, p, x⟩ true))) := by
  simp only [after_mbarWait_3, h88, ↓reduceIte]
  refine Local.iteD (fun _ => ?_) (fun _ => ?_)
  · refine Local.iteD (fun _ => ?_) (fun _ => ?_)
    · exact Local.cut (by lseg) (local_tail_1883 hL _ _ _ _)
    · lsite
  · lsite

theorem stepAt_mbarWait_3 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.mbarWait 3, w, p, x⟩ := by
  ev_wait (fun ok => some (some (after_mbarWait_3 L g ⟨.mbarWait 3, w, p, x⟩ ok)))
    (fun ok => by
      cases ok
      · exact local_mbarWait_3_f w p x
      · cases h88 : p 88
        · exact local_mbarWait_3_t_f w p x h88
        · exact local_mbarWait_3_t_t hL w p x h88)
    trans [next_mbarWait_3]

theorem stepAt_mbarArrive_3 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.mbarArrive 3, w, p,
    x⟩ := by
  ev_arrive (some (some (after_mbarArrive_3 L g ⟨.mbarArrive 3, w, p, x⟩)))
    (by
      unfold after_mbarArrive_3
      dsimp only
      refine Local.iteD (fun _ => ?_) (fun _ => ?_)
      · refine Local.iteD (fun _ => ?_) (fun _ => ?_)
        · exact Local.cut (by lseg) (local_tail_1883 hL _ _ _ _)
        · lsite
      · lsite)
    trans [next_mbarArrive_3]

theorem stepAt_tensorCopy_171 : (codeFrom L g d0).StepAt ⟨.tensorCopy 171, w, p, x⟩ := by
  replay_issue 3 [next_tensorCopy_171]

theorem stepAt_tensorCopy_172 : (codeFrom L g d0).StepAt ⟨.tensorCopy 172, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_172]

theorem stepAt_tensorCopy_173 : (codeFrom L g d0).StepAt ⟨.tensorCopy 173, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_173]

theorem stepAt_tensorCopy_174 : (codeFrom L g d0).StepAt ⟨.tensorCopy 174, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_174]

theorem stepAt_tensorCopy_175 : (codeFrom L g d0).StepAt ⟨.tensorCopy 175, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_175]

theorem stepAt_tensorCopy_176 : (codeFrom L g d0).StepAt ⟨.tensorCopy 176, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_176]

theorem stepAt_tensorCopy_177 : (codeFrom L g d0).StepAt ⟨.tensorCopy 177, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_177]

theorem stepAt_tensorCopy_178 : (codeFrom L g d0).StepAt ⟨.tensorCopy 178, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_178]

theorem stepAt_tensorCopy_179 : (codeFrom L g d0).StepAt ⟨.tensorCopy 179, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_179]

theorem stepAt_tensorCopy_180 : (codeFrom L g d0).StepAt ⟨.tensorCopy 180, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_180]

theorem stepAt_tensorCopy_181 : (codeFrom L g d0).StepAt ⟨.tensorCopy 181, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_181]

theorem stepAt_tensorCopy_182 : (codeFrom L g d0).StepAt ⟨.tensorCopy 182, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_182]

theorem stepAt_tensorCopy_183 : (codeFrom L g d0).StepAt ⟨.tensorCopy 183, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_183]

theorem stepAt_tensorCopy_184 : (codeFrom L g d0).StepAt ⟨.tensorCopy 184, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_184]

theorem stepAt_tensorCopy_185 : (codeFrom L g d0).StepAt ⟨.tensorCopy 185, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_185]

theorem stepAt_tensorCopy_186 : (codeFrom L g d0).StepAt ⟨.tensorCopy 186, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_186]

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

theorem stepAt_tensorCopy_187 : (codeFrom L g d0).StepAt ⟨.tensorCopy 187, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_187]

theorem stepAt_tensorCopy_188 : (codeFrom L g d0).StepAt ⟨.tensorCopy 188, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_188]

theorem stepAt_tensorCopy_189 : (codeFrom L g d0).StepAt ⟨.tensorCopy 189, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_189]

theorem stepAt_tensorCopy_190 : (codeFrom L g d0).StepAt ⟨.tensorCopy 190, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_190]

theorem stepAt_tensorCopy_191 : (codeFrom L g d0).StepAt ⟨.tensorCopy 191, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_191]

theorem stepAt_tensorCopy_192 : (codeFrom L g d0).StepAt ⟨.tensorCopy 192, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_192]

theorem stepAt_tensorCopy_193 : (codeFrom L g d0).StepAt ⟨.tensorCopy 193, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_193]

theorem stepAt_tensorCopy_194 : (codeFrom L g d0).StepAt ⟨.tensorCopy 194, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_194]

theorem stepAt_tensorCopy_195 : (codeFrom L g d0).StepAt ⟨.tensorCopy 195, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_195]

theorem stepAt_tensorCopy_196 : (codeFrom L g d0).StepAt ⟨.tensorCopy 196, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_196]

theorem stepAt_tensorCopy_197 : (codeFrom L g d0).StepAt ⟨.tensorCopy 197, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_197]

theorem stepAt_tensorCopy_198 : (codeFrom L g d0).StepAt ⟨.tensorCopy 198, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_198]

theorem stepAt_tensorCopy_199 : (codeFrom L g d0).StepAt ⟨.tensorCopy 199, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_199]

theorem stepAt_tensorCopy_200 : (codeFrom L g d0).StepAt ⟨.tensorCopy 200, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_200]

theorem stepAt_tensorCopy_201 : (codeFrom L g d0).StepAt ⟨.tensorCopy 201, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_201]

theorem stepAt_tensorCopy_202 : (codeFrom L g d0).StepAt ⟨.tensorCopy 202, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_202]

theorem stepAt_tensorCopy_203 : (codeFrom L g d0).StepAt ⟨.tensorCopy 203, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_203]

theorem stepAt_tensorCopy_204 : (codeFrom L g d0).StepAt ⟨.tensorCopy 204, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_204]

theorem stepAt_tensorCopy_205 : (codeFrom L g d0).StepAt ⟨.tensorCopy 205, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_205]

theorem stepAt_tensorCopy_206 : (codeFrom L g d0).StepAt ⟨.tensorCopy 206, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_206]

theorem stepAt_tensorCopy_207 : (codeFrom L g d0).StepAt ⟨.tensorCopy 207, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_207]

theorem stepAt_tensorCopy_208 : (codeFrom L g d0).StepAt ⟨.tensorCopy 208, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_208]

theorem stepAt_tensorCopy_209 : (codeFrom L g d0).StepAt ⟨.tensorCopy 209, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_209]

theorem stepAt_tensorCopy_210 : (codeFrom L g d0).StepAt ⟨.tensorCopy 210, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_210]

theorem stepAt_tensorCopy_211 : (codeFrom L g d0).StepAt ⟨.tensorCopy 211, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_211]

theorem stepAt_tensorCopy_212 : (codeFrom L g d0).StepAt ⟨.tensorCopy 212, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_212]

theorem stepAt_tensorCopy_213 : (codeFrom L g d0).StepAt ⟨.tensorCopy 213, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_213]

theorem stepAt_tensorCopy_214 : (codeFrom L g d0).StepAt ⟨.tensorCopy 214, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_214]

theorem stepAt_tensorCopy_215 : (codeFrom L g d0).StepAt ⟨.tensorCopy 215, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_215]

theorem stepAt_tensorCopy_216 : (codeFrom L g d0).StepAt ⟨.tensorCopy 216, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_216]

theorem stepAt_tensorCopy_217 : (codeFrom L g d0).StepAt ⟨.tensorCopy 217, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_217]

theorem stepAt_tensorCopy_218 : (codeFrom L g d0).StepAt ⟨.tensorCopy 218, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_218]

theorem stepAt_tensorCopy_219 : (codeFrom L g d0).StepAt ⟨.tensorCopy 219, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_219]

theorem stepAt_tensorCopy_220 : (codeFrom L g d0).StepAt ⟨.tensorCopy 220, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_220]

theorem stepAt_tensorCopy_221 : (codeFrom L g d0).StepAt ⟨.tensorCopy 221, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_221]

theorem stepAt_tensorCopy_222 : (codeFrom L g d0).StepAt ⟨.tensorCopy 222, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_222]

theorem stepAt_tensorCopy_223 : (codeFrom L g d0).StepAt ⟨.tensorCopy 223, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_223]

theorem stepAt_tensorCopy_224 : (codeFrom L g d0).StepAt ⟨.tensorCopy 224, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_224]

private theorem local_tensorCopy_225_seg1 (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.tensorCopy 225).pc + 1)
      (factsAt (Site.tensorCopy 225).pc ⟨.tensorCopy 225, w, p, x⟩) 2073
      (factsAt 2073 ⟨.tensorCopy 225,
        setW [(2105, sel (scmpi .eq .b (addi (w 2105) 1) 3) (i32 0) (addi (w 2105) 1)),
          (2104, xor32 (w 2104) (sel (scmpi .eq .b (addi (w 2105) 1) 3) (i32 1) (i32 0)))] w,
        p, x⟩) := by
  lseg

private theorem local_tensorCopy_225_seg2 (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) :
    Local (codeFrom L g d0) 2073
      (factsAt 2073 ⟨.tensorCopy 225,
        setW [(2105, sel (scmpi .eq .b (addi (w 2105) 1) 3) (i32 0) (addi (w 2105) 1)),
          (2104, xor32 (w 2104) (sel (scmpi .eq .b (addi (w 2105) 1) 3) (i32 1) (i32 0)))] w,
        p, x⟩)
      (some (some (after_tensorCopy_225 L g ⟨.tensorCopy 225, w, p, x⟩))) := by
  unfold after_tensorCopy_225
  dsimp only
  refine Local.iteD (fun _ => ?_) (fun _ => ?_)
  · lsite
  · lsite

theorem stepAt_tensorCopy_225 : (codeFrom L g d0).StepAt ⟨.tensorCopy 225, w, p, x⟩ := by
  ev_issue (some (some (after_tensorCopy_225 L g ⟨.tensorCopy 225, w, p, x⟩)))
    (Local.cut (local_tensorCopy_225_seg1 w p x) (local_tensorCopy_225_seg2 w p x))
    trans [next_tensorCopy_225]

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

private def pollCounters (w : Nat → BitVec 64) (src dst phase : Nat) : Nat → BitVec 64 :=
  let k := addi (w src) 1
  let wrap := scmpi .eq .b k 3
  setW [(dst, sel wrap (i32 0) k), (phase, sel wrap (i32 1) (i32 0))] w

-- Check the taken branch and its two selections before replaying the remaining arithmetic.
local macro "replay_poll_select " pcs:term:max : tactic =>
  `(tactic| (
    refine ⟨5, replaySegment (V5.Cert.checkCodeTable_pathOfPcs kernel $pcs) ?_⟩
    intro R cf
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · apply V5.Cert.execPath_step rfl
      · rfl
      · iterate 2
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
        rfl
    · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      holds_facts <;> first
      | rfl
      | (change _ = Value.bits 32 _
         simp only [pollCounters, setW_apply, lookupLit, Option.getD_some, DType.width,
           sel, scmpi, addi, i32, r32, PTX.compare, V5.Core.truncBits_idem]
         rfl)))

local macro "replay_poll_path " branch:term:max retry:term:max : tactic =>
  `(tactic| (
    refine Local.site ⟨_, replaySegment (V5.Cert.checkCodeTable_append $branch $retry) ?_⟩
      rfl rfl trivial
    intro R cf
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · rfl
    · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      holds_facts <;> rfl))

private theorem local_mbarWait_4_select :
    ∃ steps, Seg kernel Assumptions.all L g steps 2082
      ((3429, Value.pred true) :: factsAt 2081 ⟨.mbarWait 4, w, p, x⟩) 2088
      (factsAt 2088 ⟨.mbarWait 4, pollCounters w 2105 1057 1058, p, x⟩) := by
  replay_poll_select [2082, 2084, 2085, 2086, 2087]

private theorem local_mbarWait_4_advance :
    Local (codeFrom L g d0) 2088
      (factsAt 2088 ⟨.mbarWait 4, pollCounters w 2105 1057 1058, p, x⟩)
      (some (some (after_mbarWait_4 L g ⟨.mbarWait 4, w, p, x⟩ true))) := by
  replay_to_site 4

theorem stepAt_mbarWait_4 : (codeFrom L g d0).StepAt ⟨.mbarWait 4, w, p, x⟩ := by
  ev_wait _ (by
    intro ok
    cases ok
    · replay_poll_path Paths4.path_mbarWait_4_branch_ok Paths4.path_entry_472_ok
    · exact Local.cut (local_mbarWait_4_select w p x) (local_mbarWait_4_advance w p x))
    trans [next_mbarWait_4]

private theorem local_mbarWait_5_select :
    ∃ steps, Seg kernel Assumptions.all L g steps 2093
      ((3430, Value.pred true) :: factsAt 2092 ⟨.mbarWait 5, w, p, x⟩) 2099
      (factsAt 2099 ⟨.mbarWait 5, pollCounters w 1057 1062 1063, p, x⟩) := by
  replay_poll_select [2093, 2095, 2096, 2097, 2098]

private theorem local_mbarWait_5_advance :
    Local (codeFrom L g d0) 2099
      (factsAt 2099 ⟨.mbarWait 5, pollCounters w 1057 1062 1063, p, x⟩)
      (some (some (after_mbarWait_5 L g ⟨.mbarWait 5, w, p, x⟩ true))) := by
  replay_to_site 4

theorem stepAt_mbarWait_5 : (codeFrom L g d0).StepAt ⟨.mbarWait 5, w, p, x⟩ := by
  ev_wait _ (by
    intro ok
    cases ok
    · replay_poll_path Paths4.path_mbarWait_5_branch_ok Paths4.path_entry_475_ok
    · exact Local.cut (local_mbarWait_5_select w p x) (local_mbarWait_5_advance w p x))
    trans [next_mbarWait_5]

private theorem local_mbarWait_6_f (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value) :
    Local (codeFrom L g d0) ((Site.mbarWait 6).pc + 1)
      ((3431, Value.pred false) :: factsAt (Site.mbarWait 6).pc ⟨.mbarWait 6, w, p, x⟩)
      (some (some (after_mbarWait_6 L g ⟨.mbarWait 6, w, p, x⟩ false))) := by
  simp only [after_mbarWait_6, Bool.false_eq_true, ↓reduceIte]
  lsite

private theorem local_mbarWait_6_t_seg1 (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.mbarWait 6).pc + 1)
      ((3431, Value.pred true) :: factsAt (Site.mbarWait 6).pc ⟨.mbarWait 6, w, p, x⟩) 2110
      (factsAt 2110 ⟨.mbarWait 6,
        setW [(324, sreg ((L.tidOf g).get .x)),
          (1067, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))] w,
        setP [(48, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩) := by
  site_norm
  cases h : scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160 <;>
    (simp only [sel, Bool.false_eq_true, ↓reduceIte]; exact ⟨5, by replay_path⟩)

private theorem local_mbarWait_6_t_seg2 (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value) :
    ∃ n, Seg kernel Assumptions.all L g n 2110
      (factsAt 2110 ⟨.mbarWait 6, w, p, x⟩) 2111
      (factsAt 2111 ⟨.mbarWait 6,
        setW [(1066, sel (p 48) (i32 0) (w 1067))] w, p, x⟩) := by
  lseg

private theorem local_mbarWait_6_t_t_t (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h50 : scmpi .eq .b
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
        (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 2 = true)
    (h54 : (scmpi .eq .b (w 486) 0 || scmpi .lt .s (w 314) 1) = true) :
    Local (codeFrom L g d0) 2111
      (factsAt 2111 ⟨.mbarWait 6,
        setW [(1066, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
          (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2)))]
          (setW [(324, sreg ((L.tidOf g).get .x)),
            (1067, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))] w),
        setP [(48, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩)
      (some (some (after_mbarWait_6 L g ⟨.mbarWait 6, w, p, x⟩ true))) := by
  simp only [after_mbarWait_6, h50, h54, ↓reduceIte]
  lsite

private theorem local_mbarWait_6_t_t_f (hL : Launched L) (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h50 : scmpi .eq .b
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
        (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 2 = true)
    (h54 : (scmpi .eq .b (w 486) 0 || scmpi .lt .s (w 314) 1) = false) :
    Local (codeFrom L g d0) 2111
      (factsAt 2111 ⟨.mbarWait 6,
        setW [(1066, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
          (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2)))]
          (setW [(324, sreg ((L.tidOf g).get .x)),
            (1067, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))] w),
        setP [(48, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩)
      (some (some (after_mbarWait_6 L g ⟨.mbarWait 6, w, p, x⟩ true))) := by
  simp only [after_mbarWait_6, h50, h54, Bool.false_eq_true, ↓reduceIte]
  exact Local.cut (by lseg) (local_tail_2949 hL _ _ _ _)

private theorem local_mbarWait_6_t_f_t (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h50 : scmpi .eq .b
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
        (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 2 = false)
    (h51 : scmpi .ne .b
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
        (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 0 = true) :
    Local (codeFrom L g d0) 2111
      (factsAt 2111 ⟨.mbarWait 6,
        setW [(1066, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
          (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2)))]
          (setW [(324, sreg ((L.tidOf g).get .x)),
            (1067, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))] w),
        setP [(48, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩)
      (some (some (after_mbarWait_6 L g ⟨.mbarWait 6, w, p, x⟩ true))) := by
  simp only [after_mbarWait_6, h50, h51, Bool.false_eq_true, ↓reduceIte]
  lsite

private theorem local_mbarWait_6_t_f_f_t (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h50 : scmpi .eq .b
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
        (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 2 = false)
    (h51 : scmpi .ne .b
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
        (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 0 = false)
    (h69 : scmpi .lt .s (w 314) 1 = true) :
    Local (codeFrom L g d0) 2111
      (factsAt 2111 ⟨.mbarWait 6,
        setW [(1066, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
          (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2)))]
          (setW [(324, sreg ((L.tidOf g).get .x)),
            (1067, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))] w),
        setP [(48, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩)
      (some (some (after_mbarWait_6 L g ⟨.mbarWait 6, w, p, x⟩ true))) := by
  simp only [after_mbarWait_6, h50, h51, h69, Bool.false_eq_true, ↓reduceIte]
  lsite

private theorem local_mbarWait_6_t_f_f_f (hL : Launched L) (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h50 : scmpi .eq .b
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
        (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 2 = false)
    (h51 : scmpi .ne .b
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
        (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 0 = false)
    (h69 : scmpi .lt .s (w 314) 1 = false) :
    Local (codeFrom L g d0) 2111
      (factsAt 2111 ⟨.mbarWait 6,
        setW [(1066, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
          (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2)))]
          (setW [(324, sreg ((L.tidOf g).get .x)),
            (1067, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))] w),
        setP [(48, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩)
      (some (some (after_mbarWait_6 L g ⟨.mbarWait 6, w, p, x⟩ true))) := by
  simp only [after_mbarWait_6, h50, h51, h69, Bool.false_eq_true, ↓reduceIte]
  exact Local.cut (by lseg) (local_tail_2117 hL _ _ _ _)

theorem stepAt_mbarWait_6 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.mbarWait 6, w, p, x⟩ := by
  ev_wait (fun ok => some (some (after_mbarWait_6 L g ⟨.mbarWait 6, w, p, x⟩ ok)))
    (fun ok => by
      cases ok
      · exact local_mbarWait_6_f w p x
      · refine Local.cut (local_mbarWait_6_t_seg1 w p x)
          (Local.cut (local_mbarWait_6_t_seg2 _ _ x) ?_)
        cases h50 : scmpi .eq .b
            (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
              (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 2
        · cases h51 : scmpi .ne .b
              (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
                (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 0
          · cases h69 : scmpi .lt .s (w 314) 1
            · exact local_mbarWait_6_t_f_f_f hL w p x h50 h51 h69
            · exact local_mbarWait_6_t_f_f_t w p x h50 h51 h69
          · exact local_mbarWait_6_t_f_t w p x h50 h51
        · cases h54 : (scmpi .eq .b (w 486) 0 || scmpi .lt .s (w 314) 1)
          · exact local_mbarWait_6_t_t_f hL w p x h50 h54
          · exact local_mbarWait_6_t_t_t w p x h50 h54)
    trans [next_mbarWait_6]

private theorem wait7_addresses (h71 : p 71 = true) :
    ∃ steps, Seg kernel Assumptions.all L g steps 2149 (factsAt 2149 ⟨.mbarWait 7, w, p, x⟩)
      2166 (factsAt 2166 (after_mbarWait_7 L g ⟨.mbarWait 7, w, p, x⟩ true)) := by
  simp only [after_mbarWait_7, h71, ↓reduceIte]
  refine ⟨17, ?_⟩
  replay_segment

private theorem wait7_offsets (h71 : p 71 = true) :
    ∃ steps, Seg kernel Assumptions.all L g steps 2166
      (factsAt 2166 (after_mbarWait_7 L g ⟨.mbarWait 7, w, p, x⟩ true)) 2181
      (factsAt 2181 (after_mbarWait_7 L g ⟨.mbarWait 7, w, p, x⟩ true)) := by
  simp only [after_mbarWait_7, h71, ↓reduceIte]
  refine ⟨15, ?_⟩
  replay_segment

private theorem wait7_finish (h71 : p 71 = true) :
    Local (codeFrom L g d0) 2181
      (factsAt 2181 (after_mbarWait_7 L g ⟨.mbarWait 7, w, p, x⟩ true))
      (some (some (after_mbarWait_7 L g ⟨.mbarWait 7, w, p, x⟩ true))) := by
  simp only [after_mbarWait_7, h71, ↓reduceIte]
  replay_to_site 5

private theorem wait7_branch {b : Bool} (h71 : p 71 = b) :
    ∃ steps, Seg kernel Assumptions.all L g steps 2145
      ((3432, Value.pred true) :: factsAt 2144 ⟨.mbarWait 7, w, p, x⟩)
      (if b then 2149 else 2148)
      (factsAt (if b then 2149 else 2148) ⟨.mbarWait 7, w, p, x⟩) := by
  refine ⟨2, replaySegment (V5.Cert.checkCodeTable_append Paths4.path_mbarWait_7_branch_ok
    Paths4.path_entry_487_ok) ?_⟩
  intro R cf
  cases b <;> refine ⟨?_, ?_, ?_⟩
  case false.refine_2 =>
    apply V5.Cert.execPath_step rfl
    · rfl
    · apply V5.Cert.execPath_step rfl
      · exact V5.Cert.execInstr_guarded_false rfl
          (congrArg (fun b => some (Value.pred b)) h71) rfl
      · rfl
  case true.refine_2 =>
    apply V5.Cert.execPath_step rfl
    · rfl
    · apply V5.Cert.execPath_step rfl
      · exact V5.Cert.execInstr_guarded_take rfl
          (congrArg (fun b => some (Value.pred b)) h71) rfl rfl
      · rfl
  all_goals
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    holds_facts <;> rfl

theorem stepAt_mbarWait_7 : (codeFrom L g d0).StepAt ⟨.mbarWait 7, w, p, x⟩ := by
  ev_wait _ (by
    intro ok
    cases ok
    · replay_poll_path Paths4.path_mbarWait_7_branch_ok Paths4.path_entry_486_ok
    · simp only [after_mbarWait_7, ↓reduceIte]
      refine Local.iteD (fun h71 => ?_) (fun h71 => ?_)
      · exact Local.cut (wait7_branch w p x h71)
          (Local.cut (wait7_addresses w p x h71) (Local.cut (wait7_offsets w p x h71) (by
            simpa only [after_mbarWait_7, h71, ↓reduceIte] using
              (wait7_finish (L := L) (g := g) (d0 := d0) w p x h71))))
      · exact Local.site (wait7_branch w p x h71) rfl rfl trivial)
    trans [next_mbarWait_7]

theorem stepAt_mbarWait_8 : (codeFrom L g d0).StepAt ⟨.mbarWait 8, w, p, x⟩ := by
  ev_wait _ (by
    intro ok
    cases ok
    · replay_poll_path Paths4.path_mbarWait_8_branch_ok Paths4.path_entry_490_ok
    · simp only [after_mbarWait_8, ↓reduceIte]
      replay_poll_path Paths4.path_mbarWait_8_branch_ok Paths4.path_entry_491_ok)
    trans [next_mbarWait_8]

theorem stepAt_matrixLoad_0 : (codeFrom L g d0).StepAt ⟨.matrixLoad 0, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2194), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 0 bs, w, p, x⟩))
    (cert_code% 2194) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_0, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_0, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_0 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx 0
    row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2194), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2194) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2195
        (factsAt 2195 ⟨.matrixLoadMx 0 row, w, p, (valueEx x ([1162, 1163, 1164, 1165].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1162, 1163, 1164, 1165]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2195
        (factsAt 2195 ⟨.matrixLoadMx 0 row, w, p,
              (valueEx x ([1162, 1163, 1164, 1165].zip vs))⟩) 2196
        (facts (after_matrixLoadMx_0 L g ⟨.matrixLoadMx 0 row, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_0 L g ⟨.matrixLoadMx 0 row, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_0, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_0, hf']

theorem stepAt_matrixLoad_1 : (codeFrom L g d0).StepAt ⟨.matrixLoad 1, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2196), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 1 bs, w, p, x⟩))
    (cert_code% 2196) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_1, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_1, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_1 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx 1
    row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2196), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2196) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2197
        (factsAt 2197 ⟨.matrixLoadMx 1 row, w, p, (valueEx x ([1171, 1172, 1173, 1174].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1171, 1172, 1173, 1174]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_1 L g ⟨.matrixLoadMx 1 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_1, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_1, hf']

theorem stepAt_matrixLoad_2 : (codeFrom L g d0).StepAt ⟨.matrixLoad 2, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2197), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 2 bs, w, p, x⟩))
    (cert_code% 2197) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_2, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_2, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_2 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx 2
    row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2197), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2197) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2198
        (factsAt 2198 ⟨.matrixLoadMx 2 row, w, p, (valueEx x ([1166, 1167, 1169, 1170].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1166, 1167, 1169, 1170]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_2 L g ⟨.matrixLoadMx 2 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_2, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_2, hf']

theorem stepAt_matrixLoad_3 : (codeFrom L g d0).StepAt ⟨.matrixLoad 3, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2198), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 3 bs, w, p, x⟩))
    (cert_code% 2198) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_3, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_3, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_3 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx 3
    row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2198), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2198) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2199
        (factsAt 2199 ⟨.matrixLoadMx 3 row, w, p, (valueEx x ([1178, 1179, 1180, 1181].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1178, 1179, 1180, 1181]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2199
        (factsAt 2199 ⟨.matrixLoadMx 3 row, w, p,
              (valueEx x ([1178, 1179, 1180, 1181].zip vs))⟩) 2200
        (facts (after_matrixLoadMx_3 L g ⟨.matrixLoadMx 3 row, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_3 L g ⟨.matrixLoadMx 3 row, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_3, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_3, hf']

theorem stepAt_warpMma_3 : (codeFrom L g d0).StepAt ⟨.warpMma 3, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2203), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2203) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2204
        (factsAt 2204 ⟨.warpMma 3, w, p, (valueEx x ([1206, 1207, 1208, 1209].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1206, 1207, 1208, 1209]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2204
        (factsAt 2204 ⟨.warpMma 3, w, p, (valueEx x ([1206, 1207, 1208, 1209].zip vs))⟩) 2205
        (facts (after_warpMma_3 L g ⟨.warpMma 3, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0) (d' := (after_warpMma_3 L g ⟨.warpMma 3, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_warpMma_3, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_warpMma_3, hf']

theorem stepAt_matrixLoad_4 : (codeFrom L g d0).StepAt ⟨.matrixLoad 4, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2205), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 4 bs, w, p, x⟩))
    (cert_code% 2205) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_4, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_4, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_4 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx 4
    row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2205), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2205) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2206
        (factsAt 2206 ⟨.matrixLoadMx 4 row, w, p, (valueEx x ([1182, 1183, 1184, 1185].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1182, 1183, 1184, 1185]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2206
        (factsAt 2206 ⟨.matrixLoadMx 4 row, w, p,
              (valueEx x ([1182, 1183, 1184, 1185].zip vs))⟩) 2207
        (facts (after_matrixLoadMx_4 L g ⟨.matrixLoadMx 4 row, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_4 L g ⟨.matrixLoadMx 4 row, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_4, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_4, hf']

theorem stepAt_matrixLoad_5 : (codeFrom L g d0).StepAt ⟨.matrixLoad 5, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2207), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 5 bs, w, p, x⟩))
    (cert_code% 2207) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_5, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_5, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_5 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx 5
    row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2207), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2207) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2208
        (factsAt 2208 ⟨.matrixLoadMx 5 row, w, p, (valueEx x ([1198, 1199, 1200, 1201].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1198, 1199, 1200, 1201]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_5 L g ⟨.matrixLoadMx 5 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_5, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_5, hf']

theorem stepAt_matrixLoad_6 : (codeFrom L g d0).StepAt ⟨.matrixLoad 6, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2208), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 6 bs, w, p, x⟩))
    (cert_code% 2208) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_6, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_6, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_6 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx 6
    row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2208), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2208) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2209
        (factsAt 2209 ⟨.matrixLoadMx 6 row, w, p, (valueEx x ([1186, 1187, 1192, 1193].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1186, 1187, 1192, 1193]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_6 L g ⟨.matrixLoadMx 6 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_6, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_6, hf']

theorem stepAt_matrixLoad_7 : (codeFrom L g d0).StepAt ⟨.matrixLoad 7, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2213), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 7 bs, w, p, x⟩))
    (cert_code% 2213) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_7, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_7, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_7 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx 7
    row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2213), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2213) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2214
        (factsAt 2214 ⟨.matrixLoadMx 7 row, w, p, (valueEx x ([1213, 1214, 1219, 1220].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1213, 1214, 1219, 1220]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_7 L g ⟨.matrixLoadMx 7 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_7, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_7, hf']

theorem stepAt_warpMma_11 : (codeFrom L g d0).StepAt ⟨.warpMma 11, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2217), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2217) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2218
        (factsAt 2218 ⟨.warpMma 11, w, p, (valueEx x ([1257, 1258, 1259, 1260].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1257, 1258, 1259, 1260]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2218
        (factsAt 2218 ⟨.warpMma 11, w, p, (valueEx x ([1257, 1258, 1259, 1260].zip vs))⟩) 2219
        (facts (after_warpMma_11 L g ⟨.warpMma 11, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0) (d' := (after_warpMma_11 L g ⟨.warpMma 11, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_warpMma_11, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_warpMma_11, hf']

theorem stepAt_matrixLoad_8 : (codeFrom L g d0).StepAt ⟨.matrixLoad 8, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2219), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 8 bs, w, p, x⟩))
    (cert_code% 2219) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_8, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_8, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_8 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx 8
    row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2219), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2219) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2220
        (factsAt 2220 ⟨.matrixLoadMx 8 row, w, p, (valueEx x ([1233, 1234, 1235, 1236].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1233, 1234, 1235, 1236]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2220
        (factsAt 2220 ⟨.matrixLoadMx 8 row, w, p,
              (valueEx x ([1233, 1234, 1235, 1236].zip vs))⟩) 2221
        (facts (after_matrixLoadMx_8 L g ⟨.matrixLoadMx 8 row, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_8 L g ⟨.matrixLoadMx 8 row, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_8, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_8, hf']

theorem stepAt_matrixLoad_9 : (codeFrom L g d0).StepAt ⟨.matrixLoad 9, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2221), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 9 bs, w, p, x⟩))
    (cert_code% 2221) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_9, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_9, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_9 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx 9
    row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2221), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2221) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2222
        (factsAt 2222 ⟨.matrixLoadMx 9 row, w, p, (valueEx x ([1249, 1250, 1251, 1252].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1249, 1250, 1251, 1252]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_9 L g ⟨.matrixLoadMx 9 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_9, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_9, hf']

theorem stepAt_matrixLoad_10 : (codeFrom L g d0).StepAt ⟨.matrixLoad 10, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2222), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 10 bs, w, p, x⟩))
    (cert_code% 2222) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_10, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_10, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
