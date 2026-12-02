-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashKdaFwd.Proof.Ref.TileCarryRunProofsV5
import Kernels.FlashKdaFwd.Proof.Ref.FirstCarryRunProofsV5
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
import Tactics.KernelRfl

public section

/-! # Carry event step obligations -/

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

theorem stepAt_load_64 : (codeFrom L g d0).StepAt ⟨.load 64, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 930), rfl, trivial⟩) ?_
  refine step_load_x (r := 2180) (cert_code% 930) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 931 (factsAt 931 ⟨.load 64, w, p, (valueEx x [(2180, v)])⟩) :=
      hu.mono (holds_after (ds := [2180]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 931) (liveT := Ref.live 935)
      Rules.rulesFrame (Run.r931_run L g (valueOf ⟨.load 64, w, p, (valueEx x [(2180, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_64 L g ⟨.load 64, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_64, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_64, hf']

theorem stepAt_load_65 : (codeFrom L g d0).StepAt ⟨.load 65, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 935), rfl, trivial⟩) ?_
  refine step_load_x (r := 2179) (cert_code% 935) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 936 (factsAt 936 ⟨.load 65, w, p, (valueEx x [(2179, v)])⟩) :=
      hu.mono (holds_after (ds := [2179]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 936) (liveT := Ref.live 940)
      Rules.rulesFrame (Run.r936_run L g (valueOf ⟨.load 65, w, p, (valueEx x [(2179, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_65 L g ⟨.load 65, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_65, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_65, hf']

theorem stepAt_load_66 : (codeFrom L g d0).StepAt ⟨.load 66, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 940), rfl, trivial⟩) ?_
  refine step_load_x (r := 2178) (cert_code% 940) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 941 (factsAt 941 ⟨.load 66, w, p, (valueEx x [(2178, v)])⟩) :=
      hu.mono (holds_after (ds := [2178]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 941) (liveT := Ref.live 945)
      Rules.rulesFrame (Run.r941_run L g (valueOf ⟨.load 66, w, p, (valueEx x [(2178, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_66 L g ⟨.load 66, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_66, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_66, hf']

theorem stepAt_load_67 : (codeFrom L g d0).StepAt ⟨.load 67, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 945), rfl, trivial⟩) ?_
  refine step_load_x (r := 2177) (cert_code% 945) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 946 (factsAt 946 ⟨.load 67, w, p, (valueEx x [(2177, v)])⟩) :=
      hu.mono (holds_after (ds := [2177]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 946) (liveT := Ref.live 950)
      Rules.rulesFrame (Run.r946_run L g (valueOf ⟨.load 67, w, p, (valueEx x [(2177, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_67 L g ⟨.load 67, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_67, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_67, hf']

theorem stepAt_load_68 : (codeFrom L g d0).StepAt ⟨.load 68, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 950), rfl, trivial⟩) ?_
  refine step_load_x (r := 2176) (cert_code% 950) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 951 (factsAt 951 ⟨.load 68, w, p, (valueEx x [(2176, v)])⟩) :=
      hu.mono (holds_after (ds := [2176]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 951) (liveT := Ref.live 955)
      Rules.rulesFrame (Run.r951_run L g (valueOf ⟨.load 68, w, p, (valueEx x [(2176, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_68 L g ⟨.load 68, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_68, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_68, hf']

theorem stepAt_load_69 : (codeFrom L g d0).StepAt ⟨.load 69, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 955), rfl, trivial⟩) ?_
  refine step_load_x (r := 2175) (cert_code% 955) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 956 (factsAt 956 ⟨.load 69, w, p, (valueEx x [(2175, v)])⟩) :=
      hu.mono (holds_after (ds := [2175]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 956) (liveT := Ref.live 960)
      Rules.rulesFrame (Run.r956_run L g (valueOf ⟨.load 69, w, p, (valueEx x [(2175, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_69 L g ⟨.load 69, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_69, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_69, hf']

theorem stepAt_load_70 : (codeFrom L g d0).StepAt ⟨.load 70, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 960), rfl, trivial⟩) ?_
  refine step_load_x (r := 2174) (cert_code% 960) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 961 (factsAt 961 ⟨.load 70, w, p, (valueEx x [(2174, v)])⟩) :=
      hu.mono (holds_after (ds := [2174]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 961) (liveT := Ref.live 965)
      Rules.rulesFrame (Run.r961_run L g (valueOf ⟨.load 70, w, p, (valueEx x [(2174, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_70 L g ⟨.load 70, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_70, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_70, hf']

theorem stepAt_load_71 : (codeFrom L g d0).StepAt ⟨.load 71, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 965), rfl, trivial⟩) ?_
  refine step_load_x (r := 2173) (cert_code% 965) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 966 (factsAt 966 ⟨.load 71, w, p, (valueEx x [(2173, v)])⟩) :=
      hu.mono (holds_after (ds := [2173]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 966) (liveT := Ref.live 970)
      Rules.rulesFrame (Run.r966_run L g (valueOf ⟨.load 71, w, p, (valueEx x [(2173, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_71 L g ⟨.load 71, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_71, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_71, hf']

theorem stepAt_load_72 : (codeFrom L g d0).StepAt ⟨.load 72, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 970), rfl, trivial⟩) ?_
  refine step_load_x (r := 2172) (cert_code% 970) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 971 (factsAt 971 ⟨.load 72, w, p, (valueEx x [(2172, v)])⟩) :=
      hu.mono (holds_after (ds := [2172]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 971) (liveT := Ref.live 975)
      Rules.rulesFrame (Run.r971_run L g (valueOf ⟨.load 72, w, p, (valueEx x [(2172, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_72 L g ⟨.load 72, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_72, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_72, hf']

theorem stepAt_load_73 : (codeFrom L g d0).StepAt ⟨.load 73, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 975), rfl, trivial⟩) ?_
  refine step_load_x (r := 2171) (cert_code% 975) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 976 (factsAt 976 ⟨.load 73, w, p, (valueEx x [(2171, v)])⟩) :=
      hu.mono (holds_after (ds := [2171]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 976) (liveT := Ref.live 980)
      Rules.rulesFrame (Run.r976_run L g (valueOf ⟨.load 73, w, p, (valueEx x [(2171, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_73 L g ⟨.load 73, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_73, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_73, hf']

theorem stepAt_load_74 : (codeFrom L g d0).StepAt ⟨.load 74, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 980), rfl, trivial⟩) ?_
  refine step_load_x (r := 2170) (cert_code% 980) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 981 (factsAt 981 ⟨.load 74, w, p, (valueEx x [(2170, v)])⟩) :=
      hu.mono (holds_after (ds := [2170]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 981) (liveT := Ref.live 985)
      Rules.rulesFrame (Run.r981_run L g (valueOf ⟨.load 74, w, p, (valueEx x [(2170, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_74 L g ⟨.load 74, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_74, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_74, hf']

theorem stepAt_load_75 : (codeFrom L g d0).StepAt ⟨.load 75, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 985), rfl, trivial⟩) ?_
  refine step_load_x (r := 2169) (cert_code% 985) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 986 (factsAt 986 ⟨.load 75, w, p, (valueEx x [(2169, v)])⟩) :=
      hu.mono (holds_after (ds := [2169]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 986) (liveT := Ref.live 990)
      Rules.rulesFrame (Run.r986_run L g (valueOf ⟨.load 75, w, p, (valueEx x [(2169, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_75 L g ⟨.load 75, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_75, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_75, hf']

theorem stepAt_load_76 : (codeFrom L g d0).StepAt ⟨.load 76, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 990), rfl, trivial⟩) ?_
  refine step_load_x (r := 2168) (cert_code% 990) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 991 (factsAt 991 ⟨.load 76, w, p, (valueEx x [(2168, v)])⟩) :=
      hu.mono (holds_after (ds := [2168]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 991) (liveT := Ref.live 995)
      Rules.rulesFrame (Run.r991_run L g (valueOf ⟨.load 76, w, p, (valueEx x [(2168, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_76 L g ⟨.load 76, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_76, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_76, hf']

theorem stepAt_load_77 : (codeFrom L g d0).StepAt ⟨.load 77, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 995), rfl, trivial⟩) ?_
  refine step_load_x (r := 2167) (cert_code% 995) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 996 (factsAt 996 ⟨.load 77, w, p, (valueEx x [(2167, v)])⟩) :=
      hu.mono (holds_after (ds := [2167]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 996) (liveT := Ref.live 1000)
      Rules.rulesFrame (Run.r996_run L g (valueOf ⟨.load 77, w, p, (valueEx x [(2167, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_77 L g ⟨.load 77, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_77, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_77, hf']

theorem stepAt_load_78 : (codeFrom L g d0).StepAt ⟨.load 78, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1000), rfl, trivial⟩) ?_
  refine step_load_x (r := 2166) (cert_code% 1000) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1001 (factsAt 1001 ⟨.load 78, w, p, (valueEx x [(2166, v)])⟩) :=
      hu.mono (holds_after (ds := [2166]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1001) (liveT := Ref.live 1005)
      Rules.rulesFrame (Run.r1001_run L g (valueOf ⟨.load 78, w, p, (valueEx x [(2166, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_78 L g ⟨.load 78, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_78, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_78, hf']

theorem stepAt_load_79 : (codeFrom L g d0).StepAt ⟨.load 79, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1005), rfl, trivial⟩) ?_
  refine step_load_x (r := 2165) (cert_code% 1005) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1006 (factsAt 1006 ⟨.load 79, w, p, (valueEx x [(2165, v)])⟩) :=
      hu.mono (holds_after (ds := [2165]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1006) (liveT := Ref.live 1010)
      Rules.rulesFrame (Run.r1006_run L g (valueOf ⟨.load 79, w, p, (valueEx x [(2165, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_79 L g ⟨.load 79, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_79, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_79, hf']

theorem stepAt_load_80 : (codeFrom L g d0).StepAt ⟨.load 80, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1010), rfl, trivial⟩) ?_
  refine step_load_x (r := 2164) (cert_code% 1010) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1011 (factsAt 1011 ⟨.load 80, w, p, (valueEx x [(2164, v)])⟩) :=
      hu.mono (holds_after (ds := [2164]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1011) (liveT := Ref.live 1015)
      Rules.rulesFrame (Run.r1011_run L g (valueOf ⟨.load 80, w, p, (valueEx x [(2164, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_80 L g ⟨.load 80, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_80, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_80, hf']

theorem stepAt_load_81 : (codeFrom L g d0).StepAt ⟨.load 81, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1015), rfl, trivial⟩) ?_
  refine step_load_x (r := 2163) (cert_code% 1015) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1016 (factsAt 1016 ⟨.load 81, w, p, (valueEx x [(2163, v)])⟩) :=
      hu.mono (holds_after (ds := [2163]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1016) (liveT := Ref.live 1020)
      Rules.rulesFrame (Run.r1016_run L g (valueOf ⟨.load 81, w, p, (valueEx x [(2163, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_81 L g ⟨.load 81, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_81, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_81, hf']

theorem stepAt_load_82 : (codeFrom L g d0).StepAt ⟨.load 82, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1020), rfl, trivial⟩) ?_
  refine step_load_x (r := 2162) (cert_code% 1020) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1021 (factsAt 1021 ⟨.load 82, w, p, (valueEx x [(2162, v)])⟩) :=
      hu.mono (holds_after (ds := [2162]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1021) (liveT := Ref.live 1025)
      Rules.rulesFrame (Run.r1021_run L g (valueOf ⟨.load 82, w, p, (valueEx x [(2162, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_82 L g ⟨.load 82, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_82, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_82, hf']

theorem stepAt_load_83 : (codeFrom L g d0).StepAt ⟨.load 83, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1025), rfl, trivial⟩) ?_
  refine step_load_x (r := 2161) (cert_code% 1025) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1026 (factsAt 1026 ⟨.load 83, w, p, (valueEx x [(2161, v)])⟩) :=
      hu.mono (holds_after (ds := [2161]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1026) (liveT := Ref.live 1030)
      Rules.rulesFrame (Run.r1026_run L g (valueOf ⟨.load 83, w, p, (valueEx x [(2161, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_83 L g ⟨.load 83, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_83, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_83, hf']

theorem stepAt_load_84 : (codeFrom L g d0).StepAt ⟨.load 84, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1030), rfl, trivial⟩) ?_
  refine step_load_x (r := 2160) (cert_code% 1030) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1031 (factsAt 1031 ⟨.load 84, w, p, (valueEx x [(2160, v)])⟩) :=
      hu.mono (holds_after (ds := [2160]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1031) (liveT := Ref.live 1035)
      Rules.rulesFrame (Run.r1031_run L g (valueOf ⟨.load 84, w, p, (valueEx x [(2160, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_84 L g ⟨.load 84, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_84, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_84, hf']

theorem stepAt_load_85 : (codeFrom L g d0).StepAt ⟨.load 85, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1035), rfl, trivial⟩) ?_
  refine step_load_x (r := 2159) (cert_code% 1035) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1036 (factsAt 1036 ⟨.load 85, w, p, (valueEx x [(2159, v)])⟩) :=
      hu.mono (holds_after (ds := [2159]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1036) (liveT := Ref.live 1040)
      Rules.rulesFrame (Run.r1036_run L g (valueOf ⟨.load 85, w, p, (valueEx x [(2159, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_85 L g ⟨.load 85, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_85, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_85, hf']

theorem stepAt_load_86 : (codeFrom L g d0).StepAt ⟨.load 86, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1040), rfl, trivial⟩) ?_
  refine step_load_x (r := 2158) (cert_code% 1040) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1041 (factsAt 1041 ⟨.load 86, w, p, (valueEx x [(2158, v)])⟩) :=
      hu.mono (holds_after (ds := [2158]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1041) (liveT := Ref.live 1045)
      Rules.rulesFrame (Run.r1041_run L g (valueOf ⟨.load 86, w, p, (valueEx x [(2158, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_86 L g ⟨.load 86, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_86, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_86, hf']

theorem stepAt_load_87 : (codeFrom L g d0).StepAt ⟨.load 87, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1045), rfl, trivial⟩) ?_
  refine step_load_x (r := 2157) (cert_code% 1045) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1046 (factsAt 1046 ⟨.load 87, w, p, (valueEx x [(2157, v)])⟩) :=
      hu.mono (holds_after (ds := [2157]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1046) (liveT := Ref.live 1050)
      Rules.rulesFrame (Run.r1046_run L g (valueOf ⟨.load 87, w, p, (valueEx x [(2157, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_87 L g ⟨.load 87, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_87, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_87, hf']

theorem stepAt_load_88 : (codeFrom L g d0).StepAt ⟨.load 88, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1050), rfl, trivial⟩) ?_
  refine step_load_x (r := 2156) (cert_code% 1050) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1051 (factsAt 1051 ⟨.load 88, w, p, (valueEx x [(2156, v)])⟩) :=
      hu.mono (holds_after (ds := [2156]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1051) (liveT := Ref.live 1055)
      Rules.rulesFrame (Run.r1051_run L g (valueOf ⟨.load 88, w, p, (valueEx x [(2156, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_88 L g ⟨.load 88, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_88, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_88, hf']

theorem stepAt_load_89 : (codeFrom L g d0).StepAt ⟨.load 89, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1055), rfl, trivial⟩) ?_
  refine step_load_x (r := 2155) (cert_code% 1055) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1056 (factsAt 1056 ⟨.load 89, w, p, (valueEx x [(2155, v)])⟩) :=
      hu.mono (holds_after (ds := [2155]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1056) (liveT := Ref.live 1060)
      Rules.rulesFrame (Run.r1056_run L g (valueOf ⟨.load 89, w, p, (valueEx x [(2155, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_89 L g ⟨.load 89, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_89, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_89, hf']

theorem stepAt_load_90 : (codeFrom L g d0).StepAt ⟨.load 90, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1060), rfl, trivial⟩) ?_
  refine step_load_x (r := 2154) (cert_code% 1060) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1061 (factsAt 1061 ⟨.load 90, w, p, (valueEx x [(2154, v)])⟩) :=
      hu.mono (holds_after (ds := [2154]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1061) (liveT := Ref.live 1065)
      Rules.rulesFrame (Run.r1061_run L g (valueOf ⟨.load 90, w, p, (valueEx x [(2154, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_90 L g ⟨.load 90, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_90, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_90, hf']

theorem stepAt_load_91 : (codeFrom L g d0).StepAt ⟨.load 91, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1065), rfl, trivial⟩) ?_
  refine step_load_x (r := 2153) (cert_code% 1065) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1066 (factsAt 1066 ⟨.load 91, w, p, (valueEx x [(2153, v)])⟩) :=
      hu.mono (holds_after (ds := [2153]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1066) (liveT := Ref.live 1070)
      Rules.rulesFrame (Run.r1066_run L g (valueOf ⟨.load 91, w, p, (valueEx x [(2153, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_91 L g ⟨.load 91, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_91, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_91, hf']

theorem stepAt_load_92 : (codeFrom L g d0).StepAt ⟨.load 92, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1070), rfl, trivial⟩) ?_
  refine step_load_x (r := 2152) (cert_code% 1070) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1071 (factsAt 1071 ⟨.load 92, w, p, (valueEx x [(2152, v)])⟩) :=
      hu.mono (holds_after (ds := [2152]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1071) (liveT := Ref.live 1075)
      Rules.rulesFrame (Run.r1071_run L g (valueOf ⟨.load 92, w, p, (valueEx x [(2152, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_92 L g ⟨.load 92, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_92, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_92, hf']

theorem stepAt_load_93 : (codeFrom L g d0).StepAt ⟨.load 93, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1075), rfl, trivial⟩) ?_
  refine step_load_x (r := 2151) (cert_code% 1075) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1076 (factsAt 1076 ⟨.load 93, w, p, (valueEx x [(2151, v)])⟩) :=
      hu.mono (holds_after (ds := [2151]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1076) (liveT := Ref.live 1080)
      Rules.rulesFrame (Run.r1076_run L g (valueOf ⟨.load 93, w, p, (valueEx x [(2151, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_93 L g ⟨.load 93, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_93, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_93, hf']

theorem stepAt_load_94 : (codeFrom L g d0).StepAt ⟨.load 94, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1080), rfl, trivial⟩) ?_
  refine step_load_x (r := 2150) (cert_code% 1080) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1081 (factsAt 1081 ⟨.load 94, w, p, (valueEx x [(2150, v)])⟩) :=
      hu.mono (holds_after (ds := [2150]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1081) (liveT := Ref.live 1085)
      Rules.rulesFrame (Run.r1081_run L g (valueOf ⟨.load 94, w, p, (valueEx x [(2150, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_94 L g ⟨.load 94, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_94, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_94, hf']

theorem stepAt_load_95 : (codeFrom L g d0).StepAt ⟨.load 95, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1085), rfl, trivial⟩) ?_
  refine step_load_x (r := 2149) (cert_code% 1085) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1086 (factsAt 1086 ⟨.load 95, w, p, (valueEx x [(2149, v)])⟩) :=
      hu.mono (holds_after (ds := [2149]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1086) (liveT := Ref.live 1090)
      Rules.rulesFrame (Run.r1086_run L g (valueOf ⟨.load 95, w, p, (valueEx x [(2149, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_95 L g ⟨.load 95, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_95, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_95, hf']

theorem stepAt_load_96 : (codeFrom L g d0).StepAt ⟨.load 96, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1090), rfl, trivial⟩) ?_
  refine step_load_x (r := 2148) (cert_code% 1090) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1091 (factsAt 1091 ⟨.load 96, w, p, (valueEx x [(2148, v)])⟩) :=
      hu.mono (holds_after (ds := [2148]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1091) (liveT := Ref.live 1095)
      Rules.rulesFrame (Run.r1091_run L g (valueOf ⟨.load 96, w, p, (valueEx x [(2148, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_96 L g ⟨.load 96, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_96, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_96, hf']

theorem stepAt_load_97 : (codeFrom L g d0).StepAt ⟨.load 97, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1095), rfl, trivial⟩) ?_
  refine step_load_x (r := 2147) (cert_code% 1095) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1096 (factsAt 1096 ⟨.load 97, w, p, (valueEx x [(2147, v)])⟩) :=
      hu.mono (holds_after (ds := [2147]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1096) (liveT := Ref.live 1100)
      Rules.rulesFrame (Run.r1096_run L g (valueOf ⟨.load 97, w, p, (valueEx x [(2147, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_97 L g ⟨.load 97, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_97, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_97, hf']

theorem stepAt_load_98 : (codeFrom L g d0).StepAt ⟨.load 98, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1100), rfl, trivial⟩) ?_
  refine step_load_x (r := 2146) (cert_code% 1100) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1101 (factsAt 1101 ⟨.load 98, w, p, (valueEx x [(2146, v)])⟩) :=
      hu.mono (holds_after (ds := [2146]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1101) (liveT := Ref.live 1105)
      Rules.rulesFrame (Run.r1101_run L g (valueOf ⟨.load 98, w, p, (valueEx x [(2146, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_98 L g ⟨.load 98, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_98, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_98, hf']

theorem stepAt_load_99 : (codeFrom L g d0).StepAt ⟨.load 99, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1105), rfl, trivial⟩) ?_
  refine step_load_x (r := 2145) (cert_code% 1105) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1106 (factsAt 1106 ⟨.load 99, w, p, (valueEx x [(2145, v)])⟩) :=
      hu.mono (holds_after (ds := [2145]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1106) (liveT := Ref.live 1110)
      Rules.rulesFrame (Run.r1106_run L g (valueOf ⟨.load 99, w, p, (valueEx x [(2145, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_99 L g ⟨.load 99, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_99, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_99, hf']

theorem stepAt_load_100 : (codeFrom L g d0).StepAt ⟨.load 100, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1110), rfl, trivial⟩) ?_
  refine step_load_x (r := 2144) (cert_code% 1110) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1111 (factsAt 1111 ⟨.load 100, w, p, (valueEx x [(2144, v)])⟩) :=
      hu.mono (holds_after (ds := [2144]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1111) (liveT := Ref.live 1115)
      Rules.rulesFrame (Run.r1111_run L g (valueOf ⟨.load 100, w, p, (valueEx x [(2144, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_100 L g ⟨.load 100, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_100, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_100, hf']

theorem stepAt_load_101 : (codeFrom L g d0).StepAt ⟨.load 101, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1115), rfl, trivial⟩) ?_
  refine step_load_x (r := 2143) (cert_code% 1115) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1116 (factsAt 1116 ⟨.load 101, w, p, (valueEx x [(2143, v)])⟩) :=
      hu.mono (holds_after (ds := [2143]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1116) (liveT := Ref.live 1120)
      Rules.rulesFrame (Run.r1116_run L g (valueOf ⟨.load 101, w, p, (valueEx x [(2143, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_101 L g ⟨.load 101, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_101, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_101, hf']

theorem stepAt_load_102 : (codeFrom L g d0).StepAt ⟨.load 102, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1120), rfl, trivial⟩) ?_
  refine step_load_x (r := 2142) (cert_code% 1120) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1121 (factsAt 1121 ⟨.load 102, w, p, (valueEx x [(2142, v)])⟩) :=
      hu.mono (holds_after (ds := [2142]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1121) (liveT := Ref.live 1125)
      Rules.rulesFrame (Run.r1121_run L g (valueOf ⟨.load 102, w, p, (valueEx x [(2142, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_102 L g ⟨.load 102, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_102, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_102, hf']

theorem stepAt_load_103 : (codeFrom L g d0).StepAt ⟨.load 103, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1125), rfl, trivial⟩) ?_
  refine step_load_x (r := 2141) (cert_code% 1125) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1126 (factsAt 1126 ⟨.load 103, w, p, (valueEx x [(2141, v)])⟩) :=
      hu.mono (holds_after (ds := [2141]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1126) (liveT := Ref.live 1130)
      Rules.rulesFrame (Run.r1126_run L g (valueOf ⟨.load 103, w, p, (valueEx x [(2141, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_103 L g ⟨.load 103, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_103, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_103, hf']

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

theorem stepAt_load_104 : (codeFrom L g d0).StepAt ⟨.load 104, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1130), rfl, trivial⟩) ?_
  refine step_load_x (r := 2140) (cert_code% 1130) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1131 (factsAt 1131 ⟨.load 104, w, p, (valueEx x [(2140, v)])⟩) :=
      hu.mono (holds_after (ds := [2140]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1131) (liveT := Ref.live 1135)
      Rules.rulesFrame (Run.r1131_run L g (valueOf ⟨.load 104, w, p, (valueEx x [(2140, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_104 L g ⟨.load 104, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_104, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_104, hf']

theorem stepAt_load_105 : (codeFrom L g d0).StepAt ⟨.load 105, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1135), rfl, trivial⟩) ?_
  refine step_load_x (r := 2139) (cert_code% 1135) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1136 (factsAt 1136 ⟨.load 105, w, p, (valueEx x [(2139, v)])⟩) :=
      hu.mono (holds_after (ds := [2139]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1136) (liveT := Ref.live 1140)
      Rules.rulesFrame (Run.r1136_run L g (valueOf ⟨.load 105, w, p, (valueEx x [(2139, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_105 L g ⟨.load 105, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_105, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_105, hf']

theorem stepAt_load_106 : (codeFrom L g d0).StepAt ⟨.load 106, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1140), rfl, trivial⟩) ?_
  refine step_load_x (r := 2138) (cert_code% 1140) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1141 (factsAt 1141 ⟨.load 106, w, p, (valueEx x [(2138, v)])⟩) :=
      hu.mono (holds_after (ds := [2138]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1141) (liveT := Ref.live 1145)
      Rules.rulesFrame (Run.r1141_run L g (valueOf ⟨.load 106, w, p, (valueEx x [(2138, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_106 L g ⟨.load 106, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_106, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_106, hf']

theorem stepAt_load_107 : (codeFrom L g d0).StepAt ⟨.load 107, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1145), rfl, trivial⟩) ?_
  refine step_load_x (r := 2137) (cert_code% 1145) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1146 (factsAt 1146 ⟨.load 107, w, p, (valueEx x [(2137, v)])⟩) :=
      hu.mono (holds_after (ds := [2137]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1146) (liveT := Ref.live 1150)
      Rules.rulesFrame (Run.r1146_run L g (valueOf ⟨.load 107, w, p, (valueEx x [(2137, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_107 L g ⟨.load 107, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_107, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_107, hf']

theorem stepAt_load_108 : (codeFrom L g d0).StepAt ⟨.load 108, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1150), rfl, trivial⟩) ?_
  refine step_load_x (r := 2136) (cert_code% 1150) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1151 (factsAt 1151 ⟨.load 108, w, p, (valueEx x [(2136, v)])⟩) :=
      hu.mono (holds_after (ds := [2136]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1151) (liveT := Ref.live 1155)
      Rules.rulesFrame (Run.r1151_run L g (valueOf ⟨.load 108, w, p, (valueEx x [(2136, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_108 L g ⟨.load 108, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_108, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_108, hf']

theorem stepAt_load_109 : (codeFrom L g d0).StepAt ⟨.load 109, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1155), rfl, trivial⟩) ?_
  refine step_load_x (r := 2135) (cert_code% 1155) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1156 (factsAt 1156 ⟨.load 109, w, p, (valueEx x [(2135, v)])⟩) :=
      hu.mono (holds_after (ds := [2135]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1156) (liveT := Ref.live 1160)
      Rules.rulesFrame (Run.r1156_run L g (valueOf ⟨.load 109, w, p, (valueEx x [(2135, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_109 L g ⟨.load 109, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_109, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_109, hf']

theorem stepAt_load_110 : (codeFrom L g d0).StepAt ⟨.load 110, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1160), rfl, trivial⟩) ?_
  refine step_load_x (r := 2134) (cert_code% 1160) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1161 (factsAt 1161 ⟨.load 110, w, p, (valueEx x [(2134, v)])⟩) :=
      hu.mono (holds_after (ds := [2134]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1161) (liveT := Ref.live 1165)
      Rules.rulesFrame (Run.r1161_run L g (valueOf ⟨.load 110, w, p, (valueEx x [(2134, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_110 L g ⟨.load 110, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_110, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_110, hf']

theorem stepAt_load_111 : (codeFrom L g d0).StepAt ⟨.load 111, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1165), rfl, trivial⟩) ?_
  refine step_load_x (r := 2133) (cert_code% 1165) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1166 (factsAt 1166 ⟨.load 111, w, p, (valueEx x [(2133, v)])⟩) :=
      hu.mono (holds_after (ds := [2133]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1166) (liveT := Ref.live 1170)
      Rules.rulesFrame (Run.r1166_run L g (valueOf ⟨.load 111, w, p, (valueEx x [(2133, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_111 L g ⟨.load 111, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_111, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_111, hf']

theorem stepAt_load_112 : (codeFrom L g d0).StepAt ⟨.load 112, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1170), rfl, trivial⟩) ?_
  refine step_load_x (r := 2132) (cert_code% 1170) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1171 (factsAt 1171 ⟨.load 112, w, p, (valueEx x [(2132, v)])⟩) :=
      hu.mono (holds_after (ds := [2132]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1171) (liveT := Ref.live 1175)
      Rules.rulesFrame (Run.r1171_run L g (valueOf ⟨.load 112, w, p, (valueEx x [(2132, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_112 L g ⟨.load 112, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_112, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_112, hf']

theorem stepAt_load_113 : (codeFrom L g d0).StepAt ⟨.load 113, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1175), rfl, trivial⟩) ?_
  refine step_load_x (r := 2131) (cert_code% 1175) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1176 (factsAt 1176 ⟨.load 113, w, p, (valueEx x [(2131, v)])⟩) :=
      hu.mono (holds_after (ds := [2131]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1176) (liveT := Ref.live 1180)
      Rules.rulesFrame (Run.r1176_run L g (valueOf ⟨.load 113, w, p, (valueEx x [(2131, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_113 L g ⟨.load 113, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_113, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_113, hf']

theorem stepAt_load_114 : (codeFrom L g d0).StepAt ⟨.load 114, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1180), rfl, trivial⟩) ?_
  refine step_load_x (r := 2130) (cert_code% 1180) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1181 (factsAt 1181 ⟨.load 114, w, p, (valueEx x [(2130, v)])⟩) :=
      hu.mono (holds_after (ds := [2130]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1181) (liveT := Ref.live 1185)
      Rules.rulesFrame (Run.r1181_run L g (valueOf ⟨.load 114, w, p, (valueEx x [(2130, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_114 L g ⟨.load 114, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_114, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_114, hf']

theorem stepAt_load_115 : (codeFrom L g d0).StepAt ⟨.load 115, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1185), rfl, trivial⟩) ?_
  refine step_load_x (r := 2129) (cert_code% 1185) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1186 (factsAt 1186 ⟨.load 115, w, p, (valueEx x [(2129, v)])⟩) :=
      hu.mono (holds_after (ds := [2129]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1186) (liveT := Ref.live 1190)
      Rules.rulesFrame (Run.r1186_run L g (valueOf ⟨.load 115, w, p, (valueEx x [(2129, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_115 L g ⟨.load 115, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_115, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_115, hf']

theorem stepAt_load_116 : (codeFrom L g d0).StepAt ⟨.load 116, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1190), rfl, trivial⟩) ?_
  refine step_load_x (r := 2128) (cert_code% 1190) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1191 (factsAt 1191 ⟨.load 116, w, p, (valueEx x [(2128, v)])⟩) :=
      hu.mono (holds_after (ds := [2128]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1191) (liveT := Ref.live 1195)
      Rules.rulesFrame (Run.r1191_run L g (valueOf ⟨.load 116, w, p, (valueEx x [(2128, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_116 L g ⟨.load 116, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_116, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_116, hf']

theorem stepAt_load_117 : (codeFrom L g d0).StepAt ⟨.load 117, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1195), rfl, trivial⟩) ?_
  refine step_load_x (r := 2127) (cert_code% 1195) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1196 (factsAt 1196 ⟨.load 117, w, p, (valueEx x [(2127, v)])⟩) :=
      hu.mono (holds_after (ds := [2127]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1196) (liveT := Ref.live 1200)
      Rules.rulesFrame (Run.r1196_run L g (valueOf ⟨.load 117, w, p, (valueEx x [(2127, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_117 L g ⟨.load 117, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_117, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_117, hf']

theorem stepAt_load_118 : (codeFrom L g d0).StepAt ⟨.load 118, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1200), rfl, trivial⟩) ?_
  refine step_load_x (r := 2126) (cert_code% 1200) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1201 (factsAt 1201 ⟨.load 118, w, p, (valueEx x [(2126, v)])⟩) :=
      hu.mono (holds_after (ds := [2126]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1201) (liveT := Ref.live 1205)
      Rules.rulesFrame (Run.r1201_run L g (valueOf ⟨.load 118, w, p, (valueEx x [(2126, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_118 L g ⟨.load 118, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_118, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_118, hf']

theorem stepAt_load_119 : (codeFrom L g d0).StepAt ⟨.load 119, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1205), rfl, trivial⟩) ?_
  refine step_load_x (r := 2125) (cert_code% 1205) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1206 (factsAt 1206 ⟨.load 119, w, p, (valueEx x [(2125, v)])⟩) :=
      hu.mono (holds_after (ds := [2125]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1206) (liveT := Ref.live 1210)
      Rules.rulesFrame (Run.r1206_run L g (valueOf ⟨.load 119, w, p, (valueEx x [(2125, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_119 L g ⟨.load 119, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_119, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_119, hf']

theorem stepAt_load_120 : (codeFrom L g d0).StepAt ⟨.load 120, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1210), rfl, trivial⟩) ?_
  refine step_load_x (r := 2124) (cert_code% 1210) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1211 (factsAt 1211 ⟨.load 120, w, p, (valueEx x [(2124, v)])⟩) :=
      hu.mono (holds_after (ds := [2124]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1211) (liveT := Ref.live 1215)
      Rules.rulesFrame (Run.r1211_run L g (valueOf ⟨.load 120, w, p, (valueEx x [(2124, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_120 L g ⟨.load 120, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_120, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_120, hf']

theorem stepAt_load_121 : (codeFrom L g d0).StepAt ⟨.load 121, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1215), rfl, trivial⟩) ?_
  refine step_load_x (r := 2123) (cert_code% 1215) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1216 (factsAt 1216 ⟨.load 121, w, p, (valueEx x [(2123, v)])⟩) :=
      hu.mono (holds_after (ds := [2123]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1216) (liveT := Ref.live 1220)
      Rules.rulesFrame (Run.r1216_run L g (valueOf ⟨.load 121, w, p, (valueEx x [(2123, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_121 L g ⟨.load 121, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_121, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_121, hf']

theorem stepAt_load_122 : (codeFrom L g d0).StepAt ⟨.load 122, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1220), rfl, trivial⟩) ?_
  refine step_load_x (r := 2122) (cert_code% 1220) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1221 (factsAt 1221 ⟨.load 122, w, p, (valueEx x [(2122, v)])⟩) :=
      hu.mono (holds_after (ds := [2122]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1221) (liveT := Ref.live 1225)
      Rules.rulesFrame (Run.r1221_run L g (valueOf ⟨.load 122, w, p, (valueEx x [(2122, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_122 L g ⟨.load 122, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_122, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_122, hf']

theorem stepAt_load_123 : (codeFrom L g d0).StepAt ⟨.load 123, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1225), rfl, trivial⟩) ?_
  refine step_load_x (r := 2121) (cert_code% 1225) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1226 (factsAt 1226 ⟨.load 123, w, p, (valueEx x [(2121, v)])⟩) :=
      hu.mono (holds_after (ds := [2121]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1226) (liveT := Ref.live 1230)
      Rules.rulesFrame (Run.r1226_run L g (valueOf ⟨.load 123, w, p, (valueEx x [(2121, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_123 L g ⟨.load 123, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_123, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_123, hf']

theorem stepAt_load_124 : (codeFrom L g d0).StepAt ⟨.load 124, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1230), rfl, trivial⟩) ?_
  refine step_load_x (r := 2120) (cert_code% 1230) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1231 (factsAt 1231 ⟨.load 124, w, p, (valueEx x [(2120, v)])⟩) :=
      hu.mono (holds_after (ds := [2120]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1231) (liveT := Ref.live 1235)
      Rules.rulesFrame (Run.r1231_run L g (valueOf ⟨.load 124, w, p, (valueEx x [(2120, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_124 L g ⟨.load 124, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_124, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_124, hf']

theorem stepAt_load_125 : (codeFrom L g d0).StepAt ⟨.load 125, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1235), rfl, trivial⟩) ?_
  refine step_load_x (r := 2119) (cert_code% 1235) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1236 (factsAt 1236 ⟨.load 125, w, p, (valueEx x [(2119, v)])⟩) :=
      hu.mono (holds_after (ds := [2119]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1236) (liveT := Ref.live 1240)
      Rules.rulesFrame (Run.r1236_run L g (valueOf ⟨.load 125, w, p, (valueEx x [(2119, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_125 L g ⟨.load 125, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_125, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_125, hf']

theorem stepAt_load_126 : (codeFrom L g d0).StepAt ⟨.load 126, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1240), rfl, trivial⟩) ?_
  refine step_load_x (r := 2118) (cert_code% 1240) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1241 (factsAt 1241 ⟨.load 126, w, p, (valueEx x [(2118, v)])⟩) :=
      hu.mono (holds_after (ds := [2118]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1241) (liveT := Ref.live 1245)
      Rules.rulesFrame (Run.r1241_run L g (valueOf ⟨.load 126, w, p, (valueEx x [(2118, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_126 L g ⟨.load 126, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_126, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_126, hf']

theorem stepAt_load_127 : (codeFrom L g d0).StepAt ⟨.load 127, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1245), rfl, trivial⟩) ?_
  refine step_load_x (r := 2214) (cert_code% 1245) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1246 (factsAt 1246 ⟨.load 127, w, p, (valueEx x [(2214, v)])⟩) :=
      hu.mono (holds_after (ds := [2214]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1246) (liveT := Ref.live 1250)
      Rules.rulesFrame (Run.r1246_run L g (valueOf ⟨.load 127, w, p, (valueEx x [(2214, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_127 L g ⟨.load 127, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_127, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_127, hf']

theorem stepAt_load_128 : (codeFrom L g d0).StepAt ⟨.load 128, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1250), rfl, trivial⟩) ?_
  refine step_load_x (r := 2215) (cert_code% 1250) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1251 (factsAt 1251 ⟨.load 128, w, p, (valueEx x [(2215, v)])⟩) :=
      hu.mono (holds_after (ds := [2215]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1251) (liveT := Ref.live 1255)
      Rules.rulesFrame (Run.r1251_run L g (valueOf ⟨.load 128, w, p, (valueEx x [(2215, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_128 L g ⟨.load 128, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_128, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_128, hf']

theorem stepAt_load_129 : (codeFrom L g d0).StepAt ⟨.load 129, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1255), rfl, trivial⟩) ?_
  refine step_load_x (r := 2216) (cert_code% 1255) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1256 (factsAt 1256 ⟨.load 129, w, p, (valueEx x [(2216, v)])⟩) :=
      hu.mono (holds_after (ds := [2216]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1256) (liveT := Ref.live 1260)
      Rules.rulesFrame (Run.r1256_run L g (valueOf ⟨.load 129, w, p, (valueEx x [(2216, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_129 L g ⟨.load 129, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_129, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_129, hf']

theorem stepAt_load_130 : (codeFrom L g d0).StepAt ⟨.load 130, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1260), rfl, trivial⟩) ?_
  refine step_load_x (r := 2217) (cert_code% 1260) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1261 (factsAt 1261 ⟨.load 130, w, p, (valueEx x [(2217, v)])⟩) :=
      hu.mono (holds_after (ds := [2217]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1261) (liveT := Ref.live 1265)
      Rules.rulesFrame (Run.r1261_run L g (valueOf ⟨.load 130, w, p, (valueEx x [(2217, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_130 L g ⟨.load 130, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_130, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_130, hf']

theorem stepAt_load_131 : (codeFrom L g d0).StepAt ⟨.load 131, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1265), rfl, trivial⟩) ?_
  refine step_load_x (r := 2218) (cert_code% 1265) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1266 (factsAt 1266 ⟨.load 131, w, p, (valueEx x [(2218, v)])⟩) :=
      hu.mono (holds_after (ds := [2218]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1266) (liveT := Ref.live 1270)
      Rules.rulesFrame (Run.r1266_run L g (valueOf ⟨.load 131, w, p, (valueEx x [(2218, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_131 L g ⟨.load 131, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_131, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_131, hf']

theorem stepAt_load_132 : (codeFrom L g d0).StepAt ⟨.load 132, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1270), rfl, trivial⟩) ?_
  refine step_load_x (r := 2219) (cert_code% 1270) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1271 (factsAt 1271 ⟨.load 132, w, p, (valueEx x [(2219, v)])⟩) :=
      hu.mono (holds_after (ds := [2219]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1271) (liveT := Ref.live 1275)
      Rules.rulesFrame (Run.r1271_run L g (valueOf ⟨.load 132, w, p, (valueEx x [(2219, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_132 L g ⟨.load 132, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_132, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_132, hf']

theorem stepAt_load_133 : (codeFrom L g d0).StepAt ⟨.load 133, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1275), rfl, trivial⟩) ?_
  refine step_load_x (r := 2220) (cert_code% 1275) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1276 (factsAt 1276 ⟨.load 133, w, p, (valueEx x [(2220, v)])⟩) :=
      hu.mono (holds_after (ds := [2220]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1276) (liveT := Ref.live 1280)
      Rules.rulesFrame (Run.r1276_run L g (valueOf ⟨.load 133, w, p, (valueEx x [(2220, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_133 L g ⟨.load 133, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_133, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_133, hf']

theorem stepAt_load_134 : (codeFrom L g d0).StepAt ⟨.load 134, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1280), rfl, trivial⟩) ?_
  refine step_load_x (r := 2221) (cert_code% 1280) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1281 (factsAt 1281 ⟨.load 134, w, p, (valueEx x [(2221, v)])⟩) :=
      hu.mono (holds_after (ds := [2221]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1281) (liveT := Ref.live 1285)
      Rules.rulesFrame (Run.r1281_run L g (valueOf ⟨.load 134, w, p, (valueEx x [(2221, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_134 L g ⟨.load 134, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_134, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_134, hf']

theorem stepAt_load_135 : (codeFrom L g d0).StepAt ⟨.load 135, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1285), rfl, trivial⟩) ?_
  refine step_load_x (r := 2222) (cert_code% 1285) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1286 (factsAt 1286 ⟨.load 135, w, p, (valueEx x [(2222, v)])⟩) :=
      hu.mono (holds_after (ds := [2222]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1286) (liveT := Ref.live 1290)
      Rules.rulesFrame (Run.r1286_run L g (valueOf ⟨.load 135, w, p, (valueEx x [(2222, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_135 L g ⟨.load 135, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_135, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_135, hf']

theorem stepAt_load_136 : (codeFrom L g d0).StepAt ⟨.load 136, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1290), rfl, trivial⟩) ?_
  refine step_load_x (r := 2223) (cert_code% 1290) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1291 (factsAt 1291 ⟨.load 136, w, p, (valueEx x [(2223, v)])⟩) :=
      hu.mono (holds_after (ds := [2223]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1291) (liveT := Ref.live 1295)
      Rules.rulesFrame (Run.r1291_run L g (valueOf ⟨.load 136, w, p, (valueEx x [(2223, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_136 L g ⟨.load 136, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_136, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_136, hf']

theorem stepAt_load_137 : (codeFrom L g d0).StepAt ⟨.load 137, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1295), rfl, trivial⟩) ?_
  refine step_load_x (r := 2224) (cert_code% 1295) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1296 (factsAt 1296 ⟨.load 137, w, p, (valueEx x [(2224, v)])⟩) :=
      hu.mono (holds_after (ds := [2224]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1296) (liveT := Ref.live 1300)
      Rules.rulesFrame (Run.r1296_run L g (valueOf ⟨.load 137, w, p, (valueEx x [(2224, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_137 L g ⟨.load 137, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_137, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_137, hf']

theorem stepAt_load_138 : (codeFrom L g d0).StepAt ⟨.load 138, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1300), rfl, trivial⟩) ?_
  refine step_load_x (r := 2225) (cert_code% 1300) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1301 (factsAt 1301 ⟨.load 138, w, p, (valueEx x [(2225, v)])⟩) :=
      hu.mono (holds_after (ds := [2225]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1301) (liveT := Ref.live 1305)
      Rules.rulesFrame (Run.r1301_run L g (valueOf ⟨.load 138, w, p, (valueEx x [(2225, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_138 L g ⟨.load 138, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_138, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_138, hf']

theorem stepAt_load_139 : (codeFrom L g d0).StepAt ⟨.load 139, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1305), rfl, trivial⟩) ?_
  refine step_load_x (r := 2226) (cert_code% 1305) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1306 (factsAt 1306 ⟨.load 139, w, p, (valueEx x [(2226, v)])⟩) :=
      hu.mono (holds_after (ds := [2226]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1306) (liveT := Ref.live 1310)
      Rules.rulesFrame (Run.r1306_run L g (valueOf ⟨.load 139, w, p, (valueEx x [(2226, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_139 L g ⟨.load 139, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_139, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_139, hf']

theorem stepAt_load_140 : (codeFrom L g d0).StepAt ⟨.load 140, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1310), rfl, trivial⟩) ?_
  refine step_load_x (r := 2227) (cert_code% 1310) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1311 (factsAt 1311 ⟨.load 140, w, p, (valueEx x [(2227, v)])⟩) :=
      hu.mono (holds_after (ds := [2227]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1311) (liveT := Ref.live 1315)
      Rules.rulesFrame (Run.r1311_run L g (valueOf ⟨.load 140, w, p, (valueEx x [(2227, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_140 L g ⟨.load 140, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_140, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_140, hf']

theorem stepAt_load_141 : (codeFrom L g d0).StepAt ⟨.load 141, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1315), rfl, trivial⟩) ?_
  refine step_load_x (r := 2228) (cert_code% 1315) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1316 (factsAt 1316 ⟨.load 141, w, p, (valueEx x [(2228, v)])⟩) :=
      hu.mono (holds_after (ds := [2228]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1316) (liveT := Ref.live 1320)
      Rules.rulesFrame (Run.r1316_run L g (valueOf ⟨.load 141, w, p, (valueEx x [(2228, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_141 L g ⟨.load 141, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_141, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_141, hf']

theorem stepAt_load_142 : (codeFrom L g d0).StepAt ⟨.load 142, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1320), rfl, trivial⟩) ?_
  refine step_load_x (r := 2229) (cert_code% 1320) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1321 (factsAt 1321 ⟨.load 142, w, p, (valueEx x [(2229, v)])⟩) :=
      hu.mono (holds_after (ds := [2229]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1321) (liveT := Ref.live 1325)
      Rules.rulesFrame (Run.r1321_run L g (valueOf ⟨.load 142, w, p, (valueEx x [(2229, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_142 L g ⟨.load 142, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_142, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_142, hf']

theorem stepAt_load_143 : (codeFrom L g d0).StepAt ⟨.load 143, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1325), rfl, trivial⟩) ?_
  refine step_load_x (r := 2230) (cert_code% 1325) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1326 (factsAt 1326 ⟨.load 143, w, p, (valueEx x [(2230, v)])⟩) :=
      hu.mono (holds_after (ds := [2230]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1326) (liveT := Ref.live 1330)
      Rules.rulesFrame (Run.r1326_run L g (valueOf ⟨.load 143, w, p, (valueEx x [(2230, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_143 L g ⟨.load 143, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_143, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_143, hf']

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

theorem stepAt_load_144 : (codeFrom L g d0).StepAt ⟨.load 144, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1330), rfl, trivial⟩) ?_
  refine step_load_x (r := 2231) (cert_code% 1330) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1331 (factsAt 1331 ⟨.load 144, w, p, (valueEx x [(2231, v)])⟩) :=
      hu.mono (holds_after (ds := [2231]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1331) (liveT := Ref.live 1335)
      Rules.rulesFrame (Run.r1331_run L g (valueOf ⟨.load 144, w, p, (valueEx x [(2231, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_144 L g ⟨.load 144, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_144, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_144, hf']

theorem stepAt_load_145 : (codeFrom L g d0).StepAt ⟨.load 145, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1335), rfl, trivial⟩) ?_
  refine step_load_x (r := 2232) (cert_code% 1335) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1336 (factsAt 1336 ⟨.load 145, w, p, (valueEx x [(2232, v)])⟩) :=
      hu.mono (holds_after (ds := [2232]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1336) (liveT := Ref.live 1340)
      Rules.rulesFrame (Run.r1336_run L g (valueOf ⟨.load 145, w, p, (valueEx x [(2232, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_145 L g ⟨.load 145, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_145, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_145, hf']

theorem stepAt_load_146 : (codeFrom L g d0).StepAt ⟨.load 146, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1340), rfl, trivial⟩) ?_
  refine step_load_x (r := 2233) (cert_code% 1340) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1341 (factsAt 1341 ⟨.load 146, w, p, (valueEx x [(2233, v)])⟩) :=
      hu.mono (holds_after (ds := [2233]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1341) (liveT := Ref.live 1345)
      Rules.rulesFrame (Run.r1341_run L g (valueOf ⟨.load 146, w, p, (valueEx x [(2233, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_146 L g ⟨.load 146, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_146, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_146, hf']

theorem stepAt_load_147 : (codeFrom L g d0).StepAt ⟨.load 147, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1345), rfl, trivial⟩) ?_
  refine step_load_x (r := 2234) (cert_code% 1345) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1346 (factsAt 1346 ⟨.load 147, w, p, (valueEx x [(2234, v)])⟩) :=
      hu.mono (holds_after (ds := [2234]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1346) (liveT := Ref.live 1350)
      Rules.rulesFrame (Run.r1346_run L g (valueOf ⟨.load 147, w, p, (valueEx x [(2234, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_147 L g ⟨.load 147, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_147, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_147, hf']

theorem stepAt_load_148 : (codeFrom L g d0).StepAt ⟨.load 148, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1350), rfl, trivial⟩) ?_
  refine step_load_x (r := 2235) (cert_code% 1350) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1351 (factsAt 1351 ⟨.load 148, w, p, (valueEx x [(2235, v)])⟩) :=
      hu.mono (holds_after (ds := [2235]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1351) (liveT := Ref.live 1355)
      Rules.rulesFrame (Run.r1351_run L g (valueOf ⟨.load 148, w, p, (valueEx x [(2235, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_148 L g ⟨.load 148, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_148, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_148, hf']

theorem stepAt_load_149 : (codeFrom L g d0).StepAt ⟨.load 149, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1355), rfl, trivial⟩) ?_
  refine step_load_x (r := 2236) (cert_code% 1355) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1356 (factsAt 1356 ⟨.load 149, w, p, (valueEx x [(2236, v)])⟩) :=
      hu.mono (holds_after (ds := [2236]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1356) (liveT := Ref.live 1360)
      Rules.rulesFrame (Run.r1356_run L g (valueOf ⟨.load 149, w, p, (valueEx x [(2236, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_149 L g ⟨.load 149, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_149, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_149, hf']

theorem stepAt_load_150 : (codeFrom L g d0).StepAt ⟨.load 150, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1360), rfl, trivial⟩) ?_
  refine step_load_x (r := 2237) (cert_code% 1360) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1361 (factsAt 1361 ⟨.load 150, w, p, (valueEx x [(2237, v)])⟩) :=
      hu.mono (holds_after (ds := [2237]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1361) (liveT := Ref.live 1365)
      Rules.rulesFrame (Run.r1361_run L g (valueOf ⟨.load 150, w, p, (valueEx x [(2237, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_150 L g ⟨.load 150, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_150, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_150, hf']

theorem stepAt_load_151 : (codeFrom L g d0).StepAt ⟨.load 151, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1365), rfl, trivial⟩) ?_
  refine step_load_x (r := 2238) (cert_code% 1365) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1366 (factsAt 1366 ⟨.load 151, w, p, (valueEx x [(2238, v)])⟩) :=
      hu.mono (holds_after (ds := [2238]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1366) (liveT := Ref.live 1370)
      Rules.rulesFrame (Run.r1366_run L g (valueOf ⟨.load 151, w, p, (valueEx x [(2238, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_151 L g ⟨.load 151, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_151, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_151, hf']

theorem stepAt_load_152 : (codeFrom L g d0).StepAt ⟨.load 152, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1370), rfl, trivial⟩) ?_
  refine step_load_x (r := 2239) (cert_code% 1370) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1371 (factsAt 1371 ⟨.load 152, w, p, (valueEx x [(2239, v)])⟩) :=
      hu.mono (holds_after (ds := [2239]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1371) (liveT := Ref.live 1375)
      Rules.rulesFrame (Run.r1371_run L g (valueOf ⟨.load 152, w, p, (valueEx x [(2239, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_152 L g ⟨.load 152, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_152, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_152, hf']

theorem stepAt_load_153 : (codeFrom L g d0).StepAt ⟨.load 153, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1375), rfl, trivial⟩) ?_
  refine step_load_x (r := 2240) (cert_code% 1375) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1376 (factsAt 1376 ⟨.load 153, w, p, (valueEx x [(2240, v)])⟩) :=
      hu.mono (holds_after (ds := [2240]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1376) (liveT := Ref.live 1380)
      Rules.rulesFrame (Run.r1376_run L g (valueOf ⟨.load 153, w, p, (valueEx x [(2240, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_153 L g ⟨.load 153, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_153, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_153, hf']

theorem stepAt_load_154 : (codeFrom L g d0).StepAt ⟨.load 154, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1380), rfl, trivial⟩) ?_
  refine step_load_x (r := 2241) (cert_code% 1380) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1381 (factsAt 1381 ⟨.load 154, w, p, (valueEx x [(2241, v)])⟩) :=
      hu.mono (holds_after (ds := [2241]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1381) (liveT := Ref.live 1385)
      Rules.rulesFrame (Run.r1381_run L g (valueOf ⟨.load 154, w, p, (valueEx x [(2241, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_154 L g ⟨.load 154, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_154, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_154, hf']

theorem stepAt_load_155 : (codeFrom L g d0).StepAt ⟨.load 155, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1385), rfl, trivial⟩) ?_
  refine step_load_x (r := 2242) (cert_code% 1385) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1386 (factsAt 1386 ⟨.load 155, w, p, (valueEx x [(2242, v)])⟩) :=
      hu.mono (holds_after (ds := [2242]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1386) (liveT := Ref.live 1390)
      Rules.rulesFrame (Run.r1386_run L g (valueOf ⟨.load 155, w, p, (valueEx x [(2242, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_155 L g ⟨.load 155, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_155, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_155, hf']

theorem stepAt_load_156 : (codeFrom L g d0).StepAt ⟨.load 156, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1390), rfl, trivial⟩) ?_
  refine step_load_x (r := 2243) (cert_code% 1390) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1391 (factsAt 1391 ⟨.load 156, w, p, (valueEx x [(2243, v)])⟩) :=
      hu.mono (holds_after (ds := [2243]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1391) (liveT := Ref.live 1395)
      Rules.rulesFrame (Run.r1391_run L g (valueOf ⟨.load 156, w, p, (valueEx x [(2243, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_156 L g ⟨.load 156, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_156, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_156, hf']

theorem stepAt_load_157 : (codeFrom L g d0).StepAt ⟨.load 157, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 1395), rfl, trivial⟩) ?_
  refine step_load_x (r := 2244) (cert_code% 1395) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 1396 (factsAt 1396 ⟨.load 157, w, p, (valueEx x [(2244, v)])⟩) :=
      hu.mono (holds_after (ds := [2244]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 1396) (liveT := Ref.live 1400)
      Rules.rulesFrame (Run.r1396_run L g (valueOf ⟨.load 157, w, p, (valueEx x [(2244, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_157 L g ⟨.load 157, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_157, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_157, hf']

private theorem local_bar_5_t_seg1 (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h33 : (scmpi .ne .b (andi (w 307) 224) 128 || scmpi .eq .b (w 486) 0) = true) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.bar 5).pc + 1)
      (factsAt (Site.bar 5).pc ⟨.bar 5, w, p, x⟩) 2110
      (factsAt 2110 ⟨.bar 5,
        setW [(324, sreg ((L.tidOf g).get .x)),
          (1067, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))] w,
        setP [(48, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩) := by
  site_norm
  cases h : scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160 <;>
    (simp only [sel, Bool.false_eq_true, ↓reduceIte]; exact ⟨9, by replay_path⟩)

private theorem local_bar_5_t_seg2 (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value) :
    ∃ n, Seg kernel Assumptions.all L g n 2110
      (factsAt 2110 ⟨.bar 5, w, p, x⟩) 2111
      (factsAt 2111 ⟨.bar 5,
        setW [(1066, sel (p 48) (i32 0) (w 1067))] w, p, x⟩) := by
  lseg

private theorem local_bar_5_t_t_t (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h33 : (scmpi .ne .b (andi (w 307) 224) 128 || scmpi .eq .b (w 486) 0) = true)
    (h50 : scmpi .eq .b
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
        (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 2 = true)
    (h54 : (scmpi .eq .b (w 486) 0 || scmpi .lt .s (w 314) 1) = true) :
    Local (codeFrom L g d0) 2111
      (factsAt 2111 ⟨.bar 5,
        setW [(1066, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
          (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2)))]
          (setW [(324, sreg ((L.tidOf g).get .x)),
            (1067, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))] w),
        setP [(48, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩)
      (some (some (after_bar_5 L g ⟨.bar 5, w, p, x⟩))) := by
  unfold after_bar_5; dsimp only; simp only [h33, h50, h54, ↓reduceIte]; lsite

private theorem local_bar_5_t_t_f (hL : Launched L) (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h33 : (scmpi .ne .b (andi (w 307) 224) 128 || scmpi .eq .b (w 486) 0) = true)
    (h50 : scmpi .eq .b
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
        (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 2 = true)
    (h54 : (scmpi .eq .b (w 486) 0 || scmpi .lt .s (w 314) 1) = false) :
    Local (codeFrom L g d0) 2111
      (factsAt 2111 ⟨.bar 5,
        setW [(1066, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
          (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2)))]
          (setW [(324, sreg ((L.tidOf g).get .x)),
            (1067, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))] w),
        setP [(48, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩)
      (some (some (after_bar_5 L g ⟨.bar 5, w, p, x⟩))) := by
  unfold after_bar_5; dsimp only; simp only [h33, h50, h54, Bool.false_eq_true, ↓reduceIte]
  exact Local.cut (by lseg) (local_tail_2949 hL _ _ _ _)

private theorem local_bar_5_t_f_t (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h33 : (scmpi .ne .b (andi (w 307) 224) 128 || scmpi .eq .b (w 486) 0) = true)
    (h50 : scmpi .eq .b
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
        (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 2 = false)
    (h51 : scmpi .ne .b
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
        (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 0 = true) :
    Local (codeFrom L g d0) 2111
      (factsAt 2111 ⟨.bar 5,
        setW [(1066, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
          (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2)))]
          (setW [(324, sreg ((L.tidOf g).get .x)),
            (1067, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))] w),
        setP [(48, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩)
      (some (some (after_bar_5 L g ⟨.bar 5, w, p, x⟩))) := by
  unfold after_bar_5; dsimp only; simp only [h33, h50, h51, Bool.false_eq_true, ↓reduceIte]; lsite

private theorem local_bar_5_t_f_f_t (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h33 : (scmpi .ne .b (andi (w 307) 224) 128 || scmpi .eq .b (w 486) 0) = true)
    (h50 : scmpi .eq .b
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
        (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 2 = false)
    (h51 : scmpi .ne .b
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
        (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 0 = false)
    (h69 : scmpi .lt .s (w 314) 1 = true) :
    Local (codeFrom L g d0) 2111
      (factsAt 2111 ⟨.bar 5,
        setW [(1066, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
          (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2)))]
          (setW [(324, sreg ((L.tidOf g).get .x)),
            (1067, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))] w),
        setP [(48, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩)
      (some (some (after_bar_5 L g ⟨.bar 5, w, p, x⟩))) := by
  unfold after_bar_5; dsimp only; simp only [h33, h50, h51, h69, Bool.false_eq_true, ↓reduceIte]
  lsite

private theorem local_bar_5_t_f_f_f (hL : Launched L) (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h33 : (scmpi .ne .b (andi (w 307) 224) 128 || scmpi .eq .b (w 486) 0) = true)
    (h50 : scmpi .eq .b
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
        (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 2 = false)
    (h51 : scmpi .ne .b
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
        (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 0 = false)
    (h69 : scmpi .lt .s (w 314) 1 = false) :
    Local (codeFrom L g d0) 2111
      (factsAt 2111 ⟨.bar 5,
        setW [(1066, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
          (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2)))]
          (setW [(324, sreg ((L.tidOf g).get .x)),
            (1067, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))] w),
        setP [(48, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩)
      (some (some (after_bar_5 L g ⟨.bar 5, w, p, x⟩))) := by
  unfold after_bar_5; dsimp only; simp only [h33, h50, h51, h69, Bool.false_eq_true, ↓reduceIte]
  exact Local.cut (by lseg) (local_tail_2117 hL _ _ _ _)

private theorem local_bar_5_f_t_f (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h33 : (scmpi .ne .b (andi (w 307) 224) 128 || scmpi .eq .b (w 486) 0) = false)
    (h34 : scmpi .lt .s (w 314) 1 = true) (h87 : p 87 = true) :
    Local (codeFrom L g d0) ((Site.bar 5).pc + 1) (factsAt (Site.bar 5).pc ⟨.bar 5, w, p, x⟩)
      (some (some (after_bar_5 L g ⟨.bar 5, w, p, x⟩))) := by
  unfold after_bar_5; dsimp only
  simp only [h33, h34, h87, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; lsite

private theorem local_bar_5_f_t_t (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h33 : (scmpi .ne .b (andi (w 307) 224) 128 || scmpi .eq .b (w 486) 0) = false)
    (h34 : scmpi .lt .s (w 314) 1 = true) (h87 : p 87 = false) :
    Local (codeFrom L g d0) ((Site.bar 5).pc + 1) (factsAt (Site.bar 5).pc ⟨.bar 5, w, p, x⟩)
      (some (some (after_bar_5 L g ⟨.bar 5, w, p, x⟩))) := by
  unfold after_bar_5; dsimp only
  simp only [h33, h34, h87, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; lsite

private theorem local_bar_5_f_f (hL : Launched L) (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h33 : (scmpi .ne .b (andi (w 307) 224) 128 || scmpi .eq .b (w 486) 0) = false)
    (h34 : scmpi .lt .s (w 314) 1 = false) :
    Local (codeFrom L g d0) ((Site.bar 5).pc + 1) (factsAt (Site.bar 5).pc ⟨.bar 5, w, p, x⟩)
      (some (some (after_bar_5 L g ⟨.bar 5, w, p, x⟩))) := by
  unfold after_bar_5; dsimp only; simp only [h33, h34, Bool.false_eq_true, ↓reduceIte]
  exact Local.cut (by lseg) (local_tail_1412 hL _ _ _ _)

theorem stepAt_bar_5 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.bar 5, w, p, x⟩ := by
  ev_issue (some (some (after_bar_5 L g ⟨.bar 5, w, p, x⟩)))
    (by
      cases h33 : (scmpi .ne .b (andi (w 307) 224) 128 || scmpi .eq .b (w 486) 0)
      · cases h34 : scmpi .lt .s (w 314) 1
        · exact local_bar_5_f_f hL w p x h33 h34
        · cases h87 : p 87
          · exact local_bar_5_f_t_t w p x h33 h34 h87
          · exact local_bar_5_f_t_f w p x h33 h34 h87
      · refine Local.cut (local_bar_5_t_seg1 w p x h33)
          (Local.cut (local_bar_5_t_seg2 _ _ x) ?_)
        cases h50 : scmpi .eq .b
            (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
              (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 2
        · cases h51 : scmpi .ne .b
              (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
                (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 0
          · cases h69 : scmpi .lt .s (w 314) 1
            · exact local_bar_5_t_f_f_f hL w p x h33 h50 h51 h69
            · exact local_bar_5_t_f_f_t w p x h33 h50 h51 h69
          · exact local_bar_5_t_f_t w p x h33 h50 h51
        · cases h54 : (scmpi .eq .b (w 486) 0 || scmpi .lt .s (w 314) 1)
          · exact local_bar_5_t_t_f hL w p x h33 h50 h54
          · exact local_bar_5_t_t_t w p x h33 h50 h54)
    trans [next_bar_5]

private theorem local_mbarWait_1_f (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value) :
    Local (codeFrom L g d0) ((Site.mbarWait 1).pc + 1)
      ((3426, Value.pred false) :: factsAt (Site.mbarWait 1).pc ⟨.mbarWait 1, w, p, x⟩)
      (some (some (after_mbarWait_1 L g ⟨.mbarWait 1, w, p, x⟩ false))) := by
  simp only [after_mbarWait_1, Bool.false_eq_true, ↓reduceIte]
  lsite

private theorem local_mbarWait_1_t_f (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h88 : p 88 = false) :
    Local (codeFrom L g d0) ((Site.mbarWait 1).pc + 1)
      ((3426, Value.pred true) :: factsAt (Site.mbarWait 1).pc ⟨.mbarWait 1, w, p, x⟩)
      (some (some (after_mbarWait_1 L g ⟨.mbarWait 1, w, p, x⟩ true))) := by
  simp only [after_mbarWait_1, h88, Bool.false_eq_true, ↓reduceIte]
  lsite

private theorem local_mbarWait_1_t_t_f (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h88 : p 88 = true) (h1 : p 1 = true) :
    Local (codeFrom L g d0) ((Site.mbarWait 1).pc + 1)
      ((3426, Value.pred true) :: factsAt (Site.mbarWait 1).pc ⟨.mbarWait 1, w, p, x⟩)
      (some (some (after_mbarWait_1 L g ⟨.mbarWait 1, w, p, x⟩ true))) := by
  simp only [after_mbarWait_1, h88, h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  lsite

private theorem local_mbarWait_1_t_t_t_f (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h88 : p 88 = true) (h1 : p 1 = false) (h2 : p 2 = false) :
    Local (codeFrom L g d0) ((Site.mbarWait 1).pc + 1)
      ((3426, Value.pred true) :: factsAt (Site.mbarWait 1).pc ⟨.mbarWait 1, w, p, x⟩)
      (some (some (after_mbarWait_1 L g ⟨.mbarWait 1, w, p, x⟩ true))) := by
  simp only [after_mbarWait_1, h88, h1, h2, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  lsite

private theorem local_mbarWait_1_t_t_t_t_seg1a (w : Nat → BitVec 64) (p : Nat → Bool)
    (x : Nat → Value) (h88 : p 88 = true) (h1 : p 1 = false) (h2 : p 2 = true) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.mbarWait 1).pc + 1)
      ((3426, Value.pred true) :: factsAt (Site.mbarWait 1).pc ⟨.mbarWait 1, w, p, x⟩) 1457
      (factsAt 1457 ⟨.mbarWait 1, w, setP [(37, true)] p, x⟩) := by
  lseg

private theorem local_mbarWait_1_t_t_t_t_seg1b (w : Nat → BitVec 64) (p : Nat → Bool)
    (x : Nat → Value) :
    ∃ n, Seg kernel Assumptions.all L g n 1457
      (factsAt 1457 ⟨.mbarWait 1, w, setP [(37, true)] p, x⟩) 1463
      (factsAt 1463 ⟨.mbarWait 1,
        setW [(717, add32 (w 322) (w 2103)),
          (682, add32 (shl (w 2103) 4) (low32 (w 2248))),
          (790, shl (w 2105) 3), (791, sreg L.sharedBase)] w,
        setP [(37, true)] p, x⟩) := by
  lseg

private theorem local_mbarWait_1_t_t_t_t_seg2 (w : Nat → BitVec 64) (p : Nat → Bool)
    (x : Nat → Value) (h88 : p 88 = true) (h1 : p 1 = false) (h2 : p 2 = true) :
    Local (codeFrom L g d0) 1463
      (factsAt 1463 ⟨.mbarWait 1,
        setW [(717, add32 (w 322) (w 2103)),
          (682, add32 (shl (w 2103) 4) (low32 (w 2248))),
          (790, shl (w 2105) 3), (791, sreg L.sharedBase)] w,
        setP [(37, true)] p, x⟩)
      (some (some (after_mbarWait_1 L g ⟨.mbarWait 1, w, p, x⟩ true))) := by
  simp only [after_mbarWait_1, h88, h1, h2, Bool.not_false, ↓reduceIte]
  lsite

private theorem local_mbarWait_1_t_t_t_t (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h88 : p 88 = true) (h1 : p 1 = false) (h2 : p 2 = true) :
    Local (codeFrom L g d0) ((Site.mbarWait 1).pc + 1)
      ((3426, Value.pred true) :: factsAt (Site.mbarWait 1).pc ⟨.mbarWait 1, w, p, x⟩)
      (some (some (after_mbarWait_1 L g ⟨.mbarWait 1, w, p, x⟩ true))) :=
  Local.cut (local_mbarWait_1_t_t_t_t_seg1a w p x h88 h1 h2)
    (Local.cut (local_mbarWait_1_t_t_t_t_seg1b w p x)
      (local_mbarWait_1_t_t_t_t_seg2 w p x h88 h1 h2))

theorem stepAt_mbarWait_1 : (codeFrom L g d0).StepAt ⟨.mbarWait 1, w, p, x⟩ := by
  ev_wait (fun ok => some (some (after_mbarWait_1 L g ⟨.mbarWait 1, w, p, x⟩ ok)))
    (fun ok => by
      cases ok
      · exact local_mbarWait_1_f w p x
      · cases h88 : p 88
        · exact local_mbarWait_1_t_f w p x h88
        · cases h1 : p 1
          · cases h2 : p 2
            · exact local_mbarWait_1_t_t_t_f w p x h88 h1 h2
            · exact local_mbarWait_1_t_t_t_t w p x h88 h1 h2
          · exact local_mbarWait_1_t_t_f w p x h88 h1)
    trans [next_mbarWait_1]

private def arrive1Words (L : Launch) (w : Nat → BitVec 64) : Nat → BitVec 64 :=
  setW [(717, add32 (w 322) (w 2103)),
    (682, add32 (shl (w 2103) 4) (low32 (w 2248))),
    (790, shl (w 2105) 3), (791, sreg L.sharedBase)] w

private theorem arrive1_setup :
    ∃ n, Seg kernel Assumptions.all L g n 1457
      (factsAt 1457 ⟨.mbarArrive 1, w, setP [(37, true)] p, x⟩) 1463
      (factsAt 1463 ⟨.mbarArrive 1, arrive1Words L w, setP [(37, true)] p, x⟩) := by
  refine ⟨6, ?_⟩
  replay_segment

private theorem arrive1_run (h37 : (!p 1) = true) (h2 : p 2 = true) :
    Local (codeFrom L g d0) 1463
      (factsAt 1463 ⟨.mbarArrive 1, arrive1Words L w, setP [(37, true)] p, x⟩)
      (some (some (after_mbarArrive_1 L g ⟨.mbarArrive 1, w, p, x⟩))) := by
  simp only [after_mbarArrive_1, h37, h2, ↓reduceIte]
  replay_to_site 7

private theorem arrive1_branch {b c : Bool} (h37 : (!p 1) = b) (h2 : p 2 = c) :
    ∃ n, Seg kernel Assumptions.all L g n 1452
      (factsAt 1451 ⟨.mbarArrive 1, w, p, x⟩) (if b then (if c then 1457 else 1456) else 1454)
      (factsAt (if b then (if c then 1457 else 1456) else 1454)
        ⟨.mbarArrive 1, w, if b && c then setP [(37, true)] p else p, x⟩) := by
  cases b
  · refine ⟨2, replaySegment (V5.Cert.checkCodeTable_pathOfPcs kernel [1452, 1453]) ?_⟩
    intro R cf
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · apply V5.Cert.execPath_step rfl
      · rfl
      · apply V5.Cert.execPath_step rfl
        · exact V5.Cert.execInstr_guarded_false rfl
            (congrArg (fun b => some (Value.pred b)) h37) rfl
        · rfl
    · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      holds_facts <;> rfl
  · refine ⟨3, replaySegment (V5.Cert.checkCodeTable_pathOfPcs kernel [1452, 1453, 1455]) ?_⟩
    intro R cf
    cases c <;> refine ⟨?_, ?_, ?_⟩
    case false.refine_2 =>
      apply V5.Cert.execPath_step rfl
      · rfl
      · apply V5.Cert.execPath_step rfl
        · exact V5.Cert.execInstr_guarded_take rfl
            (congrArg (fun b => some (Value.pred b)) h37) rfl rfl
        · apply V5.Cert.execPath_step rfl
          · exact V5.Cert.execInstr_guarded_false rfl
              (congrArg (fun b => some (Value.pred b)) h2) rfl
          · rfl
    case true.refine_2 =>
      apply V5.Cert.execPath_step rfl
      · rfl
      · apply V5.Cert.execPath_step rfl
        · exact V5.Cert.execInstr_guarded_take rfl
            (congrArg (fun b => some (Value.pred b)) h37) rfl rfl
        · apply V5.Cert.execPath_step rfl
          · exact V5.Cert.execInstr_guarded_take rfl
              (congrArg (fun b => some (Value.pred b)) h2) rfl rfl
          · rfl
    all_goals
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      holds_facts <;> first | rfl | (simp only [h37]; rfl)

private theorem arrive1_path :
    Local (codeFrom L g d0) 1452 (factsAt 1451 ⟨.mbarArrive 1, w, p, x⟩)
      (some (some (after_mbarArrive_1 L g ⟨.mbarArrive 1, w, p, x⟩))) := by
  unfold after_mbarArrive_1
  dsimp only
  refine Local.iteD (fun h37 => ?_) (fun h37 => ?_)
  · refine Local.iteD (fun h2 => ?_) (fun h2 => ?_)
    · exact Local.cut (arrive1_branch w p x h37 h2)
        (Local.cut (arrive1_setup w p x) (by
          simpa only [after_mbarArrive_1, h37, h2, ↓reduceIte] using
            (arrive1_run (L := L) (g := g) (d0 := d0) w p x h37 h2)))
    · exact Local.site (arrive1_branch w p x h37 h2) rfl rfl trivial
  · exact Local.site (arrive1_branch w p x h37 (rfl : p 2 = p 2)) rfl rfl trivial

theorem stepAt_mbarArrive_1 : (codeFrom L g d0).StepAt ⟨.mbarArrive 1, w, p, x⟩ := by
  ev_arrive _ (arrive1_path w p x) trans [next_mbarArrive_1]

theorem stepAt_tensorCopy_31 : (codeFrom L g d0).StepAt ⟨.tensorCopy 31, w, p, x⟩ := by
  replay_issue 3 [next_tensorCopy_31]

theorem stepAt_tensorCopy_32 : (codeFrom L g d0).StepAt ⟨.tensorCopy 32, w, p, x⟩ := by
  replay_issue 1 [next_tensorCopy_32]

theorem stepAt_tensorCopy_33 : (codeFrom L g d0).StepAt ⟨.tensorCopy 33, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_33]

theorem stepAt_tensorCopy_34 : (codeFrom L g d0).StepAt ⟨.tensorCopy 34, w, p, x⟩ := by
  replay_issue 2 [next_tensorCopy_34]

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
