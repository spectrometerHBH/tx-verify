-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashKdaFwd.Proof.Ref.ComputeTailRunProofsV5
import Kernels.FlashKdaFwd.Proof.Ref.ComputeHeadRunProofsV5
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

/-! # ComputeLoop event step obligations -/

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

theorem stepAt_matrixMove_11 : (codeFrom L g d0).StepAt ⟨.matrixMove 11, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2464), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2464) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 1 recv = .ok vs := hv
    have h1 : At u 2465 (factsAt 2465 ⟨.matrixMove 11, w, p, (valueEx x ([1635].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1635]) (vs := vs) (matrixVals_length hv).1.symm hu.2.2.2.2
          (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixMove_11 L g ⟨.matrixMove 11, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixMove_11, hv'])
  · have hf' : matrixVals 32 1 recv = .error f := hf
    simp [codeFrom, next_matrixMove_11, hf']

theorem stepAt_warpMma_69 : (codeFrom L g d0).StepAt ⟨.warpMma 69, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2466), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2466) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2467
        (factsAt 2467 ⟨.warpMma 69, w, p, (valueEx x ([1644, 1645, 1646, 1647].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1644, 1645, 1646, 1647]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 2467) (liveT := Ref.live 2479)
      Rules.rulesFrame (Run.r2467_run L g
          (valueOf ⟨.warpMma 69, w, p, (valueEx x ([1644, 1645, 1646, 1647].zip vs))⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0)
        (d' := (after_warpMma_69 L g ⟨.warpMma 69, w, p, x⟩ vs))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_warpMma_69, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_warpMma_69, hf']

theorem stepAt_matrixMove_12 : (codeFrom L g d0).StepAt ⟨.matrixMove 12, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2479), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2479) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 1 recv = .ok vs := hv
    have h1 : At u 2480 (factsAt 2480 ⟨.matrixMove 12, w, p, (valueEx x ([1652].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1652]) (vs := vs) (matrixVals_length hv).1.symm hu.2.2.2.2
          (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixMove_12 L g ⟨.matrixMove 12, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixMove_12, hv'])
  · have hf' : matrixVals 32 1 recv = .error f := hf
    simp [codeFrom, next_matrixMove_12, hf']

theorem stepAt_matrixMove_13 : (codeFrom L g d0).StepAt ⟨.matrixMove 13, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2480), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2480) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 1 recv = .ok vs := hv
    have h1 : At u 2481 (factsAt 2481 ⟨.matrixMove 13, w, p, (valueEx x ([1653].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1653]) (vs := vs) (matrixVals_length hv).1.symm hu.2.2.2.2
          (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixMove_13 L g ⟨.matrixMove 13, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixMove_13, hv'])
  · have hf' : matrixVals 32 1 recv = .error f := hf
    simp [codeFrom, next_matrixMove_13, hf']

theorem stepAt_matrixMove_14 : (codeFrom L g d0).StepAt ⟨.matrixMove 14, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2481), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2481) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 1 recv = .ok vs := hv
    have h1 : At u 2482 (factsAt 2482 ⟨.matrixMove 14, w, p, (valueEx x ([1658].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1658]) (vs := vs) (matrixVals_length hv).1.symm hu.2.2.2.2
          (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixMove_14 L g ⟨.matrixMove 14, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixMove_14, hv'])
  · have hf' : matrixVals 32 1 recv = .error f := hf
    simp [codeFrom, next_matrixMove_14, hf']

theorem stepAt_matrixMove_15 : (codeFrom L g d0).StepAt ⟨.matrixMove 15, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2482), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2482) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 1 recv = .ok vs := hv
    have h1 : At u 2483 (factsAt 2483 ⟨.matrixMove 15, w, p, (valueEx x ([1659].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1659]) (vs := vs) (matrixVals_length hv).1.symm hu.2.2.2.2
          (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixMove_15 L g ⟨.matrixMove 15, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixMove_15, hv'])
  · have hf' : matrixVals 32 1 recv = .error f := hf
    simp [codeFrom, next_matrixMove_15, hf']

theorem stepAt_warpMma_71 : (codeFrom L g d0).StepAt ⟨.warpMma 71, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2484), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2484) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2485
        (factsAt 2485 ⟨.warpMma 71, w, p, (valueEx x ([1668, 1669, 1670, 1671].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1668, 1669, 1670, 1671]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 2485) (liveT := Ref.live 2497)
      Rules.rulesFrame (Run.r2485_run L g
          (valueOf ⟨.warpMma 71, w, p, (valueEx x ([1668, 1669, 1670, 1671].zip vs))⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    have hctl : Seg kernel Assumptions.all L g 6 2497
        (factsAt 2497 ⟨.warpMma 71, w, p, (valueEx (valueEx x ([1668, 1669, 1670, 1671].zip vs)) (
                  Run.r2485_facts1 (valueOf ⟨.warpMma 71, w, p,
                      (valueEx x ([1668, 1669, 1670, 1671].zip vs))⟩)))⟩) 2503
        (facts (after_warpMma_71 L g ⟨.warpMma 71, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_across (C := codeFrom L g d0)
        (d' := (after_warpMma_71 L g ⟨.warpMma 71, w, p, x⟩ vs))
      h1 (hrun.comp_seg hctl) rfl rfl trivial (by simp [codeFrom, next_warpMma_71, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_warpMma_71, hf']

theorem stepAt_matrixStore_0 : (codeFrom L g d0).StepAt ⟨.matrixStore 0, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2503), rfl, trivial⟩) ?_
  exact Code.step_stmatrix_mx (nv := fun recv => some (some ⟨.matrixStoreWr 0 recv, w, p, x⟩))
    (cert_code% 2503) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun own recv hl hall => by simp [codeFrom, next_matrixStore_0, stRecv, hl, hall])
    (fun own recv h => .inl (by
      simp only [codeFrom, next_matrixStore_0, stRecv]
      exact ite_eq_right h))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixStoreWr_0 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixStoreWr
    0 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2503), rfl, trivial⟩) ?_
  refine step_stmatrix_wr_x (cert_code% 2503) rfl rfl Nat.one_ne_zero (fun xa bs _ u hu => ?_)
  have h1 : At u 2504 (factsAt 2504 ⟨.matrixStoreWr 0 row, w, p, x⟩) := hu.mono
      (holds_sub hu.2.2.2.2 (by kernel_rfl))
  have hctl : Seg kernel Assumptions.all L g 1 2504
      (factsAt 2504 ⟨.matrixStoreWr 0 row, w, p, x⟩) 2505
      (facts (after_matrixStoreWr_0 L g ⟨.matrixStoreWr 0 row, w, p, x⟩)) := by
    replay_segment
  exact cont_seg (C := codeFrom L g d0)
      (d' := (after_matrixStoreWr_0 L g ⟨.matrixStoreWr 0 row, w, p, x⟩))
    h1 hctl rfl rfl trivial (by simp [codeFrom, next_matrixStoreWr_0])

theorem stepAt_matrixStore_1 : (codeFrom L g d0).StepAt ⟨.matrixStore 1, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2505), rfl, trivial⟩) ?_
  exact Code.step_stmatrix_mx (nv := fun recv => some (some ⟨.matrixStoreWr 1 recv, w, p, x⟩))
    (cert_code% 2505) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun own recv hl hall => by simp [codeFrom, next_matrixStore_1, stRecv, hl, hall])
    (fun own recv h => .inl (by
      simp only [codeFrom, next_matrixStore_1, stRecv]
      exact ite_eq_right h))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixStoreWr_1 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixStoreWr
    1 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2505), rfl, trivial⟩) ?_
  refine step_stmatrix_wr_x (cert_code% 2505) rfl rfl Nat.one_ne_zero (fun xa bs _ u hu => ?_)
  have h1 : At u 2506 (factsAt 2506 ⟨.matrixStoreWr 1 row, w, p, x⟩) := hu.mono
      (holds_sub hu.2.2.2.2 (by kernel_rfl))
  have hctl : Seg kernel Assumptions.all L g 4 2506
      (factsAt 2506 ⟨.matrixStoreWr 1 row, w, p, x⟩) 2510
      (facts (after_matrixStoreWr_1 L g ⟨.matrixStoreWr 1 row, w, p, x⟩)) := by
    replay_segment
  exact cont_seg (C := codeFrom L g d0)
      (d' := (after_matrixStoreWr_1 L g ⟨.matrixStoreWr 1 row, w, p, x⟩))
    h1 hctl rfl rfl trivial (by simp [codeFrom, next_matrixStoreWr_1])

theorem stepAt_matrixLoad_36 : (codeFrom L g d0).StepAt ⟨.matrixLoad 36, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2510), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 36 bs, w, p, x⟩))
    (cert_code% 2510) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_36, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_36, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_36 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    36 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2510), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2510) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2511 (factsAt 2511 ⟨.matrixLoadMx 36 row, w, p,
          (valueEx x ([1687, 1688, 1689, 1690].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1687, 1688, 1689, 1690]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 2 2511
        (factsAt 2511 ⟨.matrixLoadMx 36 row, w, p,
              (valueEx x ([1687, 1688, 1689, 1690].zip vs))⟩) 2513
        (facts (after_matrixLoadMx_36 L g ⟨.matrixLoadMx 36 row, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_36 L g ⟨.matrixLoadMx 36 row, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_36, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_36, hf']

theorem stepAt_load_161 : (codeFrom L g d0).StepAt ⟨.load 161, w, p, x⟩ := by
  ev_load _ (by intro v; replay_to_site 0) trans [next_load_161]

theorem stepAt_load_162 : (codeFrom L g d0).StepAt ⟨.load 162, w, p, x⟩ := by
  ev_load _ (by intro v; replay_to_site 0) trans [next_load_162]

theorem stepAt_warpMma_75 : (codeFrom L g d0).StepAt ⟨.warpMma 75, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2518), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2518) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2519
        (factsAt 2519 ⟨.warpMma 75, w, p, (valueEx x ([1699, 1700, 1701, 1702].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1699, 1700, 1701, 1702]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2519
        (factsAt 2519 ⟨.warpMma 75, w, p, (valueEx x ([1699, 1700, 1701, 1702].zip vs))⟩) 2520
        (facts (after_warpMma_75 L g ⟨.warpMma 75, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0) (d' := (after_warpMma_75 L g ⟨.warpMma 75, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_warpMma_75, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_warpMma_75, hf']

theorem stepAt_matrixLoad_37 : (codeFrom L g d0).StepAt ⟨.matrixLoad 37, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2520), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 37 bs, w, p, x⟩))
    (cert_code% 2520) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_37, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_37, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_37 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    37 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2520), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2520) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2521 (factsAt 2521 ⟨.matrixLoadMx 37 row, w, p,
          (valueEx x ([1716, 1717, 1718, 1719].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1716, 1717, 1718, 1719]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_37 L g ⟨.matrixLoadMx 37 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_37, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_37, hf']

theorem stepAt_load_163 : (codeFrom L g d0).StepAt ⟨.load 163, w, p, x⟩ := by
  ev_load _ (by intro v; replay_to_site 0) trans [next_load_163]

theorem stepAt_load_164 : (codeFrom L g d0).StepAt ⟨.load 164, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2522), rfl, trivial⟩) ?_
  refine step_load_x (r := 2018) (cert_code% 2522) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 2523 (factsAt 2523 ⟨.load 164, w, p, (valueEx x [(2018, v)])⟩) :=
      hu.mono (holds_after (ds := [2018]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 2523) (liveT := Ref.live 2543)
      Rules.rulesFrame (Run.r2523_run L g (valueOf ⟨.load 164, w, p, (valueEx x [(2018, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_164 L g ⟨.load 164, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_164, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_164, hf']

theorem stepAt_matrixStore_2 : (codeFrom L g d0).StepAt ⟨.matrixStore 2, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2543), rfl, trivial⟩) ?_
  exact Code.step_stmatrix_mx (nv := fun recv => some (some ⟨.matrixStoreWr 2 recv, w, p, x⟩))
    (cert_code% 2543) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun own recv hl hall => by simp [codeFrom, next_matrixStore_2, stRecv, hl, hall])
    (fun own recv h => .inl (by
      simp only [codeFrom, next_matrixStore_2, stRecv]
      exact ite_eq_right h))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixStoreWr_2 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixStoreWr
    2 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2543), rfl, trivial⟩) ?_
  refine step_stmatrix_wr_x (cert_code% 2543) rfl rfl Nat.one_ne_zero (fun xa bs _ u hu => ?_)
  have h1 : At u 2544 (factsAt 2544 ⟨.matrixStoreWr 2 row, w, p, x⟩) := hu.mono
      (holds_sub hu.2.2.2.2 (by kernel_rfl))
  have hrun := SegD.run_land (liveS := Ref.live 2544) (liveT := Ref.live 2564)
    Rules.rulesFrame (Run.r2544_run L g (valueOf ⟨.matrixStoreWr 2 row, w, p, x⟩)) rfl
    (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl)
  rw [← valueOf_ex (by kernel_rfl)] at hrun
  exact cont_across (C := codeFrom L g d0)
      (d' := (after_matrixStoreWr_2 L g ⟨.matrixStoreWr 2 row, w, p, x⟩))
    h1 hrun rfl rfl trivial (by simp [codeFrom, next_matrixStoreWr_2])

theorem stepAt_matrixStore_3 : (codeFrom L g d0).StepAt ⟨.matrixStore 3, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2564), rfl, trivial⟩) ?_
  exact Code.step_stmatrix_mx (nv := fun recv => some (some ⟨.matrixStoreWr 3 recv, w, p, x⟩))
    (cert_code% 2564) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun own recv hl hall => by simp [codeFrom, next_matrixStore_3, stRecv, hl, hall])
    (fun own recv h => .inl (by
      simp only [codeFrom, next_matrixStore_3, stRecv]
      exact ite_eq_right h))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixStoreWr_3 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixStoreWr
    3 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2564), rfl, trivial⟩) ?_
  refine step_stmatrix_wr_x (cert_code% 2564) rfl rfl Nat.one_ne_zero (fun xa bs _ u hu => ?_)
  have h1 : At u 2565 (factsAt 2565 ⟨.matrixStoreWr 3 row, w, p, x⟩) := hu.mono
      (holds_sub hu.2.2.2.2 (by kernel_rfl))
  exact cont_at (C := codeFrom L g d0)
      (d' := (after_matrixStoreWr_3 L g ⟨.matrixStoreWr 3 row, w, p, x⟩))
    h1 rfl rfl trivial (by simp [codeFrom, next_matrixStoreWr_3])

theorem stepAt_warpMma_79 : (codeFrom L g d0).StepAt ⟨.warpMma 79, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2568), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2568) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2569
        (factsAt 2569 ⟨.warpMma 79, w, p, (valueEx x ([1728, 1729, 1730, 1731].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1728, 1729, 1730, 1731]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2569
        (factsAt 2569 ⟨.warpMma 79, w, p, (valueEx x ([1728, 1729, 1730, 1731].zip vs))⟩) 2570
        (facts (after_warpMma_79 L g ⟨.warpMma 79, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0) (d' := (after_warpMma_79 L g ⟨.warpMma 79, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_warpMma_79, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_warpMma_79, hf']

theorem stepAt_matrixLoad_38 : (codeFrom L g d0).StepAt ⟨.matrixLoad 38, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2570), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 38 bs, w, p, x⟩))
    (cert_code% 2570) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_38, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_38, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_38 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    38 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2570), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2570) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2571 (factsAt 2571 ⟨.matrixLoadMx 38 row, w, p,
          (valueEx x ([1746, 1747, 1748, 1749].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1746, 1747, 1748, 1749]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_38 L g ⟨.matrixLoadMx 38 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_38, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_38, hf']

theorem stepAt_load_165 : (codeFrom L g d0).StepAt ⟨.load 165, w, p, x⟩ := by
  ev_load _ (by intro v; replay_to_site 0) trans [next_load_165]

theorem stepAt_load_166 : (codeFrom L g d0).StepAt ⟨.load 166, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2572), rfl, trivial⟩) ?_
  refine step_load_x (r := 2020) (cert_code% 2572) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 2573 (factsAt 2573 ⟨.load 166, w, p, (valueEx x [(2020, v)])⟩) :=
      hu.mono (holds_after (ds := [2020]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 2573) (liveT := Ref.live 2593)
      Rules.rulesFrame (Run.r2573_run L g (valueOf ⟨.load 166, w, p, (valueEx x [(2020, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_166 L g ⟨.load 166, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_166, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_166, hf']

theorem stepAt_matrixStore_4 : (codeFrom L g d0).StepAt ⟨.matrixStore 4, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2593), rfl, trivial⟩) ?_
  exact Code.step_stmatrix_mx (nv := fun recv => some (some ⟨.matrixStoreWr 4 recv, w, p, x⟩))
    (cert_code% 2593) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun own recv hl hall => by simp [codeFrom, next_matrixStore_4, stRecv, hl, hall])
    (fun own recv h => .inl (by
      simp only [codeFrom, next_matrixStore_4, stRecv]
      exact ite_eq_right h))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixStoreWr_4 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixStoreWr
    4 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2593), rfl, trivial⟩) ?_
  refine step_stmatrix_wr_x (cert_code% 2593) rfl rfl Nat.one_ne_zero (fun xa bs _ u hu => ?_)
  have h1 : At u 2594 (factsAt 2594 ⟨.matrixStoreWr 4 row, w, p, x⟩) := hu.mono
      (holds_sub hu.2.2.2.2 (by kernel_rfl))
  have hrun := SegD.run_land (liveS := Ref.live 2594) (liveT := Ref.live 2614)
    Rules.rulesFrame (Run.r2594_run L g (valueOf ⟨.matrixStoreWr 4 row, w, p, x⟩)) rfl
    (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl)
  rw [← valueOf_ex (by kernel_rfl)] at hrun
  exact cont_across (C := codeFrom L g d0)
      (d' := (after_matrixStoreWr_4 L g ⟨.matrixStoreWr 4 row, w, p, x⟩))
    h1 hrun rfl rfl trivial (by simp [codeFrom, next_matrixStoreWr_4])

theorem stepAt_matrixStore_5 : (codeFrom L g d0).StepAt ⟨.matrixStore 5, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2614), rfl, trivial⟩) ?_
  exact Code.step_stmatrix_mx (nv := fun recv => some (some ⟨.matrixStoreWr 5 recv, w, p, x⟩))
    (cert_code% 2614) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun own recv hl hall => by simp [codeFrom, next_matrixStore_5, stRecv, hl, hall])
    (fun own recv h => .inl (by
      simp only [codeFrom, next_matrixStore_5, stRecv]
      exact ite_eq_right h))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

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

theorem stepAt_matrixStoreWr_5 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixStoreWr
    5 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2614), rfl, trivial⟩) ?_
  refine step_stmatrix_wr_x (cert_code% 2614) rfl rfl Nat.one_ne_zero (fun xa bs _ u hu => ?_)
  have h1 : At u 2615 (factsAt 2615 ⟨.matrixStoreWr 5 row, w, p, x⟩) := hu.mono
      (holds_sub hu.2.2.2.2 (by kernel_rfl))
  exact cont_at (C := codeFrom L g d0)
      (d' := (after_matrixStoreWr_5 L g ⟨.matrixStoreWr 5 row, w, p, x⟩))
    h1 rfl rfl trivial (by simp [codeFrom, next_matrixStoreWr_5])

theorem stepAt_warpMma_83 : (codeFrom L g d0).StepAt ⟨.warpMma 83, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2618), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2618) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2619
        (factsAt 2619 ⟨.warpMma 83, w, p, (valueEx x ([1758, 1759, 1760, 1761].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1758, 1759, 1760, 1761]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2619
        (factsAt 2619 ⟨.warpMma 83, w, p, (valueEx x ([1758, 1759, 1760, 1761].zip vs))⟩) 2620
        (facts (after_warpMma_83 L g ⟨.warpMma 83, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0) (d' := (after_warpMma_83 L g ⟨.warpMma 83, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_warpMma_83, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_warpMma_83, hf']

theorem stepAt_matrixLoad_39 : (codeFrom L g d0).StepAt ⟨.matrixLoad 39, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2620), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 39 bs, w, p, x⟩))
    (cert_code% 2620) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_39, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_39, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_39 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    39 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2620), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2620) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2621 (factsAt 2621 ⟨.matrixLoadMx 39 row, w, p,
          (valueEx x ([1776, 1777, 1778, 1779].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1776, 1777, 1778, 1779]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_39 L g ⟨.matrixLoadMx 39 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_39, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_39, hf']

theorem stepAt_load_167 : (codeFrom L g d0).StepAt ⟨.load 167, w, p, x⟩ := by
  ev_load _ (by intro v; replay_to_site 0) trans [next_load_167]

theorem stepAt_load_168 : (codeFrom L g d0).StepAt ⟨.load 168, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2622), rfl, trivial⟩) ?_
  refine step_load_x (r := 2022) (cert_code% 2622) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 2623 (factsAt 2623 ⟨.load 168, w, p, (valueEx x [(2022, v)])⟩) :=
      hu.mono (holds_after (ds := [2022]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 2623) (liveT := Ref.live 2643)
      Rules.rulesFrame (Run.r2623_run L g (valueOf ⟨.load 168, w, p, (valueEx x [(2022, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_168 L g ⟨.load 168, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_168, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_168, hf']

theorem stepAt_matrixStore_6 : (codeFrom L g d0).StepAt ⟨.matrixStore 6, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2643), rfl, trivial⟩) ?_
  exact Code.step_stmatrix_mx (nv := fun recv => some (some ⟨.matrixStoreWr 6 recv, w, p, x⟩))
    (cert_code% 2643) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun own recv hl hall => by simp [codeFrom, next_matrixStore_6, stRecv, hl, hall])
    (fun own recv h => .inl (by
      simp only [codeFrom, next_matrixStore_6, stRecv]
      exact ite_eq_right h))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixStoreWr_6 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixStoreWr
    6 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2643), rfl, trivial⟩) ?_
  refine step_stmatrix_wr_x (cert_code% 2643) rfl rfl Nat.one_ne_zero (fun xa bs _ u hu => ?_)
  have h1 : At u 2644 (factsAt 2644 ⟨.matrixStoreWr 6 row, w, p, x⟩) := hu.mono
      (holds_sub hu.2.2.2.2 (by kernel_rfl))
  have hrun := SegD.run_land (liveS := Ref.live 2644) (liveT := Ref.live 2664)
    Rules.rulesFrame (Run.r2644_run L g (valueOf ⟨.matrixStoreWr 6 row, w, p, x⟩)) rfl
    (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl)
  rw [← valueOf_ex (by kernel_rfl)] at hrun
  exact cont_across (C := codeFrom L g d0)
      (d' := (after_matrixStoreWr_6 L g ⟨.matrixStoreWr 6 row, w, p, x⟩))
    h1 hrun rfl rfl trivial (by simp [codeFrom, next_matrixStoreWr_6])

theorem stepAt_matrixStore_7 : (codeFrom L g d0).StepAt ⟨.matrixStore 7, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2664), rfl, trivial⟩) ?_
  exact Code.step_stmatrix_mx (nv := fun recv => some (some ⟨.matrixStoreWr 7 recv, w, p, x⟩))
    (cert_code% 2664) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun own recv hl hall => by simp [codeFrom, next_matrixStore_7, stRecv, hl, hall])
    (fun own recv h => .inl (by
      simp only [codeFrom, next_matrixStore_7, stRecv]
      exact ite_eq_right h))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixStoreWr_7 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixStoreWr
    7 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2664), rfl, trivial⟩) ?_
  refine step_stmatrix_wr_x (cert_code% 2664) rfl rfl Nat.one_ne_zero (fun xa bs _ u hu => ?_)
  have h1 : At u 2665 (factsAt 2665 ⟨.matrixStoreWr 7 row, w, p, x⟩) := hu.mono
      (holds_sub hu.2.2.2.2 (by kernel_rfl))
  exact cont_at (C := codeFrom L g d0)
      (d' := (after_matrixStoreWr_7 L g ⟨.matrixStoreWr 7 row, w, p, x⟩))
    h1 rfl rfl trivial (by simp [codeFrom, next_matrixStoreWr_7])

theorem stepAt_warpMma_87 : (codeFrom L g d0).StepAt ⟨.warpMma 87, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2668), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2668) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2669
        (factsAt 2669 ⟨.warpMma 87, w, p, (valueEx x ([1788, 1789, 1790, 1791].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1788, 1789, 1790, 1791]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2669
        (factsAt 2669 ⟨.warpMma 87, w, p, (valueEx x ([1788, 1789, 1790, 1791].zip vs))⟩) 2670
        (facts (after_warpMma_87 L g ⟨.warpMma 87, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0) (d' := (after_warpMma_87 L g ⟨.warpMma 87, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_warpMma_87, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_warpMma_87, hf']

theorem stepAt_matrixLoad_40 : (codeFrom L g d0).StepAt ⟨.matrixLoad 40, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2670), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 40 bs, w, p, x⟩))
    (cert_code% 2670) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_40, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_40, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_40 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    40 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2670), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2670) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2671 (factsAt 2671 ⟨.matrixLoadMx 40 row, w, p,
          (valueEx x ([1806, 1807, 1808, 1809].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1806, 1807, 1808, 1809]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_40 L g ⟨.matrixLoadMx 40 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_40, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_40, hf']

theorem stepAt_load_169 : (codeFrom L g d0).StepAt ⟨.load 169, w, p, x⟩ := by
  ev_load _ (by intro v; replay_to_site 0) trans [next_load_169]

theorem stepAt_load_170 : (codeFrom L g d0).StepAt ⟨.load 170, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2672), rfl, trivial⟩) ?_
  refine step_load_x (r := 2024) (cert_code% 2672) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 2673 (factsAt 2673 ⟨.load 170, w, p, (valueEx x [(2024, v)])⟩) :=
      hu.mono (holds_after (ds := [2024]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 2673) (liveT := Ref.live 2693)
      Rules.rulesFrame (Run.r2673_run L g (valueOf ⟨.load 170, w, p, (valueEx x [(2024, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_170 L g ⟨.load 170, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_170, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_170, hf']

theorem stepAt_matrixStore_8 : (codeFrom L g d0).StepAt ⟨.matrixStore 8, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2693), rfl, trivial⟩) ?_
  exact Code.step_stmatrix_mx (nv := fun recv => some (some ⟨.matrixStoreWr 8 recv, w, p, x⟩))
    (cert_code% 2693) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun own recv hl hall => by simp [codeFrom, next_matrixStore_8, stRecv, hl, hall])
    (fun own recv h => .inl (by
      simp only [codeFrom, next_matrixStore_8, stRecv]
      exact ite_eq_right h))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixStoreWr_8 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixStoreWr
    8 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2693), rfl, trivial⟩) ?_
  refine step_stmatrix_wr_x (cert_code% 2693) rfl rfl Nat.one_ne_zero (fun xa bs _ u hu => ?_)
  have h1 : At u 2694 (factsAt 2694 ⟨.matrixStoreWr 8 row, w, p, x⟩) := hu.mono
      (holds_sub hu.2.2.2.2 (by kernel_rfl))
  have hrun := SegD.run_land (liveS := Ref.live 2694) (liveT := Ref.live 2714)
    Rules.rulesFrame (Run.r2694_run L g (valueOf ⟨.matrixStoreWr 8 row, w, p, x⟩)) rfl
    (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl)
  rw [← valueOf_ex (by kernel_rfl)] at hrun
  exact cont_across (C := codeFrom L g d0)
      (d' := (after_matrixStoreWr_8 L g ⟨.matrixStoreWr 8 row, w, p, x⟩))
    h1 hrun rfl rfl trivial (by simp [codeFrom, next_matrixStoreWr_8])

theorem stepAt_matrixStore_9 : (codeFrom L g d0).StepAt ⟨.matrixStore 9, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2714), rfl, trivial⟩) ?_
  exact Code.step_stmatrix_mx (nv := fun recv => some (some ⟨.matrixStoreWr 9 recv, w, p, x⟩))
    (cert_code% 2714) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun own recv hl hall => by simp [codeFrom, next_matrixStore_9, stRecv, hl, hall])
    (fun own recv h => .inl (by
      simp only [codeFrom, next_matrixStore_9, stRecv]
      exact ite_eq_right h))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixStoreWr_9 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixStoreWr
    9 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2714), rfl, trivial⟩) ?_
  refine step_stmatrix_wr_x (cert_code% 2714) rfl rfl Nat.one_ne_zero (fun xa bs _ u hu => ?_)
  have h1 : At u 2715 (factsAt 2715 ⟨.matrixStoreWr 9 row, w, p, x⟩) := hu.mono
      (holds_sub hu.2.2.2.2 (by kernel_rfl))
  exact cont_at (C := codeFrom L g d0)
      (d' := (after_matrixStoreWr_9 L g ⟨.matrixStoreWr 9 row, w, p, x⟩))
    h1 rfl rfl trivial (by simp [codeFrom, next_matrixStoreWr_9])

theorem stepAt_warpMma_91 : (codeFrom L g d0).StepAt ⟨.warpMma 91, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2718), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2718) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2719
        (factsAt 2719 ⟨.warpMma 91, w, p, (valueEx x ([1818, 1819, 1820, 1821].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1818, 1819, 1820, 1821]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2719
        (factsAt 2719 ⟨.warpMma 91, w, p, (valueEx x ([1818, 1819, 1820, 1821].zip vs))⟩) 2720
        (facts (after_warpMma_91 L g ⟨.warpMma 91, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0) (d' := (after_warpMma_91 L g ⟨.warpMma 91, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_warpMma_91, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_warpMma_91, hf']

theorem stepAt_matrixLoad_41 : (codeFrom L g d0).StepAt ⟨.matrixLoad 41, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2720), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 41 bs, w, p, x⟩))
    (cert_code% 2720) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_41, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_41, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_41 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    41 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2720), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2720) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2721 (factsAt 2721 ⟨.matrixLoadMx 41 row, w, p,
          (valueEx x ([1836, 1837, 1838, 1839].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1836, 1837, 1838, 1839]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_41 L g ⟨.matrixLoadMx 41 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_41, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_41, hf']

theorem stepAt_load_171 : (codeFrom L g d0).StepAt ⟨.load 171, w, p, x⟩ := by
  ev_load _ (by intro v; replay_to_site 0) trans [next_load_171]

theorem stepAt_load_172 : (codeFrom L g d0).StepAt ⟨.load 172, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2722), rfl, trivial⟩) ?_
  refine step_load_x (r := 2026) (cert_code% 2722) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 2723 (factsAt 2723 ⟨.load 172, w, p, (valueEx x [(2026, v)])⟩) :=
      hu.mono (holds_after (ds := [2026]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 2723) (liveT := Ref.live 2743)
      Rules.rulesFrame (Run.r2723_run L g (valueOf ⟨.load 172, w, p, (valueEx x [(2026, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_172 L g ⟨.load 172, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_172, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_172, hf']

theorem stepAt_matrixStore_10 : (codeFrom L g d0).StepAt ⟨.matrixStore 10, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2743), rfl, trivial⟩) ?_
  exact Code.step_stmatrix_mx (nv := fun recv => some (some ⟨.matrixStoreWr 10 recv, w, p, x⟩))
    (cert_code% 2743) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun own recv hl hall => by simp [codeFrom, next_matrixStore_10, stRecv, hl, hall])
    (fun own recv h => .inl (by
      simp only [codeFrom, next_matrixStore_10, stRecv]
      exact ite_eq_right h))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixStoreWr_10 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨
    .matrixStoreWr 10 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2743), rfl, trivial⟩) ?_
  refine step_stmatrix_wr_x (cert_code% 2743) rfl rfl Nat.one_ne_zero (fun xa bs _ u hu => ?_)
  have h1 : At u 2744 (factsAt 2744 ⟨.matrixStoreWr 10 row, w, p, x⟩) := hu.mono
      (holds_sub hu.2.2.2.2 (by kernel_rfl))
  have hrun := SegD.run_land (liveS := Ref.live 2744) (liveT := Ref.live 2764)
    Rules.rulesFrame (Run.r2744_run L g (valueOf ⟨.matrixStoreWr 10 row, w, p, x⟩)) rfl
    (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl)
  rw [← valueOf_ex (by kernel_rfl)] at hrun
  exact cont_across (C := codeFrom L g d0)
      (d' := (after_matrixStoreWr_10 L g ⟨.matrixStoreWr 10 row, w, p, x⟩))
    h1 hrun rfl rfl trivial (by simp [codeFrom, next_matrixStoreWr_10])

theorem stepAt_matrixStore_11 : (codeFrom L g d0).StepAt ⟨.matrixStore 11, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2764), rfl, trivial⟩) ?_
  exact Code.step_stmatrix_mx (nv := fun recv => some (some ⟨.matrixStoreWr 11 recv, w, p, x⟩))
    (cert_code% 2764) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun own recv hl hall => by simp [codeFrom, next_matrixStore_11, stRecv, hl, hall])
    (fun own recv h => .inl (by
      simp only [codeFrom, next_matrixStore_11, stRecv]
      exact ite_eq_right h))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixStoreWr_11 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨
    .matrixStoreWr 11 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2764), rfl, trivial⟩) ?_
  refine step_stmatrix_wr_x (cert_code% 2764) rfl rfl Nat.one_ne_zero (fun xa bs _ u hu => ?_)
  have h1 : At u 2765 (factsAt 2765 ⟨.matrixStoreWr 11 row, w, p, x⟩) := hu.mono
      (holds_sub hu.2.2.2.2 (by kernel_rfl))
  exact cont_at (C := codeFrom L g d0)
      (d' := (after_matrixStoreWr_11 L g ⟨.matrixStoreWr 11 row, w, p, x⟩))
    h1 rfl rfl trivial (by simp [codeFrom, next_matrixStoreWr_11])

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

theorem stepAt_warpMma_95 : (codeFrom L g d0).StepAt ⟨.warpMma 95, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2768), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2768) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2769
        (factsAt 2769 ⟨.warpMma 95, w, p, (valueEx x ([1848, 1849, 1850, 1851].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1848, 1849, 1850, 1851]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2769
        (factsAt 2769 ⟨.warpMma 95, w, p, (valueEx x ([1848, 1849, 1850, 1851].zip vs))⟩) 2770
        (facts (after_warpMma_95 L g ⟨.warpMma 95, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0) (d' := (after_warpMma_95 L g ⟨.warpMma 95, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_warpMma_95, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_warpMma_95, hf']

theorem stepAt_matrixLoad_42 : (codeFrom L g d0).StepAt ⟨.matrixLoad 42, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2770), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 42 bs, w, p, x⟩))
    (cert_code% 2770) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_42, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_42, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_42 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    42 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2770), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2770) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2771 (factsAt 2771 ⟨.matrixLoadMx 42 row, w, p,
          (valueEx x ([1866, 1867, 1868, 1869].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1866, 1867, 1868, 1869]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_42 L g ⟨.matrixLoadMx 42 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_42, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_42, hf']

theorem stepAt_load_173 : (codeFrom L g d0).StepAt ⟨.load 173, w, p, x⟩ := by
  ev_load _ (by intro v; replay_to_site 0) trans [next_load_173]

theorem stepAt_load_174 : (codeFrom L g d0).StepAt ⟨.load 174, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2772), rfl, trivial⟩) ?_
  refine step_load_x (r := 2028) (cert_code% 2772) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 2773 (factsAt 2773 ⟨.load 174, w, p, (valueEx x [(2028, v)])⟩) :=
      hu.mono (holds_after (ds := [2028]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 2773) (liveT := Ref.live 2793)
      Rules.rulesFrame (Run.r2773_run L g (valueOf ⟨.load 174, w, p, (valueEx x [(2028, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_174 L g ⟨.load 174, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_174, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_174, hf']

theorem stepAt_matrixStore_12 : (codeFrom L g d0).StepAt ⟨.matrixStore 12, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2793), rfl, trivial⟩) ?_
  exact Code.step_stmatrix_mx (nv := fun recv => some (some ⟨.matrixStoreWr 12 recv, w, p, x⟩))
    (cert_code% 2793) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun own recv hl hall => by simp [codeFrom, next_matrixStore_12, stRecv, hl, hall])
    (fun own recv h => .inl (by
      simp only [codeFrom, next_matrixStore_12, stRecv]
      exact ite_eq_right h))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixStoreWr_12 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨
    .matrixStoreWr 12 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2793), rfl, trivial⟩) ?_
  refine step_stmatrix_wr_x (cert_code% 2793) rfl rfl Nat.one_ne_zero (fun xa bs _ u hu => ?_)
  have h1 : At u 2794 (factsAt 2794 ⟨.matrixStoreWr 12 row, w, p, x⟩) := hu.mono
      (holds_sub hu.2.2.2.2 (by kernel_rfl))
  have hrun := SegD.run_land (liveS := Ref.live 2794) (liveT := Ref.live 2814)
    Rules.rulesFrame (Run.r2794_run L g (valueOf ⟨.matrixStoreWr 12 row, w, p, x⟩)) rfl
    (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl)
  rw [← valueOf_ex (by kernel_rfl)] at hrun
  exact cont_across (C := codeFrom L g d0)
      (d' := (after_matrixStoreWr_12 L g ⟨.matrixStoreWr 12 row, w, p, x⟩))
    h1 hrun rfl rfl trivial (by simp [codeFrom, next_matrixStoreWr_12])

theorem stepAt_matrixStore_13 : (codeFrom L g d0).StepAt ⟨.matrixStore 13, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2814), rfl, trivial⟩) ?_
  exact Code.step_stmatrix_mx (nv := fun recv => some (some ⟨.matrixStoreWr 13 recv, w, p, x⟩))
    (cert_code% 2814) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun own recv hl hall => by simp [codeFrom, next_matrixStore_13, stRecv, hl, hall])
    (fun own recv h => .inl (by
      simp only [codeFrom, next_matrixStore_13, stRecv]
      exact ite_eq_right h))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixStoreWr_13 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨
    .matrixStoreWr 13 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2814), rfl, trivial⟩) ?_
  refine step_stmatrix_wr_x (cert_code% 2814) rfl rfl Nat.one_ne_zero (fun xa bs _ u hu => ?_)
  have h1 : At u 2815 (factsAt 2815 ⟨.matrixStoreWr 13 row, w, p, x⟩) := hu.mono
      (holds_sub hu.2.2.2.2 (by kernel_rfl))
  exact cont_at (C := codeFrom L g d0)
      (d' := (after_matrixStoreWr_13 L g ⟨.matrixStoreWr 13 row, w, p, x⟩))
    h1 rfl rfl trivial (by simp [codeFrom, next_matrixStoreWr_13])

theorem stepAt_warpMma_99 : (codeFrom L g d0).StepAt ⟨.warpMma 99, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2818), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2818) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2819
        (factsAt 2819 ⟨.warpMma 99, w, p, (valueEx x ([1878, 1879, 1880, 1881].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1878, 1879, 1880, 1881]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2819
        (factsAt 2819 ⟨.warpMma 99, w, p, (valueEx x ([1878, 1879, 1880, 1881].zip vs))⟩) 2820
        (facts (after_warpMma_99 L g ⟨.warpMma 99, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0) (d' := (after_warpMma_99 L g ⟨.warpMma 99, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_warpMma_99, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_warpMma_99, hf']

theorem stepAt_matrixLoad_43 : (codeFrom L g d0).StepAt ⟨.matrixLoad 43, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2820), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 43 bs, w, p, x⟩))
    (cert_code% 2820) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_43, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_43, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_43 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    43 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2820), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2820) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2821 (factsAt 2821 ⟨.matrixLoadMx 43 row, w, p,
          (valueEx x ([1896, 1897, 1898, 1899].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1896, 1897, 1898, 1899]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_43 L g ⟨.matrixLoadMx 43 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_43, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_43, hf']

theorem stepAt_load_175 : (codeFrom L g d0).StepAt ⟨.load 175, w, p, x⟩ := by
  ev_load _ (by intro v; replay_to_site 0) trans [next_load_175]

theorem stepAt_load_176 : (codeFrom L g d0).StepAt ⟨.load 176, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2822), rfl, trivial⟩) ?_
  refine step_load_x (r := 2030) (cert_code% 2822) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal .same 32 bs = .ok v := hv
    have h1 : At u 2823 (factsAt 2823 ⟨.load 176, w, p, (valueEx x [(2030, v)])⟩) :=
      hu.mono (holds_after (ds := [2030]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 2823) (liveT := Ref.live 2843)
      Rules.rulesFrame (Run.r2823_run L g (valueOf ⟨.load 176, w, p, (valueEx x [(2030, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_176 L g ⟨.load 176, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_176, hv'])
  · have hf' : ldVal .same 32 bs = .error f := hf
    simp [codeFrom, next_load_176, hf']

theorem stepAt_matrixStore_14 : (codeFrom L g d0).StepAt ⟨.matrixStore 14, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2843), rfl, trivial⟩) ?_
  exact Code.step_stmatrix_mx (nv := fun recv => some (some ⟨.matrixStoreWr 14 recv, w, p, x⟩))
    (cert_code% 2843) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun own recv hl hall => by simp [codeFrom, next_matrixStore_14, stRecv, hl, hall])
    (fun own recv h => .inl (by
      simp only [codeFrom, next_matrixStore_14, stRecv]
      exact ite_eq_right h))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixStoreWr_14 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨
    .matrixStoreWr 14 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2843), rfl, trivial⟩) ?_
  refine step_stmatrix_wr_x (cert_code% 2843) rfl rfl Nat.one_ne_zero (fun xa bs _ u hu => ?_)
  have h1 : At u 2844 (factsAt 2844 ⟨.matrixStoreWr 14 row, w, p, x⟩) := hu.mono
      (holds_sub hu.2.2.2.2 (by kernel_rfl))
  have hrun := SegD.run_land (liveS := Ref.live 2844) (liveT := Ref.live 2864)
    Rules.rulesFrame (Run.r2844_run L g (valueOf ⟨.matrixStoreWr 14 row, w, p, x⟩)) rfl
    (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl)
  rw [← valueOf_ex (by kernel_rfl)] at hrun
  exact cont_across (C := codeFrom L g d0)
      (d' := (after_matrixStoreWr_14 L g ⟨.matrixStoreWr 14 row, w, p, x⟩))
    h1 hrun rfl rfl trivial (by simp [codeFrom, next_matrixStoreWr_14])

theorem stepAt_matrixStore_15 : (codeFrom L g d0).StepAt ⟨.matrixStore 15, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2864), rfl, trivial⟩) ?_
  exact Code.step_stmatrix_mx (nv := fun recv => some (some ⟨.matrixStoreWr 15 recv, w, p, x⟩))
    (cert_code% 2864) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun own recv hl hall => by simp [codeFrom, next_matrixStore_15, stRecv, hl, hall])
    (fun own recv h => .inl (by
      simp only [codeFrom, next_matrixStore_15, stRecv]
      exact ite_eq_right h))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixStoreWr_15 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨
    .matrixStoreWr 15 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2864), rfl, trivial⟩) ?_
  refine step_stmatrix_wr_x (cert_code% 2864) rfl rfl Nat.one_ne_zero (fun xa bs _ u hu => ?_)
  have h1 : At u 2865 (factsAt 2865 ⟨.matrixStoreWr 15 row, w, p, x⟩) := hu.mono
      (holds_sub hu.2.2.2.2 (by kernel_rfl))
  exact cont_at (C := codeFrom L g d0)
      (d' := (after_matrixStoreWr_15 L g ⟨.matrixStoreWr 15 row, w, p, x⟩))
    h1 rfl rfl trivial (by simp [codeFrom, next_matrixStoreWr_15])

theorem stepAt_warpMma_103 : (codeFrom L g d0).StepAt ⟨.warpMma 103, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2868), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2868) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2869
        (factsAt 2869 ⟨.warpMma 103, w, p, (valueEx x ([1908, 1909, 1910, 1911].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1908, 1909, 1910, 1911]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 2869) (liveT := Ref.live 2889)
      Rules.rulesFrame (Run.r2869_run L g
          (valueOf ⟨.warpMma 103, w, p, (valueEx x ([1908, 1909, 1910, 1911].zip vs))⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0)
        (d' := (after_warpMma_103 L g ⟨.warpMma 103, w, p, x⟩ vs))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_warpMma_103, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_warpMma_103, hf']

theorem stepAt_matrixStore_16 : (codeFrom L g d0).StepAt ⟨.matrixStore 16, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2889), rfl, trivial⟩) ?_
  exact Code.step_stmatrix_mx (nv := fun recv => some (some ⟨.matrixStoreWr 16 recv, w, p, x⟩))
    (cert_code% 2889) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun own recv hl hall => by simp [codeFrom, next_matrixStore_16, stRecv, hl, hall])
    (fun own recv h => .inl (by
      simp only [codeFrom, next_matrixStore_16, stRecv]
      exact ite_eq_right h))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixStoreWr_16 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨
    .matrixStoreWr 16 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2889), rfl, trivial⟩) ?_
  refine step_stmatrix_wr_x (cert_code% 2889) rfl rfl Nat.one_ne_zero (fun xa bs _ u hu => ?_)
  have h1 : At u 2890 (factsAt 2890 ⟨.matrixStoreWr 16 row, w, p, x⟩) := hu.mono
      (holds_sub hu.2.2.2.2 (by kernel_rfl))
  have hrun := SegD.run_land (liveS := Ref.live 2890) (liveT := Ref.live 2910)
    Rules.rulesFrame (Run.r2890_run L g (valueOf ⟨.matrixStoreWr 16 row, w, p, x⟩)) rfl
    (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl)
  rw [← valueOf_ex (by kernel_rfl)] at hrun
  exact cont_across (C := codeFrom L g d0)
      (d' := (after_matrixStoreWr_16 L g ⟨.matrixStoreWr 16 row, w, p, x⟩))
    h1 hrun rfl rfl trivial (by simp [codeFrom, next_matrixStoreWr_16])

theorem stepAt_matrixStore_17 : (codeFrom L g d0).StepAt ⟨.matrixStore 17, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2910), rfl, trivial⟩) ?_
  exact Code.step_stmatrix_mx (nv := fun recv => some (some ⟨.matrixStoreWr 17 recv, w, p, x⟩))
    (cert_code% 2910) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun own recv hl hall => by simp [codeFrom, next_matrixStore_17, stRecv, hl, hall])
    (fun own recv h => .inl (by
      simp only [codeFrom, next_matrixStore_17, stRecv]
      exact ite_eq_right h))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixStoreWr_17 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨
    .matrixStoreWr 17 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2910), rfl, trivial⟩) ?_
  refine step_stmatrix_wr_x (cert_code% 2910) rfl rfl Nat.one_ne_zero (fun xa bs _ u hu => ?_)
  have h1 : At u 2911 (factsAt 2911 ⟨.matrixStoreWr 17 row, w, p, x⟩) := hu.mono
      (holds_sub hu.2.2.2.2 (by kernel_rfl))
  have hctl : Seg kernel Assumptions.all L g 2 2911
      (factsAt 2911 ⟨.matrixStoreWr 17 row, w, p, x⟩) 2913
      (facts (after_matrixStoreWr_17 L g ⟨.matrixStoreWr 17 row, w, p, x⟩)) := by
    replay_segment
  exact cont_seg (C := codeFrom L g d0)
      (d' := (after_matrixStoreWr_17 L g ⟨.matrixStoreWr 17 row, w, p, x⟩))
    h1 hctl rfl rfl trivial (by simp [codeFrom, next_matrixStoreWr_17])

theorem stepAt_fenceProxy_2 : (codeFrom L g d0).StepAt ⟨.fenceProxy 2, w, p, x⟩ := by
  ev_issue _ (by
    cases h : p 72
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine Local.site ⟨1, ?_⟩ rfl rfl trivial
      refine replaySegment (path := V5.Cert.pathOfPcs kernel [2915])
        (V5.Cert.checkCodeTable_pathOfPcs _ _) ?_
      intro R cf
      refine ⟨⟨2916, V5.Cert.toRegsOver (factsAt 2914 ⟨.fenceProxy 2, w, p, x⟩) R,
        cf, 0, [], none⟩, ?run, ?facts⟩
      case run =>
        exact V5.Cert.execPath_step rfl
          (V5.Cert.execInstr_guarded_skip_mk (p := 72) (neg := false) (by rw [← h]; rfl))
          (V5.Cert.execPath_nil _ _ _ _)
      case facts =>
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        holds_facts
    · simp only [↓reduceIte]
      refine Local.site ⟨4, ?_⟩ rfl rfl trivial
      refine replaySegment (path := V5.Cert.pathOfPcs kernel [2915, 2917, 2918, 2919])
        (V5.Cert.checkCodeTable_pathOfPcs _ _) ?_
      intro R cf
      refine ⟨?u, ?run, ?facts⟩
      case run =>
        refine V5.Cert.execPath_step rfl
          (V5.Cert.execInstr_guarded_take (neg := false) rfl ?_ rfl rfl) ?_
        · change _ = some (Value.pred true)
          rw [← h]
          rfl
        · rfl
      case facts =>
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        holds_facts <;> rfl)
    trans [next_fenceProxy_2, after_fenceProxy_2]

theorem stepAt_mbarArrive_4 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.mbarArrive 4, w, p,
    x⟩ := by
  ev_arrive (after_mbarArrive_4 L g ⟨.mbarArrive 4, w, p, x⟩)
    (by
      unfold after_mbarArrive_4
      dsimp only
      refine Local.ite (fun _ => ?_) (fun _ => ?_)
      · exact Local.cut (by lseg) (local_tail_2927 hL _ _ _ _)
      · lsite)
    trans [next_mbarArrive_4]

private theorem local_mbarArrive_5_t_seg1a (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) (h73 : p 73 = true) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.mbarArrive 5).pc + 1)
      (factsAt (Site.mbarArrive 5).pc ⟨.mbarArrive 5, w, p, x⟩) 2933
      (factsAt 2933 ⟨.mbarArrive 5,
        setW [(2038, addi (w 2108) 1)] w,
        setP [(74, scmpi .eq .b (addi (w 2108) 1) 3)] p, x⟩) := by
  lseg

private theorem local_mbarArrive_5_t_seg1b (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) :
    ∃ n, Seg kernel Assumptions.all L g n 2933
      (factsAt 2933 ⟨.mbarArrive 5, w, p, x⟩) 2938
      (factsAt 2938 ⟨.mbarArrive 5,
        setW [(2108, sel (p 74) (i32 0) (w 2038)),
          (2107, xor32 (w 2107) (sel (p 74) (i32 1) (i32 0))),
          (2040, addi (w 2110) 1)] w,
        setP [(75, scmpi .eq .b (addi (w 2110) 1) 2)] p, x⟩) := by
  lseg

private theorem local_mbarArrive_5_t_seg1c (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) :
    ∃ n, Seg kernel Assumptions.all L g n 2938
      (factsAt 2938 ⟨.mbarArrive 5, w, p, x⟩) 2943
      (factsAt 2943 ⟨.mbarArrive 5,
        setW [(2110, sel (p 75) (i32 0) (w 2040)),
          (2109, xor32 (w 2109) (sel (p 75) (i32 1) (i32 0))),
          (2106, addi (w 2106) 1)] w,
        setP [(76, scmpi .eq .b (addi (w 2106) 1) 0)] p, x⟩) := by
  lseg

private theorem local_mbarArrive_5_t_t (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h73 : p 73 = true) (h76 : scmpi .eq .b (addi (w 2106) 1) 0 = true) :
    Local (codeFrom L g d0) 2943
      (factsAt 2943 ⟨.mbarArrive 5,
        setW [(2110, sel (scmpi .eq .b (addi (w 2110) 1) 2) (i32 0) (addi (w 2110) 1)),
          (2109, xor32 (w 2109) (sel (scmpi .eq .b (addi (w 2110) 1) 2) (i32 1) (i32 0))),
          (2106, addi (w 2106) 1)]
          (setW [(2108, sel (scmpi .eq .b (addi (w 2108) 1) 3) (i32 0) (addi (w 2108) 1)),
            (2107, xor32 (w 2107) (sel (scmpi .eq .b (addi (w 2108) 1) 3) (i32 1) (i32 0))),
            (2040, addi (w 2110) 1)]
            (setW [(2038, addi (w 2108) 1)] w)),
        setP [(76, true)]
          (setP [(75, scmpi .eq .b (addi (w 2110) 1) 2)]
            (setP [(74, scmpi .eq .b (addi (w 2108) 1) 3)] p)), x⟩)
      (some (some (after_mbarArrive_5 L g ⟨.mbarArrive 5, w, p, x⟩))) := by
  unfold after_mbarArrive_5
  dsimp only
  simp only [h73, h76, ↓reduceIte]
  lsite

private theorem local_mbarArrive_5_t_f_t_core (w : Nat → BitVec 64) (p : Nat → Bool)
    (x : Nat → Value) (v2110 v2109 v2106 v2108 v2107 v2040 v2038 : BitVec 64) (p75 p74 : Bool)
    (h70 : scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128 = true) :
    Local (codeFrom L g d0) 2943
      (factsAt 2943 ⟨.mbarArrive 5,
        setW [(2110, v2110), (2109, v2109), (2106, v2106)]
          (setW [(2108, v2108), (2107, v2107), (2040, v2040)]
            (setW [(2038, v2038)] w)),
        setP [(76, false)] (setP [(75, p75)] (setP [(74, p74)] p)), x⟩)
      (some (some ⟨.mbarWait 7,
        setW [(2108, v2108), (2107, v2107), (2110, v2110), (2109, v2109), (2106, v2106),
          (1151, addi (add32 (sreg L.sharedBase) (shl v2110 3)) 98368),
          (1152, i32 10000000)] w, p, x⟩)) := by
  lsite

private theorem local_mbarArrive_5_t_f_t (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h73 : p 73 = true) (h76 : scmpi .eq .b (addi (w 2106) 1) 0 = false)
    (h70 : scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128 = true) :
    Local (codeFrom L g d0) 2943
      (factsAt 2943 ⟨.mbarArrive 5,
        setW [(2110, sel (scmpi .eq .b (addi (w 2110) 1) 2) (i32 0) (addi (w 2110) 1)),
          (2109, xor32 (w 2109) (sel (scmpi .eq .b (addi (w 2110) 1) 2) (i32 1) (i32 0))),
          (2106, addi (w 2106) 1)]
          (setW [(2108, sel (scmpi .eq .b (addi (w 2108) 1) 3) (i32 0) (addi (w 2108) 1)),
            (2107, xor32 (w 2107) (sel (scmpi .eq .b (addi (w 2108) 1) 3) (i32 1) (i32 0))),
            (2040, addi (w 2110) 1)]
            (setW [(2038, addi (w 2108) 1)] w)),
        setP [(76, false)]
          (setP [(75, scmpi .eq .b (addi (w 2110) 1) 2)]
            (setP [(74, scmpi .eq .b (addi (w 2108) 1) 3)] p)), x⟩)
      (some (some (after_mbarArrive_5 L g ⟨.mbarArrive 5, w, p, x⟩))) := by
  unfold after_mbarArrive_5
  dsimp only
  simp only [h73, h76, h70, Bool.false_eq_true, ↓reduceIte]
  exact local_mbarArrive_5_t_f_t_core w p x _ _ _ _ _ _ _ _ _ h70

private theorem local_mbarArrive_5_t_f_f (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h73 : p 73 = true) (h76 : scmpi .eq .b (addi (w 2106) 1) 0 = false)
    (h70 : scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128 = false) :
    Local (codeFrom L g d0) 2943
      (factsAt 2943 ⟨.mbarArrive 5,
        setW [(2110, sel (scmpi .eq .b (addi (w 2110) 1) 2) (i32 0) (addi (w 2110) 1)),
          (2109, xor32 (w 2109) (sel (scmpi .eq .b (addi (w 2110) 1) 2) (i32 1) (i32 0))),
          (2106, addi (w 2106) 1)]
          (setW [(2108, sel (scmpi .eq .b (addi (w 2108) 1) 3) (i32 0) (addi (w 2108) 1)),
            (2107, xor32 (w 2107) (sel (scmpi .eq .b (addi (w 2108) 1) 3) (i32 1) (i32 0))),
            (2040, addi (w 2110) 1)]
            (setW [(2038, addi (w 2108) 1)] w)),
        setP [(76, false)]
          (setP [(75, scmpi .eq .b (addi (w 2110) 1) 2)]
            (setP [(74, scmpi .eq .b (addi (w 2108) 1) 3)] p)), x⟩)
      (some (some (after_mbarArrive_5 L g ⟨.mbarArrive 5, w, p, x⟩))) := by
  unfold after_mbarArrive_5
  dsimp only
  simp only [h73, h76, h70, Bool.false_eq_true, ↓reduceIte]
  lsite

private theorem local_mbarArrive_5_f (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h73 : p 73 = false) :
    Local (codeFrom L g d0) ((Site.mbarArrive 5).pc + 1)
      (factsAt (Site.mbarArrive 5).pc ⟨.mbarArrive 5, w, p, x⟩)
      (some (some (after_mbarArrive_5 L g ⟨.mbarArrive 5, w, p, x⟩))) := by
  unfold after_mbarArrive_5
  dsimp only
  simp only [h73, Bool.false_eq_true, ↓reduceIte]
  lsite

theorem stepAt_mbarArrive_5 : (codeFrom L g d0).StepAt ⟨.mbarArrive 5, w, p, x⟩ := by
  ev_arrive (some (some (after_mbarArrive_5 L g ⟨.mbarArrive 5, w, p, x⟩)))
    (by
      cases h73 : p 73
      · exact local_mbarArrive_5_f w p x h73
      · refine Local.cut (local_mbarArrive_5_t_seg1a w p x h73)
          (Local.cut (local_mbarArrive_5_t_seg1b _ _ x)
            (Local.cut (local_mbarArrive_5_t_seg1c _ _ x) ?_))
        dsimp only [setW, setP, List.lookup]
        cases h76 : scmpi .eq .b (addi (w 2106) 1) 0
        · cases h70 : scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128
          · simpa [h76] using local_mbarArrive_5_t_f_f w p x h73 h76 h70
          · simpa [h76] using local_mbarArrive_5_t_f_t w p x h73 h76 h70
        · simpa [h76] using local_mbarArrive_5_t_t w p x h73 h76)
    trans [next_mbarArrive_5]

private theorem local_mbarWait_9_f (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value) :
    Local (codeFrom L g d0) ((Site.mbarWait 9).pc + 1)
      ((3435, Value.pred false) :: factsAt (Site.mbarWait 9).pc ⟨.mbarWait 9, w, p, x⟩)
      (some (some (after_mbarWait_9 L g ⟨.mbarWait 9, w, p, x⟩ false))) := by
  simp only [after_mbarWait_9, Bool.false_eq_true, ↓reduceIte]
  lsite

private theorem local_mbarWait_9_t_pre (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.mbarWait 9).pc + 1)
      ((3435, Value.pred true) :: factsAt (Site.mbarWait 9).pc ⟨.mbarWait 9, w, p, x⟩) 2992
      (factsAt 2992 ⟨.mbarWait 9,
        setW [(1079, shl (w 2112) 4), (1080, sub32 (w 314) (shl (w 2112) 4))] w, p, x⟩) :=
  ⟨3, by site_norm; replay_path⟩

private theorem local_mbarWait_9_t_t (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h59 : scmpi .gt .s (sub32 (w 314) (shl (w 2112) 4)) 15 = true) :
    Local (codeFrom L g d0) ((Site.mbarWait 9).pc + 1)
      ((3435, Value.pred true) :: factsAt (Site.mbarWait 9).pc ⟨.mbarWait 9, w, p, x⟩)
      (some (some (after_mbarWait_9 L g ⟨.mbarWait 9, w, p, x⟩ true))) := by
  simp only [after_mbarWait_9, h59, ↓reduceIte]
  refine Local.cut (local_mbarWait_9_t_pre w p x) ?_
  lsite

private theorem local_mbarWait_9_t_f_t_seg1a (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h59 : scmpi .gt .s (sub32 (w 314) (shl (w 2112) 4)) 15 = false)
    (h60 : scmpi .lt .s (sub32 (w 314) (shl (w 2112) 4)) 1 = true) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.mbarWait 9).pc + 1)
      ((3435, Value.pred true) :: factsAt (Site.mbarWait 9).pc ⟨.mbarWait 9, w, p, x⟩) 3084
      (factsAt 3084 ⟨.mbarWait 9, w, p, x⟩) := by
  refine Seg.comp_ex (local_mbarWait_9_t_pre w p x) ?_
  lseg

private theorem local_mbarWait_9_t_f_t_seg1b (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) :
    ∃ n, Seg kernel Assumptions.all L g n 3084
      (factsAt 3084 ⟨.mbarWait 9, w, p, x⟩) 3088
      (factsAt 3088 ⟨.mbarWait 9,
        setW [(1133, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))] w,
        setP [(63, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩) := by
  lseg

private theorem local_mbarWait_9_t_f_t_seg1 (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h59 : scmpi .gt .s (sub32 (w 314) (shl (w 2112) 4)) 15 = false)
    (h60 : scmpi .lt .s (sub32 (w 314) (shl (w 2112) 4)) 1 = true) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.mbarWait 9).pc + 1)
      ((3435, Value.pred true) :: factsAt (Site.mbarWait 9).pc ⟨.mbarWait 9, w, p, x⟩) 3088
      (factsAt 3088 ⟨.mbarWait 9,
        setW [(1133, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))] w,
        setP [(63, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩) :=
  Seg.comp_ex (local_mbarWait_9_t_f_t_seg1a w p x h59 h60) (local_mbarWait_9_t_f_t_seg1b w p x)

private theorem local_mbarWait_9_t_f_t_seg2_f (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) (v1133 : BitVec 64) :
    Local (codeFrom L g d0) 3088
      (factsAt 3088 ⟨.mbarWait 9, setW [(1133, v1133)] w, setP [(63, false)] p, x⟩)
      (some (some ⟨.bulkWait 0, w,
        setP [(66, scmpi .gt .u (sel (scmpi .eq .b v1133 2) (i32 2) (i32 0)) 1)] p, x⟩)) := by
  lsite

private theorem local_mbarWait_9_t_f_t_seg2_t (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) (v1133 : BitVec 64) :
    Local (codeFrom L g d0) 3088
      (factsAt 3088 ⟨.mbarWait 9, setW [(1133, v1133)] w, setP [(63, true)] p, x⟩)
      (some (some ⟨.bulkWait 0, w,
        setP [(66, scmpi .gt .u (i32 1) 1)] p, x⟩)) := by
  lsite

private theorem local_mbarWait_9_t_f_t (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h59 : scmpi .gt .s (sub32 (w 314) (shl (w 2112) 4)) 15 = false)
    (h60 : scmpi .lt .s (sub32 (w 314) (shl (w 2112) 4)) 1 = true) :
    Local (codeFrom L g d0) ((Site.mbarWait 9).pc + 1)
      ((3435, Value.pred true) :: factsAt (Site.mbarWait 9).pc ⟨.mbarWait 9, w, p, x⟩)
      (some (some (after_mbarWait_9 L g ⟨.mbarWait 9, w, p, x⟩ true))) := by
  refine Local.cut (local_mbarWait_9_t_f_t_seg1 w p x h59 h60) ?_
  simp only [after_mbarWait_9, h59, h60, Bool.false_eq_true, ↓reduceIte]
  cases hp : scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128
  · simpa [sel] using local_mbarWait_9_t_f_t_seg2_f w p x
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))
  · simpa [sel] using local_mbarWait_9_t_f_t_seg2_t w p x
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))

private theorem local_mbarWait_9_t_f_f (hL : Launched L) (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h59 : scmpi .gt .s (sub32 (w 314) (shl (w 2112) 4)) 15 = false)
    (h60 : scmpi .lt .s (sub32 (w 314) (shl (w 2112) 4)) 1 = false) :
    Local (codeFrom L g d0) ((Site.mbarWait 9).pc + 1)
      ((3435, Value.pred true) :: factsAt (Site.mbarWait 9).pc ⟨.mbarWait 9, w, p, x⟩)
      (some (some (after_mbarWait_9 L g ⟨.mbarWait 9, w, p, x⟩ true))) := by
  simp only [after_mbarWait_9, h59, h60, Bool.false_eq_true, ↓reduceIte]
  refine Local.cut (local_mbarWait_9_t_pre w p x) ?_
  exact Local.cut (by lseg) (local_tail_2997 hL _ _ _ _)

theorem stepAt_mbarWait_9 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.mbarWait 9, w, p, x⟩ := by
  ev_wait (fun ok => some (some (after_mbarWait_9 L g ⟨.mbarWait 9, w, p, x⟩ ok)))
    (fun ok => by
      cases ok
      · exact local_mbarWait_9_f w p x
      · cases h59 : scmpi .gt .s (sub32 (w 314) (shl (w 2112) 4)) 15
        · cases h60 : scmpi .lt .s (sub32 (w 314) (shl (w 2112) 4)) 1
          · exact local_mbarWait_9_t_f_f hL w p x h59 h60
          · exact local_mbarWait_9_t_f_t w p x h59 h60
        · exact local_mbarWait_9_t_t w p x h59)
    trans [next_mbarWait_9]

theorem stepAt_load_177 : (codeFrom L g d0).StepAt ⟨.load 177, w, p, x⟩ := by
  ev_ldv_mid (fun v => ⟨.loadEl1 0 v, w, p, x⟩) trans [next_load_177]

theorem stepAt_loadEl1_0 (v0 : Value) : (codeFrom L g d0).StepAt ⟨.loadEl1 0 v0, w, p, x⟩ := by
  ev_ldv_mid (fun v => ⟨.loadEl2 0 v0 v, w, p, x⟩) trans [next_loadEl1_0]

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
