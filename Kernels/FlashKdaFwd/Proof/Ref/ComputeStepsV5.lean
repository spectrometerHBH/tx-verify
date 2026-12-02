-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashKdaFwd.Proof.Ref.ComputeHeadRunProofsV5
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

/-! # Compute event step obligations -/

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

theorem stepAt_matrixLoadMx_10 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    10 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2222), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2222) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2223 (factsAt 2223 ⟨.matrixLoadMx 10 row, w, p,
          (valueEx x ([1237, 1238, 1243, 1244].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1237, 1238, 1243, 1244]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_10 L g ⟨.matrixLoadMx 10 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_10, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_10, hf']

theorem stepAt_matrixLoad_11 : (codeFrom L g d0).StepAt ⟨.matrixLoad 11, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2227), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 11 bs, w, p, x⟩))
    (cert_code% 2227) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_11, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_11, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_11 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    11 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2227), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2227) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2228 (factsAt 2228 ⟨.matrixLoadMx 11 row, w, p,
          (valueEx x ([1264, 1265, 1270, 1271].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1264, 1265, 1270, 1271]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_11 L g ⟨.matrixLoadMx 11 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_11, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_11, hf']

theorem stepAt_warpMma_19 : (codeFrom L g d0).StepAt ⟨.warpMma 19, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2231), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2231) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2232
        (factsAt 2232 ⟨.warpMma 19, w, p, (valueEx x ([1308, 1309, 1310, 1311].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1308, 1309, 1310, 1311]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2232
        (factsAt 2232 ⟨.warpMma 19, w, p, (valueEx x ([1308, 1309, 1310, 1311].zip vs))⟩) 2233
        (facts (after_warpMma_19 L g ⟨.warpMma 19, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0) (d' := (after_warpMma_19 L g ⟨.warpMma 19, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_warpMma_19, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_warpMma_19, hf']

theorem stepAt_matrixLoad_12 : (codeFrom L g d0).StepAt ⟨.matrixLoad 12, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2233), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 12 bs, w, p, x⟩))
    (cert_code% 2233) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_12, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_12, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_12 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    12 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2233), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2233) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2234 (factsAt 2234 ⟨.matrixLoadMx 12 row, w, p,
          (valueEx x ([1284, 1285, 1286, 1287].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1284, 1285, 1286, 1287]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2234
        (factsAt 2234 ⟨.matrixLoadMx 12 row, w, p,
              (valueEx x ([1284, 1285, 1286, 1287].zip vs))⟩) 2235
        (facts (after_matrixLoadMx_12 L g ⟨.matrixLoadMx 12 row, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_12 L g ⟨.matrixLoadMx 12 row, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_12, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_12, hf']

theorem stepAt_matrixLoad_13 : (codeFrom L g d0).StepAt ⟨.matrixLoad 13, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2235), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 13 bs, w, p, x⟩))
    (cert_code% 2235) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_13, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_13, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_13 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    13 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2235), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2235) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2236 (factsAt 2236 ⟨.matrixLoadMx 13 row, w, p,
          (valueEx x ([1300, 1301, 1302, 1303].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1300, 1301, 1302, 1303]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_13 L g ⟨.matrixLoadMx 13 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_13, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_13, hf']

theorem stepAt_matrixLoad_14 : (codeFrom L g d0).StepAt ⟨.matrixLoad 14, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2236), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 14 bs, w, p, x⟩))
    (cert_code% 2236) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_14, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_14, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_14 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    14 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2236), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2236) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2237 (factsAt 2237 ⟨.matrixLoadMx 14 row, w, p,
          (valueEx x ([1288, 1289, 1294, 1295].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1288, 1289, 1294, 1295]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_14 L g ⟨.matrixLoadMx 14 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_14, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_14, hf']

theorem stepAt_matrixLoad_15 : (codeFrom L g d0).StepAt ⟨.matrixLoad 15, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2241), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 15 bs, w, p, x⟩))
    (cert_code% 2241) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_15, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_15, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_15 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    15 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2241), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2241) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2242 (factsAt 2242 ⟨.matrixLoadMx 15 row, w, p,
          (valueEx x ([1315, 1316, 1321, 1322].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1315, 1316, 1321, 1322]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_15 L g ⟨.matrixLoadMx 15 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_15, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_15, hf']

theorem stepAt_warpMma_27 : (codeFrom L g d0).StepAt ⟨.warpMma 27, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2245), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2245) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2246
        (factsAt 2246 ⟨.warpMma 27, w, p, (valueEx x ([1359, 1360, 1361, 1362].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1359, 1360, 1361, 1362]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2246
        (factsAt 2246 ⟨.warpMma 27, w, p, (valueEx x ([1359, 1360, 1361, 1362].zip vs))⟩) 2247
        (facts (after_warpMma_27 L g ⟨.warpMma 27, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0) (d' := (after_warpMma_27 L g ⟨.warpMma 27, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_warpMma_27, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_warpMma_27, hf']

theorem stepAt_matrixLoad_16 : (codeFrom L g d0).StepAt ⟨.matrixLoad 16, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2247), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 16 bs, w, p, x⟩))
    (cert_code% 2247) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_16, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_16, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_16 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    16 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2247), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2247) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2248 (factsAt 2248 ⟨.matrixLoadMx 16 row, w, p,
          (valueEx x ([1335, 1336, 1337, 1338].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1335, 1336, 1337, 1338]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2248
        (factsAt 2248 ⟨.matrixLoadMx 16 row, w, p,
              (valueEx x ([1335, 1336, 1337, 1338].zip vs))⟩) 2249
        (facts (after_matrixLoadMx_16 L g ⟨.matrixLoadMx 16 row, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_16 L g ⟨.matrixLoadMx 16 row, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_16, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_16, hf']

theorem stepAt_matrixLoad_17 : (codeFrom L g d0).StepAt ⟨.matrixLoad 17, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2249), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 17 bs, w, p, x⟩))
    (cert_code% 2249) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_17, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_17, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_17 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    17 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2249), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2249) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2250 (factsAt 2250 ⟨.matrixLoadMx 17 row, w, p,
          (valueEx x ([1351, 1352, 1353, 1354].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1351, 1352, 1353, 1354]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_17 L g ⟨.matrixLoadMx 17 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_17, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_17, hf']

theorem stepAt_matrixLoad_18 : (codeFrom L g d0).StepAt ⟨.matrixLoad 18, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2250), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 18 bs, w, p, x⟩))
    (cert_code% 2250) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_18, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_18, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_18 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    18 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2250), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2250) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2251 (factsAt 2251 ⟨.matrixLoadMx 18 row, w, p,
          (valueEx x ([1339, 1340, 1345, 1346].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1339, 1340, 1345, 1346]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_18 L g ⟨.matrixLoadMx 18 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_18, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_18, hf']

theorem stepAt_matrixLoad_19 : (codeFrom L g d0).StepAt ⟨.matrixLoad 19, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2255), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 19 bs, w, p, x⟩))
    (cert_code% 2255) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_19, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_19, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_19 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    19 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2255), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2255) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2256 (factsAt 2256 ⟨.matrixLoadMx 19 row, w, p,
          (valueEx x ([1366, 1367, 1372, 1373].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1366, 1367, 1372, 1373]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_19 L g ⟨.matrixLoadMx 19 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_19, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_19, hf']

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

theorem stepAt_warpMma_35 : (codeFrom L g d0).StepAt ⟨.warpMma 35, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2259), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2259) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2260
        (factsAt 2260 ⟨.warpMma 35, w, p, (valueEx x ([1410, 1411, 1412, 1413].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1410, 1411, 1412, 1413]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2260
        (factsAt 2260 ⟨.warpMma 35, w, p, (valueEx x ([1410, 1411, 1412, 1413].zip vs))⟩) 2261
        (facts (after_warpMma_35 L g ⟨.warpMma 35, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0) (d' := (after_warpMma_35 L g ⟨.warpMma 35, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_warpMma_35, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_warpMma_35, hf']

theorem stepAt_matrixLoad_20 : (codeFrom L g d0).StepAt ⟨.matrixLoad 20, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2261), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 20 bs, w, p, x⟩))
    (cert_code% 2261) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_20, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_20, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_20 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    20 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2261), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2261) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2262 (factsAt 2262 ⟨.matrixLoadMx 20 row, w, p,
          (valueEx x ([1386, 1387, 1388, 1389].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1386, 1387, 1388, 1389]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2262
        (factsAt 2262 ⟨.matrixLoadMx 20 row, w, p,
              (valueEx x ([1386, 1387, 1388, 1389].zip vs))⟩) 2263
        (facts (after_matrixLoadMx_20 L g ⟨.matrixLoadMx 20 row, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_20 L g ⟨.matrixLoadMx 20 row, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_20, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_20, hf']

theorem stepAt_matrixLoad_21 : (codeFrom L g d0).StepAt ⟨.matrixLoad 21, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2263), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 21 bs, w, p, x⟩))
    (cert_code% 2263) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_21, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_21, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_21 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    21 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2263), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2263) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2264 (factsAt 2264 ⟨.matrixLoadMx 21 row, w, p,
          (valueEx x ([1402, 1403, 1404, 1405].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1402, 1403, 1404, 1405]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_21 L g ⟨.matrixLoadMx 21 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_21, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_21, hf']

theorem stepAt_matrixLoad_22 : (codeFrom L g d0).StepAt ⟨.matrixLoad 22, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2264), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 22 bs, w, p, x⟩))
    (cert_code% 2264) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_22, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_22, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_22 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    22 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2264), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2264) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2265 (factsAt 2265 ⟨.matrixLoadMx 22 row, w, p,
          (valueEx x ([1390, 1391, 1396, 1397].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1390, 1391, 1396, 1397]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_22 L g ⟨.matrixLoadMx 22 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_22, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_22, hf']

theorem stepAt_matrixLoad_23 : (codeFrom L g d0).StepAt ⟨.matrixLoad 23, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2269), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 23 bs, w, p, x⟩))
    (cert_code% 2269) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_23, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_23, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_23 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    23 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2269), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2269) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2270 (factsAt 2270 ⟨.matrixLoadMx 23 row, w, p,
          (valueEx x ([1417, 1418, 1423, 1424].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1417, 1418, 1423, 1424]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_23 L g ⟨.matrixLoadMx 23 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_23, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_23, hf']

theorem stepAt_warpMma_43 : (codeFrom L g d0).StepAt ⟨.warpMma 43, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2273), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2273) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2274
        (factsAt 2274 ⟨.warpMma 43, w, p, (valueEx x ([1461, 1462, 1463, 1464].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1461, 1462, 1463, 1464]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2274
        (factsAt 2274 ⟨.warpMma 43, w, p, (valueEx x ([1461, 1462, 1463, 1464].zip vs))⟩) 2275
        (facts (after_warpMma_43 L g ⟨.warpMma 43, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0) (d' := (after_warpMma_43 L g ⟨.warpMma 43, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_warpMma_43, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_warpMma_43, hf']

theorem stepAt_matrixLoad_24 : (codeFrom L g d0).StepAt ⟨.matrixLoad 24, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2275), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 24 bs, w, p, x⟩))
    (cert_code% 2275) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_24, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_24, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_24 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    24 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2275), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2275) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2276 (factsAt 2276 ⟨.matrixLoadMx 24 row, w, p,
          (valueEx x ([1437, 1438, 1439, 1440].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1437, 1438, 1439, 1440]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2276
        (factsAt 2276 ⟨.matrixLoadMx 24 row, w, p,
              (valueEx x ([1437, 1438, 1439, 1440].zip vs))⟩) 2277
        (facts (after_matrixLoadMx_24 L g ⟨.matrixLoadMx 24 row, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_24 L g ⟨.matrixLoadMx 24 row, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_24, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_24, hf']

theorem stepAt_matrixLoad_25 : (codeFrom L g d0).StepAt ⟨.matrixLoad 25, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2277), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 25 bs, w, p, x⟩))
    (cert_code% 2277) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_25, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_25, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_25 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    25 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2277), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2277) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2278 (factsAt 2278 ⟨.matrixLoadMx 25 row, w, p,
          (valueEx x ([1453, 1454, 1455, 1456].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1453, 1454, 1455, 1456]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_25 L g ⟨.matrixLoadMx 25 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_25, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_25, hf']

theorem stepAt_matrixLoad_26 : (codeFrom L g d0).StepAt ⟨.matrixLoad 26, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2278), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 26 bs, w, p, x⟩))
    (cert_code% 2278) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_26, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_26, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_26 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    26 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2278), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2278) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2279 (factsAt 2279 ⟨.matrixLoadMx 26 row, w, p,
          (valueEx x ([1441, 1442, 1447, 1448].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1441, 1442, 1447, 1448]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_26 L g ⟨.matrixLoadMx 26 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_26, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_26, hf']

theorem stepAt_matrixLoad_27 : (codeFrom L g d0).StepAt ⟨.matrixLoad 27, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2283), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 27 bs, w, p, x⟩))
    (cert_code% 2283) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_27, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_27, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_27 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    27 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2283), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2283) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2284 (factsAt 2284 ⟨.matrixLoadMx 27 row, w, p,
          (valueEx x ([1468, 1469, 1474, 1475].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1468, 1469, 1474, 1475]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_27 L g ⟨.matrixLoadMx 27 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_27, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_27, hf']

theorem stepAt_warpMma_51 : (codeFrom L g d0).StepAt ⟨.warpMma 51, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2287), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2287) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2288
        (factsAt 2288 ⟨.warpMma 51, w, p, (valueEx x ([1520, 1521, 1522, 1523].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1520, 1521, 1522, 1523]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2288
        (factsAt 2288 ⟨.warpMma 51, w, p, (valueEx x ([1520, 1521, 1522, 1523].zip vs))⟩) 2289
        (facts (after_warpMma_51 L g ⟨.warpMma 51, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0) (d' := (after_warpMma_51 L g ⟨.warpMma 51, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_warpMma_51, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_warpMma_51, hf']

theorem stepAt_matrixLoad_28 : (codeFrom L g d0).StepAt ⟨.matrixLoad 28, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2289), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 28 bs, w, p, x⟩))
    (cert_code% 2289) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_28, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_28, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_28 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    28 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2289), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2289) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2290 (factsAt 2290 ⟨.matrixLoadMx 28 row, w, p,
          (valueEx x ([1492, 1493, 1494, 1495].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1492, 1493, 1494, 1495]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2290
        (factsAt 2290 ⟨.matrixLoadMx 28 row, w, p,
              (valueEx x ([1492, 1493, 1494, 1495].zip vs))⟩) 2291
        (facts (after_matrixLoadMx_28 L g ⟨.matrixLoadMx 28 row, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_28 L g ⟨.matrixLoadMx 28 row, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_28, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_28, hf']

theorem stepAt_matrixLoad_29 : (codeFrom L g d0).StepAt ⟨.matrixLoad 29, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2291), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 29 bs, w, p, x⟩))
    (cert_code% 2291) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_29, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_29, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_29 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    29 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2291), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2291) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2292 (factsAt 2292 ⟨.matrixLoadMx 29 row, w, p,
          (valueEx x ([1512, 1513, 1514, 1515].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1512, 1513, 1514, 1515]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_29 L g ⟨.matrixLoadMx 29 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_29, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_29, hf']

theorem stepAt_matrixLoad_30 : (codeFrom L g d0).StepAt ⟨.matrixLoad 30, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2292), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 30 bs, w, p, x⟩))
    (cert_code% 2292) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_30, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_30, ldRow, hall]))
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

theorem stepAt_matrixLoadMx_30 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    30 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2292), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2292) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2293 (factsAt 2293 ⟨.matrixLoadMx 30 row, w, p,
          (valueEx x ([1496, 1497, 1506, 1507].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1496, 1497, 1506, 1507]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_30 L g ⟨.matrixLoadMx 30 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_30, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_30, hf']

theorem stepAt_matrixLoad_31 : (codeFrom L g d0).StepAt ⟨.matrixLoad 31, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2297), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 31 bs, w, p, x⟩))
    (cert_code% 2297) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_31, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_31, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_31 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    31 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2297), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2297) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2298 (factsAt 2298 ⟨.matrixLoadMx 31 row, w, p,
          (valueEx x ([1528, 1529, 1538, 1539].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1528, 1529, 1538, 1539]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_31 L g ⟨.matrixLoadMx 31 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_31, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_31, hf']

theorem stepAt_warpMma_63 : (codeFrom L g d0).StepAt ⟨.warpMma 63, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2305), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2305) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2306
        (factsAt 2306 ⟨.warpMma 63, w, p, (valueEx x ([1660, 1661, 1662, 1663].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1660, 1661, 1662, 1663]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 3 2306
        (factsAt 2306 ⟨.warpMma 63, w, p, (valueEx x ([1660, 1661, 1662, 1663].zip vs))⟩) 2309
        (facts (after_warpMma_63 L g ⟨.warpMma 63, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0) (d' := (after_warpMma_63 L g ⟨.warpMma 63, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_warpMma_63, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_warpMma_63, hf']

theorem stepAt_matrixLoad_32 : (codeFrom L g d0).StepAt ⟨.matrixLoad 32, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2309), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 32 bs, w, p, x⟩))
    (cert_code% 2309) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_32, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_32, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_32 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    32 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2309), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2309) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2310 (factsAt 2310 ⟨.matrixLoadMx 32 row, w, p,
          (valueEx x ([1552, 1553, 1554, 1555].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1552, 1553, 1554, 1555]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2310
        (factsAt 2310 ⟨.matrixLoadMx 32 row, w, p,
              (valueEx x ([1552, 1553, 1554, 1555].zip vs))⟩) 2311
        (facts (after_matrixLoadMx_32 L g ⟨.matrixLoadMx 32 row, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_32 L g ⟨.matrixLoadMx 32 row, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_32, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_32, hf']

theorem stepAt_matrixLoad_33 : (codeFrom L g d0).StepAt ⟨.matrixLoad 33, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2311), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 33 bs, w, p, x⟩))
    (cert_code% 2311) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_33, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_33, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_33 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    33 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2311), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2311) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2312 (factsAt 2312 ⟨.matrixLoadMx 33 row, w, p,
          (valueEx x ([1557, 1558, 1559, 1560].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1557, 1558, 1559, 1560]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2312
        (factsAt 2312 ⟨.matrixLoadMx 33 row, w, p,
              (valueEx x ([1557, 1558, 1559, 1560].zip vs))⟩) 2313
        (facts (after_matrixLoadMx_33 L g ⟨.matrixLoadMx 33 row, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_33 L g ⟨.matrixLoadMx 33 row, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_33, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_33, hf']

theorem stepAt_matrixLoad_34 : (codeFrom L g d0).StepAt ⟨.matrixLoad 34, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2313), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 34 bs, w, p, x⟩))
    (cert_code% 2313) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_34, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_34, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_34 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    34 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2313), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2313) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2314 (factsAt 2314 ⟨.matrixLoadMx 34 row, w, p,
          (valueEx x ([1579, 1580, 1581, 1582].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1579, 1580, 1581, 1582]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hctl : Seg kernel Assumptions.all L g 1 2314
        (factsAt 2314 ⟨.matrixLoadMx 34 row, w, p,
              (valueEx x ([1579, 1580, 1581, 1582].zip vs))⟩) 2315
        (facts (after_matrixLoadMx_34 L g ⟨.matrixLoadMx 34 row, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_seg (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_34 L g ⟨.matrixLoadMx 34 row, w, p, x⟩ vs))
      h1 hctl rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_34, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_34, hf']

theorem stepAt_load_159 : (codeFrom L g d0).StepAt ⟨.load 159, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2315), rfl, trivial⟩) ?_
  refine step_load_x (r := 1949) (cert_code% 2315) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal (.zero 32) 16 bs = .ok v := hv
    have h1 : At u 2316 (factsAt 2316 ⟨.load 159, w, p, (valueEx x [(1949, v)])⟩) :=
      hu.mono (holds_after (ds := [1949]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 2316) (liveT := Ref.live 2321)
      Rules.rulesFrame (Run.r2316_run L g (valueOf ⟨.load 159, w, p, (valueEx x [(1949, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_159 L g ⟨.load 159, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_159, hv'])
  · have hf' : ldVal (.zero 32) 16 bs = .error f := hf
    simp [codeFrom, next_load_159, hf']

theorem stepAt_load_160 : (codeFrom L g d0).StepAt ⟨.load 160, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2321), rfl, trivial⟩) ?_
  refine step_load_x (r := 1953) (cert_code% 2321) rfl rfl rfl rfl rfl
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : ldVal (.zero 32) 16 bs = .ok v := hv
    have h1 : At u 2322 (factsAt 2322 ⟨.load 160, w, p, (valueEx x [(1953, v)])⟩) :=
      hu.mono (holds_after (ds := [1953]) (vs := [v]) rfl hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_ex (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 2322) (liveT := Ref.live 2375)
      Rules.rulesFrame (Run.r2322_run L g (valueOf ⟨.load 160, w, p, (valueEx x [(1953, v)])⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0) (d' := (after_load_160 L g ⟨.load 160, w, p, x⟩ v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_load_160, hv'])
  · have hf' : ldVal (.zero 32) 16 bs = .error f := hf
    simp [codeFrom, next_load_160, hf']

theorem stepAt_matrixMove_0 : (codeFrom L g d0).StepAt ⟨.matrixMove 0, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2375), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2375) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 1 recv = .ok vs := hv
    have h1 : At u 2376 (factsAt 2376 ⟨.matrixMove 0, w, p, (valueEx x ([1583].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1583]) (vs := vs) (matrixVals_length hv).1.symm hu.2.2.2.2
          (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixMove_0 L g ⟨.matrixMove 0, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixMove_0, hv'])
  · have hf' : matrixVals 32 1 recv = .error f := hf
    simp [codeFrom, next_matrixMove_0, hf']

theorem stepAt_matrixMove_1 : (codeFrom L g d0).StepAt ⟨.matrixMove 1, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2376), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2376) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 1 recv = .ok vs := hv
    have h1 : At u 2377 (factsAt 2377 ⟨.matrixMove 1, w, p, (valueEx x ([1584].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1584]) (vs := vs) (matrixVals_length hv).1.symm hu.2.2.2.2
          (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixMove_1 L g ⟨.matrixMove 1, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixMove_1, hv'])
  · have hf' : matrixVals 32 1 recv = .error f := hf
    simp [codeFrom, next_matrixMove_1, hf']

theorem stepAt_matrixMove_2 : (codeFrom L g d0).StepAt ⟨.matrixMove 2, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2377), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2377) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 1 recv = .ok vs := hv
    have h1 : At u 2378 (factsAt 2378 ⟨.matrixMove 2, w, p, (valueEx x ([1585].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1585]) (vs := vs) (matrixVals_length hv).1.symm hu.2.2.2.2
          (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixMove_2 L g ⟨.matrixMove 2, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixMove_2, hv'])
  · have hf' : matrixVals 32 1 recv = .error f := hf
    simp [codeFrom, next_matrixMove_2, hf']

theorem stepAt_matrixMove_3 : (codeFrom L g d0).StepAt ⟨.matrixMove 3, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2378), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2378) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 1 recv = .ok vs := hv
    have h1 : At u 2379 (factsAt 2379 ⟨.matrixMove 3, w, p, (valueEx x ([1586].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1586]) (vs := vs) (matrixVals_length hv).1.symm hu.2.2.2.2
          (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixMove_3 L g ⟨.matrixMove 3, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixMove_3, hv'])
  · have hf' : matrixVals 32 1 recv = .error f := hf
    simp [codeFrom, next_matrixMove_3, hf']

theorem stepAt_warpMma_65 : (codeFrom L g d0).StepAt ⟨.warpMma 65, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2380), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2380) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2381
        (factsAt 2381 ⟨.warpMma 65, w, p, (valueEx x ([1591, 1592, 1593, 1594].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1591, 1592, 1593, 1594]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 2381) (liveT := Ref.live 2441)
      Rules.rulesFrame (Run.r2381_run L g
          (valueOf ⟨.warpMma 65, w, p, (valueEx x ([1591, 1592, 1593, 1594].zip vs))⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0)
        (d' := (after_warpMma_65 L g ⟨.warpMma 65, w, p, x⟩ vs))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_warpMma_65, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_warpMma_65, hf']

theorem stepAt_matrixMove_4 : (codeFrom L g d0).StepAt ⟨.matrixMove 4, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2441), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2441) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 1 recv = .ok vs := hv
    have h1 : At u 2442 (factsAt 2442 ⟨.matrixMove 4, w, p, (valueEx x ([1607].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1607]) (vs := vs) (matrixVals_length hv).1.symm hu.2.2.2.2
          (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixMove_4 L g ⟨.matrixMove 4, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixMove_4, hv'])
  · have hf' : matrixVals 32 1 recv = .error f := hf
    simp [codeFrom, next_matrixMove_4, hf']

theorem stepAt_matrixMove_5 : (codeFrom L g d0).StepAt ⟨.matrixMove 5, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2442), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2442) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 1 recv = .ok vs := hv
    have h1 : At u 2443 (factsAt 2443 ⟨.matrixMove 5, w, p, (valueEx x ([1608].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1608]) (vs := vs) (matrixVals_length hv).1.symm hu.2.2.2.2
          (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixMove_5 L g ⟨.matrixMove 5, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixMove_5, hv'])
  · have hf' : matrixVals 32 1 recv = .error f := hf
    simp [codeFrom, next_matrixMove_5, hf']

theorem stepAt_matrixMove_6 : (codeFrom L g d0).StepAt ⟨.matrixMove 6, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2443), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2443) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 1 recv = .ok vs := hv
    have h1 : At u 2444 (factsAt 2444 ⟨.matrixMove 6, w, p, (valueEx x ([1609].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1609]) (vs := vs) (matrixVals_length hv).1.symm hu.2.2.2.2
          (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixMove_6 L g ⟨.matrixMove 6, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixMove_6, hv'])
  · have hf' : matrixVals 32 1 recv = .error f := hf
    simp [codeFrom, next_matrixMove_6, hf']

theorem stepAt_matrixMove_7 : (codeFrom L g d0).StepAt ⟨.matrixMove 7, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2444), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2444) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 1 recv = .ok vs := hv
    have h1 : At u 2445 (factsAt 2445 ⟨.matrixMove 7, w, p, (valueEx x ([1610].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1610]) (vs := vs) (matrixVals_length hv).1.symm hu.2.2.2.2
          (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixMove_7 L g ⟨.matrixMove 7, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixMove_7, hv'])
  · have hf' : matrixVals 32 1 recv = .error f := hf
    simp [codeFrom, next_matrixMove_7, hf']

theorem stepAt_warpMma_67 : (codeFrom L g d0).StepAt ⟨.warpMma 67, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2446), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2446) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2447
        (factsAt 2447 ⟨.warpMma 67, w, p, (valueEx x ([1615, 1616, 1617, 1618].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1615, 1616, 1617, 1618]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 2447) (liveT := Ref.live 2459)
      Rules.rulesFrame (Run.r2447_run L g
          (valueOf ⟨.warpMma 67, w, p, (valueEx x ([1615, 1616, 1617, 1618].zip vs))⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    have hctl : Seg kernel Assumptions.all L g 1 2459
        (factsAt 2459 ⟨.warpMma 67, w, p, (valueEx (valueEx x ([1615, 1616, 1617, 1618].zip vs)) (
                  Run.r2447_facts1 (valueOf ⟨.warpMma 67, w, p,
                      (valueEx x ([1615, 1616, 1617, 1618].zip vs))⟩)))⟩) 2460
        (facts (after_warpMma_67 L g ⟨.warpMma 67, w, p, x⟩ vs)) := by
      replay_segment
    exact cont_across (C := codeFrom L g d0)
        (d' := (after_warpMma_67 L g ⟨.warpMma 67, w, p, x⟩ vs))
      h1 (hrun.comp_seg hctl) rfl rfl trivial (by simp [codeFrom, next_warpMma_67, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_warpMma_67, hf']

theorem stepAt_matrixLoad_35 : (codeFrom L g d0).StepAt ⟨.matrixLoad 35, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2460), rfl, trivial⟩) ?_
  exact Code.step_ldmatrix_rd (nv := fun bs => some (some ⟨.matrixLoadMx 35 bs, w, p, x⟩))
    (cert_code% 2460) rfl rfl (laneOf_lt_rows rfl) rfl
    (fun xa bs _ hall => by simp [codeFrom, next_matrixLoad_35, ldRow, hall])
    (fun xa bs _ hall => .inl (by simp [codeFrom, next_matrixLoad_35, ldRow, hall]))
    (fun _ _ _ => by simp)
    (fun bs d' _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩)

theorem stepAt_matrixLoadMx_35 (row : List (Option Byte)) : (codeFrom L g d0).StepAt ⟨.matrixLoadMx
    35 row, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2460), rfl, trivial⟩) ?_
  refine step_ldmatrix_mx_x (cert_code% 2460) rfl rfl Nat.one_ne_zero (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 4 recv = .ok vs := hv
    have h1 : At u 2461 (factsAt 2461 ⟨.matrixLoadMx 35 row, w, p,
          (valueEx x ([1624, 1625, 1626, 1627].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1624, 1625, 1626, 1627]) (vs := vs) (matrixVals_length hv).1.symm
          hu.2.2.2.2 (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixLoadMx_35 L g ⟨.matrixLoadMx 35 row, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixLoadMx_35, hv'])
  · have hf' : matrixVals 32 4 recv = .error f := hf
    simp [codeFrom, next_matrixLoadMx_35, hf']

theorem stepAt_matrixMove_8 : (codeFrom L g d0).StepAt ⟨.matrixMove 8, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2461), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2461) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 1 recv = .ok vs := hv
    have h1 : At u 2462 (factsAt 2462 ⟨.matrixMove 8, w, p, (valueEx x ([1628].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1628]) (vs := vs) (matrixVals_length hv).1.symm hu.2.2.2.2
          (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixMove_8 L g ⟨.matrixMove 8, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixMove_8, hv'])
  · have hf' : matrixVals 32 1 recv = .error f := hf
    simp [codeFrom, next_matrixMove_8, hf']

theorem stepAt_matrixMove_9 : (codeFrom L g d0).StepAt ⟨.matrixMove 9, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2462), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2462) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 1 recv = .ok vs := hv
    have h1 : At u 2463 (factsAt 2463 ⟨.matrixMove 9, w, p, (valueEx x ([1629].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1629]) (vs := vs) (matrixVals_length hv).1.symm hu.2.2.2.2
          (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixMove_9 L g ⟨.matrixMove 9, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixMove_9, hv'])
  · have hf' : matrixVals 32 1 recv = .error f := hf
    simp [codeFrom, next_matrixMove_9, hf']

theorem stepAt_matrixMove_10 : (codeFrom L g d0).StepAt ⟨.matrixMove 10, w, p, x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 2463), rfl, trivial⟩) ?_
  refine step_matrix_x (w := 32) (cert_code% 2463) (by simp) rfl (by decide)
    (fun own recv vs hv _ u hu => ?_) (fun own recv f hf => ?_)
  · have hv' : matrixVals 32 1 recv = .ok vs := hv
    have h1 : At u 2464 (factsAt 2464 ⟨.matrixMove 10, w, p, (valueEx x ([1634].zip vs))⟩) :=
      hu.mono (holds_after (ds := [1634]) (vs := vs) (matrixVals_length hv).1.symm hu.2.2.2.2
          (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    exact cont_at (C := codeFrom L g d0)
        (d' := (after_matrixMove_10 L g ⟨.matrixMove 10, w, p, x⟩ vs))
      h1 rfl rfl trivial (by simp [codeFrom, next_matrixMove_10, hv'])
  · have hf' : matrixVals 32 1 recv = .error f := hf
    simp [codeFrom, next_matrixMove_10, hf']

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
