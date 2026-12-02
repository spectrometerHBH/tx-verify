-- SPDX-License-Identifier: Apache-2.0
module


import Kernels.TmlFa4Fwd.Proof.Math.Online
import Kernels.TmlFa4Fwd.Proof.Iface.Values
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.Core.Values
import Tactics.KernelRfl

import Lemmas.V5.SiteStep.Mem
public import Kernels.TmlFa4Fwd.Proof.Ref.ValuesSoftBase

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.Assumption PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
noncomputable section

local macro "pb_simp" hp:term : tactic => `(tactic| simp only [
    pa_pair_8690, pa_pair_8689, pa_pair_8688, pa_pair_8687, pa_pair_7431, pa_pair_7432,
    pa_pair_7433, pa_pair_7434, pa_pair_7435, pa_pair_7436, pa_pair_7437, pa_pair_7438,
    pa_pair_7439, pa_pair_7440, pa_pair_7441, pa_pair_7442, pa_pair_7443, pa_pair_7444,
    pa_pair_7445, pa_pair_7446, pa_pair_7447, pa_pair_7448, pa_pair_7449, pa_pair_7450,
    pa_pair_7451, pa_pair_7452, pa_pair_7453, pa_pair_7454, pa_pair_7455, pa_pair_7456,
    pa_pair_7457, pa_pair_7458, pa_pair_7459, pa_pair_7460, pa_pair_7461, pa_pair_7462,
    pa_pair_7463, pa_pair_7464, pa_pair_7465, pa_pair_7466, pa_pair_7467, pa_pair_7468,
    pa_pair_7469, pa_pair_7470, pa_pair_7471, pa_pair_7472, pa_pair_7473, pa_pair_7474,
    pa_pair_7475, pa_pair_7476, pa_pair_7477, pa_pair_7478, pa_pair_7479, pa_pair_7480,
    pa_pair_7481, pa_pair_7482, pa_pair_7483, pa_pair_7484, pa_pair_7485, pa_pair_7486,
    pa_pair_7487, pa_pair_7488, pa_pair_7489, pa_pair_7490, negS_eq, mulE_ff, okVal_ok,
    joinValue_ff, joinValue_pp, fma2E_sc $hp, split_join_pair, ex2E_fin (valFloat_f _), swLane_f,
    cvtPE_fin (valFloat_f _) (valFloat_f _)])

theorem pb1493_raw (W : ℕ → Value) :
    chainV W pcsPB 1493 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8690) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1493 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1493 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 0) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1493_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1494_raw (W : ℕ → Value) :
    chainV W pcsPB 1494 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8690) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1494 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1494 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 1) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1494_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1495_raw (W : ℕ → Value) :
    chainV W pcsPB 1495 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8689) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1495 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1495 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 2) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1495_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1496_raw (W : ℕ → Value) :
    chainV W pcsPB 1496 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8689) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1496 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1496 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 3) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1496_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1497_raw (W : ℕ → Value) :
    chainV W pcsPB 1497 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8688) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1497 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1497 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 4) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1497_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1498_raw (W : ℕ → Value) :
    chainV W pcsPB 1498 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8688) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1498 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1498 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 5) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1498_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1499_raw (W : ℕ → Value) :
    chainV W pcsPB 1499 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8687) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1499 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1499 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 6) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1499_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1500_raw (W : ℕ → Value) :
    chainV W pcsPB 1500 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8687) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1500 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1500 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 7) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1500_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1501_raw (W : ℕ → Value) :
    chainV W pcsPB 1501 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7431) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1501 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1501 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 8) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1501_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1502_raw (W : ℕ → Value) :
    chainV W pcsPB 1502 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7431) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1502 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1502 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 9) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1502_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1503_raw (W : ℕ → Value) :
    chainV W pcsPB 1503 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7432) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1503 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1503 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 10) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1503_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1504_raw (W : ℕ → Value) :
    chainV W pcsPB 1504 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7432) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1504 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1504 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 11) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1504_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1505_raw (W : ℕ → Value) :
    chainV W pcsPB 1505 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7433) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1505 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1505 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 12) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1505_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1506_raw (W : ℕ → Value) :
    chainV W pcsPB 1506 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7433) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1506 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1506 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 13) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1506_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1507_raw (W : ℕ → Value) :
    chainV W pcsPB 1507 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7434) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1507 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1507 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 14) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1507_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1508_raw (W : ℕ → Value) :
    chainV W pcsPB 1508 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7434) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1508 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1508 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 15) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1508_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1509_raw (W : ℕ → Value) :
    chainV W pcsPB 1509 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7435) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1509 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1509 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 16) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1509_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1510_raw (W : ℕ → Value) :
    chainV W pcsPB 1510 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7435) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1510 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1510 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 17) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1510_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1511_raw (W : ℕ → Value) :
    chainV W pcsPB 1511 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7436) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1511 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1511 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 18) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1511_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1512_raw (W : ℕ → Value) :
    chainV W pcsPB 1512 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7436) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1512 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1512 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 19) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1512_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1513_raw (W : ℕ → Value) :
    chainV W pcsPB 1513 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7437) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1513 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1513 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 20) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1513_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1514_raw (W : ℕ → Value) :
    chainV W pcsPB 1514 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7437) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1514 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1514 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 21) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1514_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1515_raw (W : ℕ → Value) :
    chainV W pcsPB 1515 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7438) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1515 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1515 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 22) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1515_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1516_raw (W : ℕ → Value) :
    chainV W pcsPB 1516 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7438) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1516 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1516 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 23) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1516_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1517_raw (W : ℕ → Value) :
    chainV W pcsPB 1517 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7439) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1517 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1517 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 24) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1517_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1518_raw (W : ℕ → Value) :
    chainV W pcsPB 1518 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7439) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1518 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1518 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 25) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1518_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1519_raw (W : ℕ → Value) :
    chainV W pcsPB 1519 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7440) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1519 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1519 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 26) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1519_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1520_raw (W : ℕ → Value) :
    chainV W pcsPB 1520 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7440) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1520 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1520 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 27) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1520_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1521_raw (W : ℕ → Value) :
    chainV W pcsPB 1521 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7441) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1521 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1521 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 28) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1521_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1522_raw (W : ℕ → Value) :
    chainV W pcsPB 1522 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7441) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1522 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1522 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 29) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1522_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1523_raw (W : ℕ → Value) :
    chainV W pcsPB 1523 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7442) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1523 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1523 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 30) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1523_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1524_raw (W : ℕ → Value) :
    chainV W pcsPB 1524 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7442) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1524 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1524 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 31) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1524_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1525_raw (W : ℕ → Value) :
    chainV W pcsPB 1525 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7443) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1525 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1525 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 0) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1525_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1526_raw (W : ℕ → Value) :
    chainV W pcsPB 1526 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7443) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1526 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1526 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 1) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1526_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1527_raw (W : ℕ → Value) :
    chainV W pcsPB 1527 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7444) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1527 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1527 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 2) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1527_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1528_raw (W : ℕ → Value) :
    chainV W pcsPB 1528 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7444) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1528 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1528 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 3) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1528_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1529_raw (W : ℕ → Value) :
    chainV W pcsPB 1529 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7445) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1529 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1529 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 4) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1529_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1530_raw (W : ℕ → Value) :
    chainV W pcsPB 1530 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7445) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1530 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1530 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 5) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1530_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1531_raw (W : ℕ → Value) :
    chainV W pcsPB 1531 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7446) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1531 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1531 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 6) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1531_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1532_raw (W : ℕ → Value) :
    chainV W pcsPB 1532 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7446) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1532 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1532 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 7) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1532_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1533_raw (W : ℕ → Value) :
    chainV W pcsPB 1533 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7447) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1533 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1533 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 8) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1533_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1534_raw (W : ℕ → Value) :
    chainV W pcsPB 1534 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7447) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1534 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1534 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 9) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1534_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1535_raw (W : ℕ → Value) :
    chainV W pcsPB 1535 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7448) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1535 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1535 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 10) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1535_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1536_raw (W : ℕ → Value) :
    chainV W pcsPB 1536 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7448) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1536 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1536 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 11) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1536_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1537_raw (W : ℕ → Value) :
    chainV W pcsPB 1537 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7451) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1537 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1537 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 16) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1537_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1538_raw (W : ℕ → Value) :
    chainV W pcsPB 1538 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7451) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1538 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1538 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 17) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1538_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1539_raw (W : ℕ → Value) :
    chainV W pcsPB 1539 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7452) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1539 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1539 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 18) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1539_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1540_raw (W : ℕ → Value) :
    chainV W pcsPB 1540 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7452) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1540 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1540 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 19) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1540_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1541_raw (W : ℕ → Value) :
    chainV W pcsPB 1541 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7453) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1541 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1541 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 20) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1541_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1542_raw (W : ℕ → Value) :
    chainV W pcsPB 1542 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7453) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1542 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1542 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 21) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1542_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1543_raw (W : ℕ → Value) :
    chainV W pcsPB 1543 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7454) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1543 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1543 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 22) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1543_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1544_raw (W : ℕ → Value) :
    chainV W pcsPB 1544 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7454) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1544 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1544 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 23) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1544_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1545_raw (W : ℕ → Value) :
    chainV W pcsPB 1545 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7455) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1545 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1545 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 24) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1545_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1546_raw (W : ℕ → Value) :
    chainV W pcsPB 1546 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7455) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1546 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1546 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 25) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1546_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1547_raw (W : ℕ → Value) :
    chainV W pcsPB 1547 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7456) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1547 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1547 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 26) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1547_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1548_raw (W : ℕ → Value) :
    chainV W pcsPB 1548 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7456) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1548 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1548 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 27) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1548_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1549_raw (W : ℕ → Value) :
    chainV W pcsPB 1549 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7459) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1549 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1549 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 0) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1549_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1550_raw (W : ℕ → Value) :
    chainV W pcsPB 1550 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7459) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1550 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1550 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 1) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1550_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1551_raw (W : ℕ → Value) :
    chainV W pcsPB 1551 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7460) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1551 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1551 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 2) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1551_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1552_raw (W : ℕ → Value) :
    chainV W pcsPB 1552 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7460) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1552 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1552 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 3) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1552_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1553_raw (W : ℕ → Value) :
    chainV W pcsPB 1553 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7461) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1553 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1553 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 4) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1553_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1554_raw (W : ℕ → Value) :
    chainV W pcsPB 1554 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7461) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1554 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1554 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 5) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1554_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1555_raw (W : ℕ → Value) :
    chainV W pcsPB 1555 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7462) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1555 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1555 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 6) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1555_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1556_raw (W : ℕ → Value) :
    chainV W pcsPB 1556 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7462) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1556 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1556 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 7) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1556_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1557_raw (W : ℕ → Value) :
    chainV W pcsPB 1557 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7463) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1557 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1557 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 8) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1557_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1558_raw (W : ℕ → Value) :
    chainV W pcsPB 1558 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7463) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1558 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1558 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 9) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1558_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1559_raw (W : ℕ → Value) :
    chainV W pcsPB 1559 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7464) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1559 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1559 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 10) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1559_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1560_raw (W : ℕ → Value) :
    chainV W pcsPB 1560 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7464) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1560 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1560 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 11) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1560_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1561_raw (W : ℕ → Value) :
    chainV W pcsPB 1561 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7467) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1561 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1561 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 16) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1561_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1562_raw (W : ℕ → Value) :
    chainV W pcsPB 1562 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7467) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1562 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1562 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 17) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1562_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1563_raw (W : ℕ → Value) :
    chainV W pcsPB 1563 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7468) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1563 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1563 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 18) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1563_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1564_raw (W : ℕ → Value) :
    chainV W pcsPB 1564 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7468) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1564 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1564 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 19) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1564_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1565_raw (W : ℕ → Value) :
    chainV W pcsPB 1565 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7469) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1565 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1565 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 20) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1565_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1566_raw (W : ℕ → Value) :
    chainV W pcsPB 1566 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7469) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1566 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1566 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 21) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1566_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1567_raw (W : ℕ → Value) :
    chainV W pcsPB 1567 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7470) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1567 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1567 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 22) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1567_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1568_raw (W : ℕ → Value) :
    chainV W pcsPB 1568 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7470) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1568 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1568 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 23) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1568_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1569_raw (W : ℕ → Value) :
    chainV W pcsPB 1569 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7471) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1569 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1569 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 24) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1569_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1570_raw (W : ℕ → Value) :
    chainV W pcsPB 1570 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7471) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1570 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1570 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 25) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1570_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1571_raw (W : ℕ → Value) :
    chainV W pcsPB 1571 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7472) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1571 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1571 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 26) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1571_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1572_raw (W : ℕ → Value) :
    chainV W pcsPB 1572 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7472) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1572 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1572 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 27) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1572_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1573_raw (W : ℕ → Value) :
    chainV W pcsPB 1573 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7475) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1573 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1573 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 0) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1573_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1574_raw (W : ℕ → Value) :
    chainV W pcsPB 1574 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7475) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1574 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1574 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 1) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1574_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1575_raw (W : ℕ → Value) :
    chainV W pcsPB 1575 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7476) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1575 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1575 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 2) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1575_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1576_raw (W : ℕ → Value) :
    chainV W pcsPB 1576 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7476) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1576 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1576 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 3) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1576_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1577_raw (W : ℕ → Value) :
    chainV W pcsPB 1577 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7477) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1577 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1577 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 4) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1577_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1578_raw (W : ℕ → Value) :
    chainV W pcsPB 1578 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7477) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1578 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1578 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 5) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1578_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1579_raw (W : ℕ → Value) :
    chainV W pcsPB 1579 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7478) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1579 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1579 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 6) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1579_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1580_raw (W : ℕ → Value) :
    chainV W pcsPB 1580 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7478) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1580 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1580 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 7) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1580_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1581_raw (W : ℕ → Value) :
    chainV W pcsPB 1581 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7479) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1581 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1581 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 8) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1581_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1582_raw (W : ℕ → Value) :
    chainV W pcsPB 1582 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7479) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1582 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1582 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 9) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1582_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1583_raw (W : ℕ → Value) :
    chainV W pcsPB 1583 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7480) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1583 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1583 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 10) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1583_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1584_raw (W : ℕ → Value) :
    chainV W pcsPB 1584 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7480) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1584 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1584 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 11) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1584_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1585_raw (W : ℕ → Value) :
    chainV W pcsPB 1585 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7481) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1585 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1585 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 12) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1585_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp
theorem vP1_eq (p : Params) (L : Launch) (g : Nat) (v : V) :
    vP1 p L g v = chainV (vP0 p L g v) pcsPU1 := rfl

theorem vP2_eq (p : Params) (L : Launch) (g : Nat) (v : V) :
    vP2 p L g v = chainV (vP1 p L g v) pcsPU2 := rfl

theorem vP3_eq (p : Params) (L : Launch) (g : Nat) (v : V) :
    vP3 p L g v = chainV (vP2 p L g v) pcsPU3 := rfl

theorem pu1_keep_1492 (W : ℕ → Value) : chainV W pcsPU1 1492 = W 1492 := by
  kernel_rfl

theorem pu1_keep_1493 (W : ℕ → Value) : chainV W pcsPU1 1493 = W 1493 := by
  kernel_rfl

theorem pu1_keep_1494 (W : ℕ → Value) : chainV W pcsPU1 1494 = W 1494 := by
  kernel_rfl

theorem pu1_keep_1495 (W : ℕ → Value) : chainV W pcsPU1 1495 = W 1495 := by
  kernel_rfl

theorem pu1_keep_1496 (W : ℕ → Value) : chainV W pcsPU1 1496 = W 1496 := by
  kernel_rfl

theorem pu1_keep_1497 (W : ℕ → Value) : chainV W pcsPU1 1497 = W 1497 := by
  kernel_rfl

theorem pu1_keep_1498 (W : ℕ → Value) : chainV W pcsPU1 1498 = W 1498 := by
  kernel_rfl

theorem pu1_keep_1499 (W : ℕ → Value) : chainV W pcsPU1 1499 = W 1499 := by
  kernel_rfl

theorem pu1_keep_1500 (W : ℕ → Value) : chainV W pcsPU1 1500 = W 1500 := by
  kernel_rfl

theorem pu1_keep_1501 (W : ℕ → Value) : chainV W pcsPU1 1501 = W 1501 := by
  kernel_rfl

theorem pu1_keep_1502 (W : ℕ → Value) : chainV W pcsPU1 1502 = W 1502 := by
  kernel_rfl

theorem pu1_keep_1503 (W : ℕ → Value) : chainV W pcsPU1 1503 = W 1503 := by
  kernel_rfl

theorem pu1_keep_1504 (W : ℕ → Value) : chainV W pcsPU1 1504 = W 1504 := by
  kernel_rfl

theorem pu1_keep_1505 (W : ℕ → Value) : chainV W pcsPU1 1505 = W 1505 := by
  kernel_rfl

theorem pu1_keep_1506 (W : ℕ → Value) : chainV W pcsPU1 1506 = W 1506 := by
  kernel_rfl

theorem pu1_keep_1507 (W : ℕ → Value) : chainV W pcsPU1 1507 = W 1507 := by
  kernel_rfl

theorem pu1_keep_1508 (W : ℕ → Value) : chainV W pcsPU1 1508 = W 1508 := by
  kernel_rfl

theorem pu1_keep_1509 (W : ℕ → Value) : chainV W pcsPU1 1509 = W 1509 := by
  kernel_rfl

theorem pu1_keep_1510 (W : ℕ → Value) : chainV W pcsPU1 1510 = W 1510 := by
  kernel_rfl

theorem pu1_keep_1511 (W : ℕ → Value) : chainV W pcsPU1 1511 = W 1511 := by
  kernel_rfl

theorem pu1_keep_1512 (W : ℕ → Value) : chainV W pcsPU1 1512 = W 1512 := by
  kernel_rfl

theorem pu1_keep_1513 (W : ℕ → Value) : chainV W pcsPU1 1513 = W 1513 := by
  kernel_rfl

theorem pu1_keep_1514 (W : ℕ → Value) : chainV W pcsPU1 1514 = W 1514 := by
  kernel_rfl

theorem pu1_keep_1515 (W : ℕ → Value) : chainV W pcsPU1 1515 = W 1515 := by
  kernel_rfl

theorem pu1_keep_1516 (W : ℕ → Value) : chainV W pcsPU1 1516 = W 1516 := by
  kernel_rfl

theorem pu1_keep_1517 (W : ℕ → Value) : chainV W pcsPU1 1517 = W 1517 := by
  kernel_rfl

theorem pu1_keep_1518 (W : ℕ → Value) : chainV W pcsPU1 1518 = W 1518 := by
  kernel_rfl

theorem pu1_keep_1519 (W : ℕ → Value) : chainV W pcsPU1 1519 = W 1519 := by
  kernel_rfl

theorem pu1_keep_1520 (W : ℕ → Value) : chainV W pcsPU1 1520 = W 1520 := by
  kernel_rfl

theorem pu1_keep_1521 (W : ℕ → Value) : chainV W pcsPU1 1521 = W 1521 := by
  kernel_rfl

theorem pu1_keep_1522 (W : ℕ → Value) : chainV W pcsPU1 1522 = W 1522 := by
  kernel_rfl

theorem pu1_keep_1523 (W : ℕ → Value) : chainV W pcsPU1 1523 = W 1523 := by
  kernel_rfl

theorem pu1_keep_1524 (W : ℕ → Value) : chainV W pcsPU1 1524 = W 1524 := by
  kernel_rfl

theorem pu1_keep_1525 (W : ℕ → Value) : chainV W pcsPU1 1525 = W 1525 := by
  kernel_rfl

theorem pu1_keep_1526 (W : ℕ → Value) : chainV W pcsPU1 1526 = W 1526 := by
  kernel_rfl

theorem pu1_keep_1527 (W : ℕ → Value) : chainV W pcsPU1 1527 = W 1527 := by
  kernel_rfl

theorem pu1_keep_1528 (W : ℕ → Value) : chainV W pcsPU1 1528 = W 1528 := by
  kernel_rfl

theorem pu1_keep_1529 (W : ℕ → Value) : chainV W pcsPU1 1529 = W 1529 := by
  kernel_rfl

theorem pu1_keep_1530 (W : ℕ → Value) : chainV W pcsPU1 1530 = W 1530 := by
  kernel_rfl

theorem pu1_keep_1531 (W : ℕ → Value) : chainV W pcsPU1 1531 = W 1531 := by
  kernel_rfl

theorem pu1_keep_1532 (W : ℕ → Value) : chainV W pcsPU1 1532 = W 1532 := by
  kernel_rfl

theorem pu1_keep_1533 (W : ℕ → Value) : chainV W pcsPU1 1533 = W 1533 := by
  kernel_rfl

theorem pu1_keep_1534 (W : ℕ → Value) : chainV W pcsPU1 1534 = W 1534 := by
  kernel_rfl

theorem pu1_keep_1535 (W : ℕ → Value) : chainV W pcsPU1 1535 = W 1535 := by
  kernel_rfl

theorem pu1_keep_1536 (W : ℕ → Value) : chainV W pcsPU1 1536 = W 1536 := by
  kernel_rfl

theorem pu1_keep_1537 (W : ℕ → Value) : chainV W pcsPU1 1537 = W 1537 := by
  kernel_rfl

theorem pu1_keep_1538 (W : ℕ → Value) : chainV W pcsPU1 1538 = W 1538 := by
  kernel_rfl

theorem pu1_keep_1539 (W : ℕ → Value) : chainV W pcsPU1 1539 = W 1539 := by
  kernel_rfl

theorem pu1_keep_1540 (W : ℕ → Value) : chainV W pcsPU1 1540 = W 1540 := by
  kernel_rfl

theorem pu1_keep_1541 (W : ℕ → Value) : chainV W pcsPU1 1541 = W 1541 := by
  kernel_rfl

theorem pu1_keep_1542 (W : ℕ → Value) : chainV W pcsPU1 1542 = W 1542 := by
  kernel_rfl

theorem pu1_keep_1543 (W : ℕ → Value) : chainV W pcsPU1 1543 = W 1543 := by
  kernel_rfl

theorem pu1_keep_1544 (W : ℕ → Value) : chainV W pcsPU1 1544 = W 1544 := by
  kernel_rfl

theorem pu1_keep_1545 (W : ℕ → Value) : chainV W pcsPU1 1545 = W 1545 := by
  kernel_rfl

theorem pu1_keep_1546 (W : ℕ → Value) : chainV W pcsPU1 1546 = W 1546 := by
  kernel_rfl

theorem pu1_keep_1547 (W : ℕ → Value) : chainV W pcsPU1 1547 = W 1547 := by
  kernel_rfl

theorem pu1_keep_1548 (W : ℕ → Value) : chainV W pcsPU1 1548 = W 1548 := by
  kernel_rfl

theorem pu1_keep_1549 (W : ℕ → Value) : chainV W pcsPU1 1549 = W 1549 := by
  kernel_rfl

theorem pu1_keep_1550 (W : ℕ → Value) : chainV W pcsPU1 1550 = W 1550 := by
  kernel_rfl

theorem pu1_keep_1551 (W : ℕ → Value) : chainV W pcsPU1 1551 = W 1551 := by
  kernel_rfl

theorem pu1_keep_1552 (W : ℕ → Value) : chainV W pcsPU1 1552 = W 1552 := by
  kernel_rfl

theorem pu1_keep_1553 (W : ℕ → Value) : chainV W pcsPU1 1553 = W 1553 := by
  kernel_rfl

theorem pu1_keep_1554 (W : ℕ → Value) : chainV W pcsPU1 1554 = W 1554 := by
  kernel_rfl

theorem pu1_keep_1555 (W : ℕ → Value) : chainV W pcsPU1 1555 = W 1555 := by
  kernel_rfl

theorem pu1_keep_1556 (W : ℕ → Value) : chainV W pcsPU1 1556 = W 1556 := by
  kernel_rfl

theorem pu1_keep_1557 (W : ℕ → Value) : chainV W pcsPU1 1557 = W 1557 := by
  kernel_rfl

theorem pu1_keep_1558 (W : ℕ → Value) : chainV W pcsPU1 1558 = W 1558 := by
  kernel_rfl

theorem pu1_keep_1559 (W : ℕ → Value) : chainV W pcsPU1 1559 = W 1559 := by
  kernel_rfl

theorem pu1_keep_1560 (W : ℕ → Value) : chainV W pcsPU1 1560 = W 1560 := by
  kernel_rfl

theorem pu1_keep_1561 (W : ℕ → Value) : chainV W pcsPU1 1561 = W 1561 := by
  kernel_rfl

theorem pu1_keep_1562 (W : ℕ → Value) : chainV W pcsPU1 1562 = W 1562 := by
  kernel_rfl

theorem pu1_keep_1563 (W : ℕ → Value) : chainV W pcsPU1 1563 = W 1563 := by
  kernel_rfl

theorem pu1_keep_1564 (W : ℕ → Value) : chainV W pcsPU1 1564 = W 1564 := by
  kernel_rfl

theorem pu1_keep_1565 (W : ℕ → Value) : chainV W pcsPU1 1565 = W 1565 := by
  kernel_rfl

theorem pu1_keep_1566 (W : ℕ → Value) : chainV W pcsPU1 1566 = W 1566 := by
  kernel_rfl

theorem pu1_keep_1567 (W : ℕ → Value) : chainV W pcsPU1 1567 = W 1567 := by
  kernel_rfl

theorem pu1_keep_1568 (W : ℕ → Value) : chainV W pcsPU1 1568 = W 1568 := by
  kernel_rfl

theorem pu1_keep_1569 (W : ℕ → Value) : chainV W pcsPU1 1569 = W 1569 := by
  kernel_rfl

theorem pu1_keep_1570 (W : ℕ → Value) : chainV W pcsPU1 1570 = W 1570 := by
  kernel_rfl

theorem pu1_keep_1571 (W : ℕ → Value) : chainV W pcsPU1 1571 = W 1571 := by
  kernel_rfl

theorem pu1_keep_1572 (W : ℕ → Value) : chainV W pcsPU1 1572 = W 1572 := by
  kernel_rfl

theorem pu1_keep_1573 (W : ℕ → Value) : chainV W pcsPU1 1573 = W 1573 := by
  kernel_rfl

theorem pu1_keep_1574 (W : ℕ → Value) : chainV W pcsPU1 1574 = W 1574 := by
  kernel_rfl

theorem pu1_keep_1575 (W : ℕ → Value) : chainV W pcsPU1 1575 = W 1575 := by
  kernel_rfl

theorem pu1_keep_1576 (W : ℕ → Value) : chainV W pcsPU1 1576 = W 1576 := by
  kernel_rfl

theorem pu1_keep_1577 (W : ℕ → Value) : chainV W pcsPU1 1577 = W 1577 := by
  kernel_rfl

theorem pu1_keep_1578 (W : ℕ → Value) : chainV W pcsPU1 1578 = W 1578 := by
  kernel_rfl

theorem pu1_keep_1579 (W : ℕ → Value) : chainV W pcsPU1 1579 = W 1579 := by
  kernel_rfl

theorem pu1_keep_1580 (W : ℕ → Value) : chainV W pcsPU1 1580 = W 1580 := by
  kernel_rfl

theorem pu1_keep_1581 (W : ℕ → Value) : chainV W pcsPU1 1581 = W 1581 := by
  kernel_rfl

theorem pu1_keep_1582 (W : ℕ → Value) : chainV W pcsPU1 1582 = W 1582 := by
  kernel_rfl

theorem pu1_keep_1583 (W : ℕ → Value) : chainV W pcsPU1 1583 = W 1583 := by
  kernel_rfl

theorem pu1_keep_1584 (W : ℕ → Value) : chainV W pcsPU1 1584 = W 1584 := by
  kernel_rfl

theorem pu1_keep_1585 (W : ℕ → Value) : chainV W pcsPU1 1585 = W 1585 := by
  kernel_rfl

theorem pu1_keep_1586 (W : ℕ → Value) : chainV W pcsPU1 1586 = W 1586 := by
  kernel_rfl

theorem pu1_keep_1587 (W : ℕ → Value) : chainV W pcsPU1 1587 = W 1587 := by
  kernel_rfl

theorem pu1_keep_1588 (W : ℕ → Value) : chainV W pcsPU1 1588 = W 1588 := by
  kernel_rfl

theorem pu1_keep_1589 (W : ℕ → Value) : chainV W pcsPU1 1589 = W 1589 := by
  kernel_rfl

theorem pu1_keep_1590 (W : ℕ → Value) : chainV W pcsPU1 1590 = W 1590 := by
  kernel_rfl

theorem pu1_keep_1591 (W : ℕ → Value) : chainV W pcsPU1 1591 = W 1591 := by
  kernel_rfl

theorem pu1_keep_1592 (W : ℕ → Value) : chainV W pcsPU1 1592 = W 1592 := by
  kernel_rfl

theorem pu1_keep_1593 (W : ℕ → Value) : chainV W pcsPU1 1593 = W 1593 := by
  kernel_rfl

theorem pu1_keep_1594 (W : ℕ → Value) : chainV W pcsPU1 1594 = W 1594 := by
  kernel_rfl

theorem pu1_keep_1595 (W : ℕ → Value) : chainV W pcsPU1 1595 = W 1595 := by
  kernel_rfl

theorem pu1_keep_1596 (W : ℕ → Value) : chainV W pcsPU1 1596 = W 1596 := by
  kernel_rfl

theorem pu1_keep_1597 (W : ℕ → Value) : chainV W pcsPU1 1597 = W 1597 := by
  kernel_rfl

theorem pu1_keep_1598 (W : ℕ → Value) : chainV W pcsPU1 1598 = W 1598 := by
  kernel_rfl

theorem pu1_keep_1599 (W : ℕ → Value) : chainV W pcsPU1 1599 = W 1599 := by
  kernel_rfl

theorem pu1_keep_1600 (W : ℕ → Value) : chainV W pcsPU1 1600 = W 1600 := by
  kernel_rfl

theorem pu1_keep_1601 (W : ℕ → Value) : chainV W pcsPU1 1601 = W 1601 := by
  kernel_rfl

theorem pu1_keep_1602 (W : ℕ → Value) : chainV W pcsPU1 1602 = W 1602 := by
  kernel_rfl

theorem pu1_keep_1603 (W : ℕ → Value) : chainV W pcsPU1 1603 = W 1603 := by
  kernel_rfl

theorem pu1_keep_1604 (W : ℕ → Value) : chainV W pcsPU1 1604 = W 1604 := by
  kernel_rfl

theorem pu1_keep_5128 (W : ℕ → Value) : chainV W pcsPU1 5128 = W 5128 := by
  kernel_rfl

theorem pu1_keep_5131 (W : ℕ → Value) : chainV W pcsPU1 5131 = W 5131 := by
  kernel_rfl

theorem pu1_keep_5134 (W : ℕ → Value) : chainV W pcsPU1 5134 = W 5134 := by
  kernel_rfl

theorem pu1_keep_5137 (W : ℕ → Value) : chainV W pcsPU1 5137 = W 5137 := by
  kernel_rfl

theorem pu1_keep_5140 (W : ℕ → Value) : chainV W pcsPU1 5140 = W 5140 := by
  kernel_rfl

theorem pu1_keep_5143 (W : ℕ → Value) : chainV W pcsPU1 5143 = W 5143 := by
  kernel_rfl

theorem pu1_keep_5146 (W : ℕ → Value) : chainV W pcsPU1 5146 = W 5146 := by
  kernel_rfl

theorem pu1_keep_5149 (W : ℕ → Value) : chainV W pcsPU1 5149 = W 5149 := by
  kernel_rfl

theorem pu1_keep_5152 (W : ℕ → Value) : chainV W pcsPU1 5152 = W 5152 := by
  kernel_rfl

theorem pu1_keep_5155 (W : ℕ → Value) : chainV W pcsPU1 5155 = W 5155 := by
  kernel_rfl

theorem pu1_keep_5158 (W : ℕ → Value) : chainV W pcsPU1 5158 = W 5158 := by
  kernel_rfl

theorem pu1_keep_5161 (W : ℕ → Value) : chainV W pcsPU1 5161 = W 5161 := by
  kernel_rfl

theorem pu1_keep_5164 (W : ℕ → Value) : chainV W pcsPU1 5164 = W 5164 := by
  kernel_rfl

theorem pu1_keep_5167 (W : ℕ → Value) : chainV W pcsPU1 5167 = W 5167 := by
  kernel_rfl

theorem pu1_keep_5170 (W : ℕ → Value) : chainV W pcsPU1 5170 = W 5170 := by
  kernel_rfl

theorem pu1_keep_5173 (W : ℕ → Value) : chainV W pcsPU1 5173 = W 5173 := by
  kernel_rfl

theorem pu1_keep_7257 (W : ℕ → Value) : chainV W pcsPU1 7257 = W 7257 := by
  kernel_rfl

theorem pu1_keep_8834 (W : ℕ → Value) : chainV W pcsPU1 8834 = W 8834 := by
  kernel_rfl

theorem pu1_keep_8835 (W : ℕ → Value) : chainV W pcsPU1 8835 = W 8835 := by
  kernel_rfl

theorem pu1_keep_8836 (W : ℕ → Value) : chainV W pcsPU1 8836 = W 8836 := by
  kernel_rfl

theorem pu1_keep_8837 (W : ℕ → Value) : chainV W pcsPU1 8837 = W 8837 := by
  kernel_rfl

theorem pu1_keep_8838 (W : ℕ → Value) : chainV W pcsPU1 8838 = W 8838 := by
  kernel_rfl

theorem pu1_keep_8839 (W : ℕ → Value) : chainV W pcsPU1 8839 = W 8839 := by
  kernel_rfl

theorem pu1_keep_8840 (W : ℕ → Value) : chainV W pcsPU1 8840 = W 8840 := by
  kernel_rfl

theorem pu1_keep_8841 (W : ℕ → Value) : chainV W pcsPU1 8841 = W 8841 := by
  kernel_rfl

theorem pu1_keep_8842 (W : ℕ → Value) : chainV W pcsPU1 8842 = W 8842 := by
  kernel_rfl

theorem pu1_keep_8843 (W : ℕ → Value) : chainV W pcsPU1 8843 = W 8843 := by
  kernel_rfl

theorem pu1_keep_8844 (W : ℕ → Value) : chainV W pcsPU1 8844 = W 8844 := by
  kernel_rfl

theorem pu1_keep_8845 (W : ℕ → Value) : chainV W pcsPU1 8845 = W 8845 := by
  kernel_rfl

theorem pu1_keep_8846 (W : ℕ → Value) : chainV W pcsPU1 8846 = W 8846 := by
  kernel_rfl

theorem pu1_keep_8847 (W : ℕ → Value) : chainV W pcsPU1 8847 = W 8847 := by
  kernel_rfl

theorem pu1_keep_8848 (W : ℕ → Value) : chainV W pcsPU1 8848 = W 8848 := by
  kernel_rfl

theorem pu1_keep_8849 (W : ℕ → Value) : chainV W pcsPU1 8849 = W 8849 := by
  kernel_rfl

theorem pu2_keep_1492 (W : ℕ → Value) : chainV W pcsPU2 1492 = W 1492 := by
  kernel_rfl

theorem pu2_keep_1493 (W : ℕ → Value) : chainV W pcsPU2 1493 = W 1493 := by
  kernel_rfl

theorem pu2_keep_1494 (W : ℕ → Value) : chainV W pcsPU2 1494 = W 1494 := by
  kernel_rfl

theorem pu2_keep_1495 (W : ℕ → Value) : chainV W pcsPU2 1495 = W 1495 := by
  kernel_rfl

theorem pu2_keep_1496 (W : ℕ → Value) : chainV W pcsPU2 1496 = W 1496 := by
  kernel_rfl

theorem pu2_keep_1497 (W : ℕ → Value) : chainV W pcsPU2 1497 = W 1497 := by
  kernel_rfl

theorem pu2_keep_1498 (W : ℕ → Value) : chainV W pcsPU2 1498 = W 1498 := by
  kernel_rfl

theorem pu2_keep_1499 (W : ℕ → Value) : chainV W pcsPU2 1499 = W 1499 := by
  kernel_rfl

theorem pu2_keep_1500 (W : ℕ → Value) : chainV W pcsPU2 1500 = W 1500 := by
  kernel_rfl

theorem pu2_keep_1501 (W : ℕ → Value) : chainV W pcsPU2 1501 = W 1501 := by
  kernel_rfl

theorem pu2_keep_1502 (W : ℕ → Value) : chainV W pcsPU2 1502 = W 1502 := by
  kernel_rfl

theorem pu2_keep_1503 (W : ℕ → Value) : chainV W pcsPU2 1503 = W 1503 := by
  kernel_rfl

theorem pu2_keep_1504 (W : ℕ → Value) : chainV W pcsPU2 1504 = W 1504 := by
  kernel_rfl

theorem pu2_keep_1505 (W : ℕ → Value) : chainV W pcsPU2 1505 = W 1505 := by
  kernel_rfl
end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
