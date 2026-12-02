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

theorem pb1586_raw (W : ℕ → Value) :
    chainV W pcsPB 1586 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7481) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1586 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1586 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 13) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1586_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1587_raw (W : ℕ → Value) :
    chainV W pcsPB 1587 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7482) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1587 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1587 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 14) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1587_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1588_raw (W : ℕ → Value) :
    chainV W pcsPB 1588 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7482) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1588 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1588 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 15) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1588_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1589_raw (W : ℕ → Value) :
    chainV W pcsPB 1589 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7483) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1589 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1589 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 16) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1589_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1590_raw (W : ℕ → Value) :
    chainV W pcsPB 1590 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7483) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1590 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1590 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 17) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1590_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1591_raw (W : ℕ → Value) :
    chainV W pcsPB 1591 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7484) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1591 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1591 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 18) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1591_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1592_raw (W : ℕ → Value) :
    chainV W pcsPB 1592 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7484) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1592 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1592 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 19) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1592_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1593_raw (W : ℕ → Value) :
    chainV W pcsPB 1593 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7485) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1593 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1593 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 20) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1593_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1594_raw (W : ℕ → Value) :
    chainV W pcsPB 1594 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7485) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1594 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1594 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 21) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1594_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1595_raw (W : ℕ → Value) :
    chainV W pcsPB 1595 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7486) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1595 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1595 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 22) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1595_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1596_raw (W : ℕ → Value) :
    chainV W pcsPB 1596 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7486) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1596 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1596 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 23) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1596_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1597_raw (W : ℕ → Value) :
    chainV W pcsPB 1597 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7487) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1597 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1597 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 24) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1597_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1598_raw (W : ℕ → Value) :
    chainV W pcsPB 1598 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7487) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1598 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1598 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 25) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1598_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1599_raw (W : ℕ → Value) :
    chainV W pcsPB 1599 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7488) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1599 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1599 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 26) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1599_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1600_raw (W : ℕ → Value) :
    chainV W pcsPB 1600 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7488) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1600 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1600 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 27) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1600_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1601_raw (W : ℕ → Value) :
    chainV W pcsPB 1601 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7489) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1601 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1601 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 28) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1601_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1602_raw (W : ℕ → Value) :
    chainV W pcsPB 1602 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7489) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1602 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1602 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 29) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1602_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1603_raw (W : ℕ → Value) :
    chainV W pcsPB 1603 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7490) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)) := by
  kernel_rfl

theorem pb1603 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1603 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 30) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1603_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb1604_raw (W : ℕ → Value) :
    chainV W pcsPB 1604 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7490) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).2)) := by
  kernel_rfl

theorem pb1604 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 1604 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 31) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb1604_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5128_raw (W : ℕ → Value) :
    chainV W pcsPB 5128 =
    (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7449) (W 8692) (joinValue
      (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)) := by
  kernel_rfl

theorem pb5128 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5128 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 12) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb5128_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5131_raw (W : ℕ → Value) :
    chainV W pcsPB 5131 =
    (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7449) (W 8692) (joinValue
      (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).2)) := by
  kernel_rfl

theorem pb5131 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5131 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 13) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb5131_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5134_raw (W : ℕ → Value) :
    chainV W pcsPB 5134 =
    (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7450) (W 8692) (joinValue
      (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)) := by
  kernel_rfl

theorem pb5134 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5134 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 14) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb5134_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5137_raw (W : ℕ → Value) :
    chainV W pcsPB 5137 =
    (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7450) (W 8692) (joinValue
      (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).2)) := by
  kernel_rfl

theorem pb5137 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5137 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 15) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb5137_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5140_raw (W : ℕ → Value) :
    chainV W pcsPB 5140 =
    (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7457) (W 8692) (joinValue
      (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)) := by
  kernel_rfl

theorem pb5140 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5140 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 28) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb5140_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5143_raw (W : ℕ → Value) :
    chainV W pcsPB 5143 =
    (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7457) (W 8692) (joinValue
      (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).2)) := by
  kernel_rfl

theorem pb5143 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5143 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 29) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb5143_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5146_raw (W : ℕ → Value) :
    chainV W pcsPB 5146 =
    (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7458) (W 8692) (joinValue
      (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)) := by
  kernel_rfl

theorem pb5146 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5146 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 30) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb5146_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5149_raw (W : ℕ → Value) :
    chainV W pcsPB 5149 =
    (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7458) (W 8692) (joinValue
      (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).2)) := by
  kernel_rfl

theorem pb5149 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5149 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 31) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb5149_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5152_raw (W : ℕ → Value) :
    chainV W pcsPB 5152 =
    (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7465) (W 8692) (joinValue
      (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)) := by
  kernel_rfl

theorem pb5152 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5152 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 12) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb5152_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5155_raw (W : ℕ → Value) :
    chainV W pcsPB 5155 =
    (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7465) (W 8692) (joinValue
      (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).2)) := by
  kernel_rfl

theorem pb5155 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5155 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 13) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb5155_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5158_raw (W : ℕ → Value) :
    chainV W pcsPB 5158 =
    (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7466) (W 8692) (joinValue
      (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)) := by
  kernel_rfl

theorem pb5158 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5158 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 14) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb5158_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5161_raw (W : ℕ → Value) :
    chainV W pcsPB 5161 =
    (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7466) (W 8692) (joinValue
      (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).2)) := by
  kernel_rfl

theorem pb5161 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5161 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 15) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb5161_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5164_raw (W : ℕ → Value) :
    chainV W pcsPB 5164 =
    (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7473) (W 8692) (joinValue
      (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)) := by
  kernel_rfl

theorem pb5164 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5164 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 28) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb5164_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5167_raw (W : ℕ → Value) :
    chainV W pcsPB 5167 =
    (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7473) (W 8692) (joinValue
      (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).2)) := by
  kernel_rfl

theorem pb5167 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5167 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 29) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb5167_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5170_raw (W : ℕ → Value) :
    chainV W pcsPB 5170 =
    (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7474) (W 8692) (joinValue
      (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)) := by
  kernel_rfl

theorem pb5170 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5170 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 30) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb5170_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5173_raw (W : ℕ → Value) :
    chainV W pcsPB 5173 =
    (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7474) (W 8692) (joinValue
      (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).2)) := by
  kernel_rfl

theorem pb5173 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5173 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 31) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP0_eq, pb5173_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5733_raw (W : ℕ → Value) :
    chainV W pcsPB 5733 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true
      (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7441) (W 8692) (joinValue (okVal (.bits 32 0)
      (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal
      (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7441) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)))) (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7442) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7442) (W 8692) (joinValue (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)))))).1 := by
  kernel_rfl

theorem pb5733 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5733 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 0 28) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 0 29) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP0_eq, pb5733_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5734_raw (W : ℕ → Value) :
    chainV W pcsPB 5734 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true
      (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7441) (W 8692) (joinValue (okVal (.bits 32 0)
      (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal
      (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7441) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)))) (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7442) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7442) (W 8692) (joinValue (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)))))).2 := by
  kernel_rfl

theorem pb5734 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5734 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 0 30) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 0 31) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP0_eq, pb5734_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5735_raw (W : ℕ → Value) :
    chainV W pcsPB 5735 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true
      (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7439) (W 8692) (joinValue (okVal (.bits 32 0)
      (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal
      (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7439) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)))) (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7440) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7440) (W 8692) (joinValue (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)))))).1 := by
  kernel_rfl

theorem pb5735 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5735 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 0 24) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 0 25) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP0_eq, pb5735_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5736_raw (W : ℕ → Value) :
    chainV W pcsPB 5736 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true
      (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7439) (W 8692) (joinValue (okVal (.bits 32 0)
      (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal
      (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7439) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)))) (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7440) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7440) (W 8692) (joinValue (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)))))).2 := by
  kernel_rfl

theorem pb5736 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5736 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 0 26) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 0 27) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP0_eq, pb5736_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5737_raw (W : ℕ → Value) :
    chainV W pcsPB 5737 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true
      (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7437) (W 8692) (joinValue (okVal (.bits 32 0)
      (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal
      (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7437) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)))) (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7438) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7438) (W 8692) (joinValue (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)))))).1 := by
  kernel_rfl

theorem pb5737 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5737 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 0 20) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 0 21) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP0_eq, pb5737_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5738_raw (W : ℕ → Value) :
    chainV W pcsPB 5738 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true
      (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7437) (W 8692) (joinValue (okVal (.bits 32 0)
      (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal
      (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7437) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)))) (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7438) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7438) (W 8692) (joinValue (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)))))).2 := by
  kernel_rfl

theorem pb5738 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5738 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 0 22) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 0 23) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP0_eq, pb5738_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5739_raw (W : ℕ → Value) :
    chainV W pcsPB 5739 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true
      (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7435) (W 8692) (joinValue (okVal (.bits 32 0)
      (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal
      (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7435) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)))) (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7436) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7436) (W 8692) (joinValue (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)))))).1 := by
  kernel_rfl

theorem pb5739 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5739 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 0 16) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 0 17) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP0_eq, pb5739_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5740_raw (W : ℕ → Value) :
    chainV W pcsPB 5740 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true
      (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7435) (W 8692) (joinValue (okVal (.bits 32 0)
      (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal
      (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7435) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)))) (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7436) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7436) (W 8692) (joinValue (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)))))).2 := by
  kernel_rfl

theorem pb5740 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5740 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 0 18) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 0 19) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP0_eq, pb5740_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5741_raw (W : ℕ → Value) :
    chainV W pcsPB 5741 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true
      (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7433) (W 8692) (joinValue (okVal (.bits 32 0)
      (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal
      (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7433) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)))) (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7434) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7434) (W 8692) (joinValue (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)))))).1 := by
  kernel_rfl

theorem pb5741 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5741 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 0 12) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 0 13) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP0_eq, pb5741_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5742_raw (W : ℕ → Value) :
    chainV W pcsPB 5742 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true
      (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7433) (W 8692) (joinValue (okVal (.bits 32 0)
      (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal
      (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7433) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)))) (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7434) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7434) (W 8692) (joinValue (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)))))).2 := by
  kernel_rfl

theorem pb5742 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5742 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 0 14) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 0 15) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP0_eq, pb5742_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5743_raw (W : ℕ → Value) :
    chainV W pcsPB 5743 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true
      (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7431) (W 8692) (joinValue (okVal (.bits 32 0)
      (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal
      (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7431) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)))) (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7432) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7432) (W 8692) (joinValue (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)))))).1 := by
  kernel_rfl

theorem pb5743 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5743 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 0 8) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 0 9) * abiFloat p.scaleLog2Bits + (M
      * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP0_eq, pb5743_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5744_raw (W : ℕ → Value) :
    chainV W pcsPB 5744 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true
      (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7431) (W 8692) (joinValue (okVal (.bits 32 0)
      (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal
      (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7431) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)))) (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7432) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7432) (W 8692) (joinValue (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)))))).2 := by
  kernel_rfl

theorem pb5744 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5744 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 0 10) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 0 11) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP0_eq, pb5744_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5745_raw (W : ℕ → Value) :
    chainV W pcsPB 5745 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true
      (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8688) (W 8692) (joinValue (okVal (.bits 32 0)
      (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal
      (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8688) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)))) (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 8687) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8687) (W 8692) (joinValue (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)))))).1 := by
  kernel_rfl

theorem pb5745 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5745 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 0 4) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 0 5) * abiFloat p.scaleLog2Bits + (M
      * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP0_eq, pb5745_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5746_raw (W : ℕ → Value) :
    chainV W pcsPB 5746 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true
      (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8688) (W 8692) (joinValue (okVal (.bits 32 0)
      (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal
      (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8688) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)))) (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 8687) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8687) (W 8692) (joinValue (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)))))).2 := by
  kernel_rfl

theorem pb5746 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5746 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 0 6) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 0 7) * abiFloat p.scaleLog2Bits + (M
      * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP0_eq, pb5746_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5747_raw (W : ℕ → Value) :
    chainV W pcsPB 5747 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true
      (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8690) (W 8692) (joinValue (okVal (.bits 32 0)
      (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal
      (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8690) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)))) (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 8689) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8689) (W 8692) (joinValue (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)))))).1 := by
  kernel_rfl

theorem pb5747 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5747 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 0 0) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 0 1) * abiFloat p.scaleLog2Bits + (M
      * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP0_eq, pb5747_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb5748_raw (W : ℕ → Value) :
    chainV W pcsPB 5748 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true
      (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8690) (W 8692) (joinValue (okVal (.bits 32 0)
      (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal
      (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8690) (W 8692)
      (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514)
      (W 1230))))))).1)))) (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 8689) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8689) (W 8692) (joinValue (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).1)))))).2 := by
  kernel_rfl

theorem pb5748 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 5748 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 0 2) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 0 3) * abiFloat p.scaleLog2Bits + (M
      * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP0_eq, pb5748_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8798_raw (W : ℕ → Value) :
    chainV W pcsPB 8798 =
    (joinValue (okVal (.bits 32 0) (cvtPE (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0)
      (fma2E (W 7449) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (.float .f32 (swLane (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7449) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1)))) (okVal (.bits 32 0) (cvtPE
      (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7450) (W 8692) (joinValue
      (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).2)) (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7450) (W
      8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8798 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8798 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 12) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 13) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 1 14) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float
      .bf16 (Real.rpow 2 ((v.sv 1 15) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8798_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8799_raw (W : ℕ → Value) :
    chainV W pcsPB 8799 =
    (joinValue (okVal (.bits 32 0) (cvtPE (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0)
      (fma2E (W 7457) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (.float .f32 (swLane (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7457) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1)))) (okVal (.bits 32 0) (cvtPE
      (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7458) (W 8692) (joinValue
      (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).2)) (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7458) (W
      8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8799 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8799 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 28) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 29) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 1 30) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float
      .bf16 (Real.rpow 2 ((v.sv 1 31) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8799_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8800_raw (W : ℕ → Value) :
    chainV W pcsPB 8800 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7443) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E
      true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7443) (W 8692) (joinValue (okVal (.bits
      32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))
      (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64
      0) (fma2E (W 7444) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7444) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8800 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8800 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 0) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 1) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 1 2) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float .bf16
      (Real.rpow 2 ((v.sv 1 3) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8800_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8801_raw (W : ℕ → Value) :
    chainV W pcsPB 8801 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7445) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E
      true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7445) (W 8692) (joinValue (okVal (.bits
      32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))
      (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64
      0) (fma2E (W 7446) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7446) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8801 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8801 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 4) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 5) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 1 6) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float .bf16
      (Real.rpow 2 ((v.sv 1 7) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8801_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8802_raw (W : ℕ → Value) :
    chainV W pcsPB 8802 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7447) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E
      true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7447) (W 8692) (joinValue (okVal (.bits
      32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))
      (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64
      0) (fma2E (W 7448) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7448) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8802 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8802 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 8) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 9) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 1 10) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float
      .bf16 (Real.rpow 2 ((v.sv 1 11) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8802_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8803_raw (W : ℕ → Value) :
    chainV W pcsPB 8803 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7451) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E
      true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7451) (W 8692) (joinValue (okVal (.bits
      32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))
      (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64
      0) (fma2E (W 7452) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7452) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8803 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8803 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 16) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 17) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 1 18) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float
      .bf16 (Real.rpow 2 ((v.sv 1 19) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8803_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8804_raw (W : ℕ → Value) :
    chainV W pcsPB 8804 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7453) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E
      true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7453) (W 8692) (joinValue (okVal (.bits
      32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))
      (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64
      0) (fma2E (W 7454) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7454) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8804 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8804 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 20) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 21) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 1 22) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float
      .bf16 (Real.rpow 2 ((v.sv 1 23) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8804_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8805_raw (W : ℕ → Value) :
    chainV W pcsPB 8805 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7455) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E
      true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7455) (W 8692) (joinValue (okVal (.bits
      32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))
      (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64
      0) (fma2E (W 7456) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7456) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8805 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8805 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 24) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 25) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 1 26) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float
      .bf16 (Real.rpow 2 ((v.sv 1 27) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8805_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8834_raw (W : ℕ → Value) :
    chainV W pcsPB 8834 =
    (joinValue (okVal (.bits 32 0) (cvtPE (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0)
      (fma2E (W 7465) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (.float .f32 (swLane (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7465) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1)))) (okVal (.bits 32 0) (cvtPE
      (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7466) (W 8692) (joinValue
      (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).2)) (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7466) (W
      8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8834 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8834 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 12) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 13) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 2 14) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float
      .bf16 (Real.rpow 2 ((v.sv 2 15) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8834_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8835_raw (W : ℕ → Value) :
    chainV W pcsPB 8835 =
    (joinValue (okVal (.bits 32 0) (cvtPE (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0)
      (fma2E (W 7473) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (.float .f32 (swLane (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7473) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1)))) (okVal (.bits 32 0) (cvtPE
      (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7474) (W 8692) (joinValue
      (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))))))).2)) (.float .f32 (swLane (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7474) (W
      8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8835 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8835 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 28) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 29) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 2 30) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float
      .bf16 (Real.rpow 2 ((v.sv 2 31) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8835_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8836_raw (W : ℕ → Value) :
    chainV W pcsPB 8836 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7459) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E
      true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7459) (W 8692) (joinValue (okVal (.bits
      32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))
      (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64
      0) (fma2E (W 7460) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7460) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8836 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8836 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 0) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 1) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 2 2) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float .bf16
      (Real.rpow 2 ((v.sv 2 3) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8836_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8837_raw (W : ℕ → Value) :
    chainV W pcsPB 8837 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7461) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E
      true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7461) (W 8692) (joinValue (okVal (.bits
      32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))
      (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64
      0) (fma2E (W 7462) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7462) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8837 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8837 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 4) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 5) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 2 6) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float .bf16
      (Real.rpow 2 ((v.sv 2 7) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8837_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8838_raw (W : ℕ → Value) :
    chainV W pcsPB 8838 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7463) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E
      true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7463) (W 8692) (joinValue (okVal (.bits
      32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))
      (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64
      0) (fma2E (W 7464) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7464) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8838 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8838 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 8) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 9) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 2 10) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float
      .bf16 (Real.rpow 2 ((v.sv 2 11) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8838_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8839_raw (W : ℕ → Value) :
    chainV W pcsPB 8839 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7467) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E
      true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7467) (W 8692) (joinValue (okVal (.bits
      32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))
      (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64
      0) (fma2E (W 7468) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7468) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8839 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8839 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 16) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 17) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 2 18) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float
      .bf16 (Real.rpow 2 ((v.sv 2 19) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8839_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8840_raw (W : ℕ → Value) :
    chainV W pcsPB 8840 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7469) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E
      true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7469) (W 8692) (joinValue (okVal (.bits
      32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))
      (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64
      0) (fma2E (W 7470) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7470) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8840 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8840 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 20) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 21) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 2 22) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float
      .bf16 (Real.rpow 2 ((v.sv 2 23) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8840_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8841_raw (W : ℕ → Value) :
    chainV W pcsPB 8841 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7471) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E
      true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7471) (W 8692) (joinValue (okVal (.bits
      32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))
      (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64
      0) (fma2E (W 7472) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7472) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8841 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8841 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 24) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 25) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 2 26) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float
      .bf16 (Real.rpow 2 ((v.sv 2 27) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8841_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8842_raw (W : ℕ → Value) :
    chainV W pcsPB 8842 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7475) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E
      true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7475) (W 8692) (joinValue (okVal (.bits
      32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))
      (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64
      0) (fma2E (W 7476) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7476) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8842 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8842 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 0) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 1) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 3 2) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float .bf16
      (Real.rpow 2 ((v.sv 3 3) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8842_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8843_raw (W : ℕ → Value) :
    chainV W pcsPB 8843 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7477) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E
      true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7477) (W 8692) (joinValue (okVal (.bits
      32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))
      (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64
      0) (fma2E (W 7478) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7478) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8843 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8843 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 4) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 5) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 3 6) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float .bf16
      (Real.rpow 2 ((v.sv 3 7) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8843_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8844_raw (W : ℕ → Value) :
    chainV W pcsPB 8844 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7479) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E
      true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7479) (W 8692) (joinValue (okVal (.bits
      32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))
      (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64
      0) (fma2E (W 7480) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7480) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8844 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8844 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 8) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 9) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 3 10) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float
      .bf16 (Real.rpow 2 ((v.sv 3 11) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8844_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8845_raw (W : ℕ → Value) :
    chainV W pcsPB 8845 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7481) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E
      true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7481) (W 8692) (joinValue (okVal (.bits
      32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))
      (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64
      0) (fma2E (W 7482) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7482) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8845 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8845 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 12) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 13) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 3 14) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float
      .bf16 (Real.rpow 2 ((v.sv 3 15) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8845_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8846_raw (W : ℕ → Value) :
    chainV W pcsPB 8846 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7483) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E
      true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7483) (W 8692) (joinValue (okVal (.bits
      32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))
      (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64
      0) (fma2E (W 7484) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7484) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8846 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8846 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 16) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 17) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 3 18) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float
      .bf16 (Real.rpow 2 ((v.sv 3 19) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8846_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8847_raw (W : ℕ → Value) :
    chainV W pcsPB 8847 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7485) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E
      true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7485) (W 8692) (joinValue (okVal (.bits
      32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))
      (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64
      0) (fma2E (W 7486) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7486) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8847 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8847 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 20) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 21) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 3 22) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float
      .bf16 (Real.rpow 2 ((v.sv 3 23) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8847_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8848_raw (W : ℕ → Value) :
    chainV W pcsPB 8848 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7487) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E
      true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7487) (W 8692) (joinValue (okVal (.bits
      32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))
      (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64
      0) (fma2E (W 7488) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7488) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8848 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8848 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 24) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 25) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 3 26) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float
      .bf16 (Real.rpow 2 ((v.sv 3 27) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8848_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp

theorem pb8849_raw (W : ℕ → Value) :
    chainV W pcsPB 8849 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal
      (.bits 64 0) (fma2E (W 7489) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W
      1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E
      true (splitValue 64 (okVal (.bits 64 0) (fma2E (W 7489) (W 8692) (joinValue (okVal (.bits
      32 0) (mulE (W 5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))
      (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (okVal (.bits 64
      0) (fma2E (W 7490) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W 5514) (W 1230))) (okVal
      (.bits 32 0) (mulE (W 5514) (W 1230))))))).2)) (okVal (.bits 32 0) (ex2E true (splitValue
      64 (okVal (.bits 64 0) (fma2E (W 7490) (W 8692) (joinValue (okVal (.bits 32 0) (mulE (W
      5514) (W 1230))) (okVal (.bits 32 0) (mulE (W 5514) (W 1230))))))).1))))) := by
  kernel_rfl

theorem pb8849 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP0 p L g v 8849 =
    (.pair (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 28) * abiFloat p.scaleLog2Bits + (M *
      (-abiFloat p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 29) * abiFloat
      p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))))) (.pair (.float .bf16 (Real.rpow 2
      ((v.sv 3 30) * abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits))))) (.float
      .bf16 (Real.rpow 2 ((v.sv 3 31) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))))) := by
  rw [vP0_eq, pb8849_raw]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte, hM]
  pb_simp hp


theorem pu2_keep_1506 (W : ℕ → Value) : chainV W pcsPU2 1506 = W 1506 := by
  kernel_rfl

theorem pu2_keep_1507 (W : ℕ → Value) : chainV W pcsPU2 1507 = W 1507 := by
  kernel_rfl

theorem pu2_keep_1508 (W : ℕ → Value) : chainV W pcsPU2 1508 = W 1508 := by
  kernel_rfl

theorem pu2_keep_1509 (W : ℕ → Value) : chainV W pcsPU2 1509 = W 1509 := by
  kernel_rfl

theorem pu2_keep_1510 (W : ℕ → Value) : chainV W pcsPU2 1510 = W 1510 := by
  kernel_rfl

theorem pu2_keep_1511 (W : ℕ → Value) : chainV W pcsPU2 1511 = W 1511 := by
  kernel_rfl

theorem pu2_keep_1512 (W : ℕ → Value) : chainV W pcsPU2 1512 = W 1512 := by
  kernel_rfl

theorem pu2_keep_1513 (W : ℕ → Value) : chainV W pcsPU2 1513 = W 1513 := by
  kernel_rfl

theorem pu2_keep_1514 (W : ℕ → Value) : chainV W pcsPU2 1514 = W 1514 := by
  kernel_rfl

theorem pu2_keep_1515 (W : ℕ → Value) : chainV W pcsPU2 1515 = W 1515 := by
  kernel_rfl

theorem pu2_keep_1516 (W : ℕ → Value) : chainV W pcsPU2 1516 = W 1516 := by
  kernel_rfl

theorem pu2_keep_1517 (W : ℕ → Value) : chainV W pcsPU2 1517 = W 1517 := by
  kernel_rfl

theorem pu2_keep_1518 (W : ℕ → Value) : chainV W pcsPU2 1518 = W 1518 := by
  kernel_rfl

theorem pu2_keep_1519 (W : ℕ → Value) : chainV W pcsPU2 1519 = W 1519 := by
  kernel_rfl

theorem pu2_keep_1520 (W : ℕ → Value) : chainV W pcsPU2 1520 = W 1520 := by
  kernel_rfl

theorem pu2_keep_1521 (W : ℕ → Value) : chainV W pcsPU2 1521 = W 1521 := by
  kernel_rfl

theorem pu2_keep_1522 (W : ℕ → Value) : chainV W pcsPU2 1522 = W 1522 := by
  kernel_rfl

theorem pu2_keep_1523 (W : ℕ → Value) : chainV W pcsPU2 1523 = W 1523 := by
  kernel_rfl

theorem pu2_keep_1524 (W : ℕ → Value) : chainV W pcsPU2 1524 = W 1524 := by
  kernel_rfl

theorem pu2_keep_1525 (W : ℕ → Value) : chainV W pcsPU2 1525 = W 1525 := by
  kernel_rfl

theorem pu2_keep_1526 (W : ℕ → Value) : chainV W pcsPU2 1526 = W 1526 := by
  kernel_rfl

theorem pu2_keep_1527 (W : ℕ → Value) : chainV W pcsPU2 1527 = W 1527 := by
  kernel_rfl

theorem pu2_keep_1528 (W : ℕ → Value) : chainV W pcsPU2 1528 = W 1528 := by
  kernel_rfl

theorem pu2_keep_1529 (W : ℕ → Value) : chainV W pcsPU2 1529 = W 1529 := by
  kernel_rfl

theorem pu2_keep_1530 (W : ℕ → Value) : chainV W pcsPU2 1530 = W 1530 := by
  kernel_rfl

theorem pu2_keep_1531 (W : ℕ → Value) : chainV W pcsPU2 1531 = W 1531 := by
  kernel_rfl

theorem pu2_keep_1532 (W : ℕ → Value) : chainV W pcsPU2 1532 = W 1532 := by
  kernel_rfl

theorem pu2_keep_1533 (W : ℕ → Value) : chainV W pcsPU2 1533 = W 1533 := by
  kernel_rfl

theorem pu2_keep_1534 (W : ℕ → Value) : chainV W pcsPU2 1534 = W 1534 := by
  kernel_rfl

theorem pu2_keep_1535 (W : ℕ → Value) : chainV W pcsPU2 1535 = W 1535 := by
  kernel_rfl

theorem pu2_keep_1536 (W : ℕ → Value) : chainV W pcsPU2 1536 = W 1536 := by
  kernel_rfl

theorem pu2_keep_1537 (W : ℕ → Value) : chainV W pcsPU2 1537 = W 1537 := by
  kernel_rfl

theorem pu2_keep_1538 (W : ℕ → Value) : chainV W pcsPU2 1538 = W 1538 := by
  kernel_rfl

theorem pu2_keep_1539 (W : ℕ → Value) : chainV W pcsPU2 1539 = W 1539 := by
  kernel_rfl

theorem pu2_keep_1540 (W : ℕ → Value) : chainV W pcsPU2 1540 = W 1540 := by
  kernel_rfl

theorem pu2_keep_1541 (W : ℕ → Value) : chainV W pcsPU2 1541 = W 1541 := by
  kernel_rfl

theorem pu2_keep_1542 (W : ℕ → Value) : chainV W pcsPU2 1542 = W 1542 := by
  kernel_rfl

theorem pu2_keep_1543 (W : ℕ → Value) : chainV W pcsPU2 1543 = W 1543 := by
  kernel_rfl

theorem pu2_keep_1544 (W : ℕ → Value) : chainV W pcsPU2 1544 = W 1544 := by
  kernel_rfl

theorem pu2_keep_1545 (W : ℕ → Value) : chainV W pcsPU2 1545 = W 1545 := by
  kernel_rfl

theorem pu2_keep_1546 (W : ℕ → Value) : chainV W pcsPU2 1546 = W 1546 := by
  kernel_rfl

theorem pu2_keep_1547 (W : ℕ → Value) : chainV W pcsPU2 1547 = W 1547 := by
  kernel_rfl

theorem pu2_keep_1548 (W : ℕ → Value) : chainV W pcsPU2 1548 = W 1548 := by
  kernel_rfl

theorem pu2_keep_1549 (W : ℕ → Value) : chainV W pcsPU2 1549 = W 1549 := by
  kernel_rfl

theorem pu2_keep_1550 (W : ℕ → Value) : chainV W pcsPU2 1550 = W 1550 := by
  kernel_rfl

theorem pu2_keep_1551 (W : ℕ → Value) : chainV W pcsPU2 1551 = W 1551 := by
  kernel_rfl

theorem pu2_keep_1552 (W : ℕ → Value) : chainV W pcsPU2 1552 = W 1552 := by
  kernel_rfl

theorem pu2_keep_1553 (W : ℕ → Value) : chainV W pcsPU2 1553 = W 1553 := by
  kernel_rfl

theorem pu2_keep_1554 (W : ℕ → Value) : chainV W pcsPU2 1554 = W 1554 := by
  kernel_rfl

theorem pu2_keep_1555 (W : ℕ → Value) : chainV W pcsPU2 1555 = W 1555 := by
  kernel_rfl

theorem pu2_keep_1556 (W : ℕ → Value) : chainV W pcsPU2 1556 = W 1556 := by
  kernel_rfl

theorem pu2_keep_1557 (W : ℕ → Value) : chainV W pcsPU2 1557 = W 1557 := by
  kernel_rfl

theorem pu2_keep_1558 (W : ℕ → Value) : chainV W pcsPU2 1558 = W 1558 := by
  kernel_rfl

theorem pu2_keep_1559 (W : ℕ → Value) : chainV W pcsPU2 1559 = W 1559 := by
  kernel_rfl

theorem pu2_keep_1560 (W : ℕ → Value) : chainV W pcsPU2 1560 = W 1560 := by
  kernel_rfl

theorem pu2_keep_1561 (W : ℕ → Value) : chainV W pcsPU2 1561 = W 1561 := by
  kernel_rfl

theorem pu2_keep_1562 (W : ℕ → Value) : chainV W pcsPU2 1562 = W 1562 := by
  kernel_rfl

theorem pu2_keep_1563 (W : ℕ → Value) : chainV W pcsPU2 1563 = W 1563 := by
  kernel_rfl

theorem pu2_keep_1564 (W : ℕ → Value) : chainV W pcsPU2 1564 = W 1564 := by
  kernel_rfl

theorem pu2_keep_1565 (W : ℕ → Value) : chainV W pcsPU2 1565 = W 1565 := by
  kernel_rfl

theorem pu2_keep_1566 (W : ℕ → Value) : chainV W pcsPU2 1566 = W 1566 := by
  kernel_rfl

theorem pu2_keep_1567 (W : ℕ → Value) : chainV W pcsPU2 1567 = W 1567 := by
  kernel_rfl

theorem pu2_keep_1568 (W : ℕ → Value) : chainV W pcsPU2 1568 = W 1568 := by
  kernel_rfl

theorem pu2_keep_1569 (W : ℕ → Value) : chainV W pcsPU2 1569 = W 1569 := by
  kernel_rfl

theorem pu2_keep_1570 (W : ℕ → Value) : chainV W pcsPU2 1570 = W 1570 := by
  kernel_rfl

theorem pu2_keep_1571 (W : ℕ → Value) : chainV W pcsPU2 1571 = W 1571 := by
  kernel_rfl

theorem pu2_keep_1572 (W : ℕ → Value) : chainV W pcsPU2 1572 = W 1572 := by
  kernel_rfl

theorem pu2_keep_1573 (W : ℕ → Value) : chainV W pcsPU2 1573 = W 1573 := by
  kernel_rfl

theorem pu2_keep_1574 (W : ℕ → Value) : chainV W pcsPU2 1574 = W 1574 := by
  kernel_rfl

theorem pu2_keep_1575 (W : ℕ → Value) : chainV W pcsPU2 1575 = W 1575 := by
  kernel_rfl

theorem pu2_keep_1576 (W : ℕ → Value) : chainV W pcsPU2 1576 = W 1576 := by
  kernel_rfl

theorem pu2_keep_1577 (W : ℕ → Value) : chainV W pcsPU2 1577 = W 1577 := by
  kernel_rfl

theorem pu2_keep_1578 (W : ℕ → Value) : chainV W pcsPU2 1578 = W 1578 := by
  kernel_rfl

theorem pu2_keep_1579 (W : ℕ → Value) : chainV W pcsPU2 1579 = W 1579 := by
  kernel_rfl

theorem pu2_keep_1580 (W : ℕ → Value) : chainV W pcsPU2 1580 = W 1580 := by
  kernel_rfl

theorem pu2_keep_1581 (W : ℕ → Value) : chainV W pcsPU2 1581 = W 1581 := by
  kernel_rfl

theorem pu2_keep_1582 (W : ℕ → Value) : chainV W pcsPU2 1582 = W 1582 := by
  kernel_rfl

theorem pu2_keep_1583 (W : ℕ → Value) : chainV W pcsPU2 1583 = W 1583 := by
  kernel_rfl

theorem pu2_keep_1584 (W : ℕ → Value) : chainV W pcsPU2 1584 = W 1584 := by
  kernel_rfl

theorem pu2_keep_1585 (W : ℕ → Value) : chainV W pcsPU2 1585 = W 1585 := by
  kernel_rfl

theorem pu2_keep_1586 (W : ℕ → Value) : chainV W pcsPU2 1586 = W 1586 := by
  kernel_rfl

theorem pu2_keep_1587 (W : ℕ → Value) : chainV W pcsPU2 1587 = W 1587 := by
  kernel_rfl

theorem pu2_keep_1588 (W : ℕ → Value) : chainV W pcsPU2 1588 = W 1588 := by
  kernel_rfl

theorem pu2_keep_1589 (W : ℕ → Value) : chainV W pcsPU2 1589 = W 1589 := by
  kernel_rfl

theorem pu2_keep_1590 (W : ℕ → Value) : chainV W pcsPU2 1590 = W 1590 := by
  kernel_rfl

theorem pu2_keep_1591 (W : ℕ → Value) : chainV W pcsPU2 1591 = W 1591 := by
  kernel_rfl

theorem pu2_keep_1592 (W : ℕ → Value) : chainV W pcsPU2 1592 = W 1592 := by
  kernel_rfl

theorem pu2_keep_1593 (W : ℕ → Value) : chainV W pcsPU2 1593 = W 1593 := by
  kernel_rfl

theorem pu2_keep_1594 (W : ℕ → Value) : chainV W pcsPU2 1594 = W 1594 := by
  kernel_rfl

theorem pu2_keep_1595 (W : ℕ → Value) : chainV W pcsPU2 1595 = W 1595 := by
  kernel_rfl

theorem pu2_keep_1596 (W : ℕ → Value) : chainV W pcsPU2 1596 = W 1596 := by
  kernel_rfl

theorem pu2_keep_1597 (W : ℕ → Value) : chainV W pcsPU2 1597 = W 1597 := by
  kernel_rfl

theorem pu2_keep_1598 (W : ℕ → Value) : chainV W pcsPU2 1598 = W 1598 := by
  kernel_rfl

theorem pu2_keep_1599 (W : ℕ → Value) : chainV W pcsPU2 1599 = W 1599 := by
  kernel_rfl

theorem pu2_keep_1600 (W : ℕ → Value) : chainV W pcsPU2 1600 = W 1600 := by
  kernel_rfl

theorem pu2_keep_1601 (W : ℕ → Value) : chainV W pcsPU2 1601 = W 1601 := by
  kernel_rfl

theorem pu2_keep_1602 (W : ℕ → Value) : chainV W pcsPU2 1602 = W 1602 := by
  kernel_rfl

theorem pu2_keep_1603 (W : ℕ → Value) : chainV W pcsPU2 1603 = W 1603 := by
  kernel_rfl

theorem pu2_keep_1604 (W : ℕ → Value) : chainV W pcsPU2 1604 = W 1604 := by
  kernel_rfl

theorem pu2_keep_5128 (W : ℕ → Value) : chainV W pcsPU2 5128 = W 5128 := by
  kernel_rfl

theorem pu2_keep_5131 (W : ℕ → Value) : chainV W pcsPU2 5131 = W 5131 := by
  kernel_rfl

theorem pu2_keep_5134 (W : ℕ → Value) : chainV W pcsPU2 5134 = W 5134 := by
  kernel_rfl

theorem pu2_keep_5137 (W : ℕ → Value) : chainV W pcsPU2 5137 = W 5137 := by
  kernel_rfl

theorem pu2_keep_5140 (W : ℕ → Value) : chainV W pcsPU2 5140 = W 5140 := by
  kernel_rfl

theorem pu2_keep_5143 (W : ℕ → Value) : chainV W pcsPU2 5143 = W 5143 := by
  kernel_rfl

theorem pu2_keep_5146 (W : ℕ → Value) : chainV W pcsPU2 5146 = W 5146 := by
  kernel_rfl

theorem pu2_keep_5149 (W : ℕ → Value) : chainV W pcsPU2 5149 = W 5149 := by
  kernel_rfl

theorem pu2_keep_5152 (W : ℕ → Value) : chainV W pcsPU2 5152 = W 5152 := by
  kernel_rfl

theorem pu2_keep_5155 (W : ℕ → Value) : chainV W pcsPU2 5155 = W 5155 := by
  kernel_rfl

theorem pu2_keep_5158 (W : ℕ → Value) : chainV W pcsPU2 5158 = W 5158 := by
  kernel_rfl

theorem pu2_keep_5161 (W : ℕ → Value) : chainV W pcsPU2 5161 = W 5161 := by
  kernel_rfl

theorem pu2_keep_5164 (W : ℕ → Value) : chainV W pcsPU2 5164 = W 5164 := by
  kernel_rfl

theorem pu2_keep_5167 (W : ℕ → Value) : chainV W pcsPU2 5167 = W 5167 := by
  kernel_rfl

theorem pu2_keep_5170 (W : ℕ → Value) : chainV W pcsPU2 5170 = W 5170 := by
  kernel_rfl

theorem pu2_keep_5173 (W : ℕ → Value) : chainV W pcsPU2 5173 = W 5173 := by
  kernel_rfl

theorem pu2_keep_7257 (W : ℕ → Value) : chainV W pcsPU2 7257 = W 7257 := by
  kernel_rfl

theorem pu2_keep_8842 (W : ℕ → Value) : chainV W pcsPU2 8842 = W 8842 := by
  kernel_rfl

theorem pu2_keep_8843 (W : ℕ → Value) : chainV W pcsPU2 8843 = W 8843 := by
  kernel_rfl

theorem pu2_keep_8844 (W : ℕ → Value) : chainV W pcsPU2 8844 = W 8844 := by
  kernel_rfl

theorem pu2_keep_8845 (W : ℕ → Value) : chainV W pcsPU2 8845 = W 8845 := by
  kernel_rfl

theorem pu2_keep_8846 (W : ℕ → Value) : chainV W pcsPU2 8846 = W 8846 := by
  kernel_rfl

theorem pu2_keep_8847 (W : ℕ → Value) : chainV W pcsPU2 8847 = W 8847 := by
  kernel_rfl

theorem pu2_keep_8848 (W : ℕ → Value) : chainV W pcsPU2 8848 = W 8848 := by
  kernel_rfl

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.Assumption PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section


/-- The Bias round's maximum (register 4560): the code's tree over the previous maximum `m` and
the 128 products. -/
@[expose] def maxBA (v : V) (m ib : EReal) : EReal :=
    (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max
      (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max m (bel
      v 0 0 ib 0 0)) (bel v 0 1 ib 0 1)) (bel v 1 0 ib 4 0)) (bel v 1 1 ib 4 1)) (bel v 2 0 ib 8
      0)) (bel v 2 1 ib 8 1)) (bel v 3 0 ib 12 0)) (bel v 3 1 ib 12 1)) (bel v 4 0 ib 16 0)) (bel
      v 4 1 ib 16 1)) (bel v 5 0 ib 20 0)) (bel v 5 1 ib 20 1)) (bel v 6 0 ib 24 0)) (bel v 6 1
      ib 24 1)) (bel v 7 0 ib 28 0)) (bel v 7 1 ib 28 1)) (bel v 8 0 ib 32 0)) (bel v 8 1 ib 32
      1)) (bel v 9 0 ib 36 0)) (bel v 9 1 ib 36 1)) (bel v 10 0 ib 40 0)) (bel v 10 1 ib 40 1))
      (bel v 11 0 ib 44 0)) (bel v 11 1 ib 44 1)) (bel v 12 0 ib 48 0)) (bel v 12 1 ib 48 1))
      (bel v 13 0 ib 52 0)) (bel v 13 1 ib 52 1)) (bel v 14 0 ib 56 0)) (bel v 14 1 ib 56 1))
      (bel v 15 0 ib 60 0)) (bel v 15 1 ib 60 1)) (max (max (max (max (max (max (max (max (max
      (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max
      (max (max (max (max (bel v 0 2 ib 1 0) (bel v 0 3 ib 1 1)) (bel v 1 2 ib 5 0)) (bel v 1 3
      ib 5 1)) (bel v 2 2 ib 9 0)) (bel v 2 3 ib 9 1)) (bel v 3 2 ib 13 0)) (bel v 3 3 ib 13 1))
      (bel v 4 2 ib 17 0)) (bel v 4 3 ib 17 1)) (bel v 5 2 ib 21 0)) (bel v 5 3 ib 21 1)) (bel v
      6 2 ib 25 0)) (bel v 6 3 ib 25 1)) (bel v 7 2 ib 29 0)) (bel v 7 3 ib 29 1)) (bel v 8 2 ib
      33 0)) (bel v 8 3 ib 33 1)) (bel v 9 2 ib 37 0)) (bel v 9 3 ib 37 1)) (bel v 10 2 ib 41 0))
      (bel v 10 3 ib 41 1)) (bel v 11 2 ib 45 0)) (bel v 11 3 ib 45 1)) (bel v 12 2 ib 49 0))
      (bel v 12 3 ib 49 1)) (bel v 13 2 ib 53 0)) (bel v 13 3 ib 53 1)) (bel v 14 2 ib 57 0))
      (bel v 14 3 ib 57 1)) (bel v 15 2 ib 61 0)) (bel v 15 3 ib 61 1))) (max (max (max (max (max
      (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max
      (max (max (max (max (max (max (max (max (bel v 0 4 ib 2 0) (bel v 0 5 ib 2 1)) (bel v 1 4
      ib 6 0)) (bel v 1 5 ib 6 1)) (bel v 2 4 ib 10 0)) (bel v 2 5 ib 10 1)) (bel v 3 4 ib 14 0))
      (bel v 3 5 ib 14 1)) (bel v 4 4 ib 18 0)) (bel v 4 5 ib 18 1)) (bel v 5 4 ib 22 0)) (bel v
      5 5 ib 22 1)) (bel v 6 4 ib 26 0)) (bel v 6 5 ib 26 1)) (bel v 7 4 ib 30 0)) (bel v 7 5 ib
      30 1)) (bel v 8 4 ib 34 0)) (bel v 8 5 ib 34 1)) (bel v 9 4 ib 38 0)) (bel v 9 5 ib 38 1))
      (bel v 10 4 ib 42 0)) (bel v 10 5 ib 42 1)) (bel v 11 4 ib 46 0)) (bel v 11 5 ib 46 1))
      (bel v 12 4 ib 50 0)) (bel v 12 5 ib 50 1)) (bel v 13 4 ib 54 0)) (bel v 13 5 ib 54 1))
      (bel v 14 4 ib 58 0)) (bel v 14 5 ib 58 1)) (bel v 15 4 ib 62 0)) (bel v 15 5 ib 62 1)))
      (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max
      (max (max (max (max (max (max (max (max (max (max (max (max (max (bel v 0 6 ib 3 0) (bel v
      0 7 ib 3 1)) (bel v 1 6 ib 7 0)) (bel v 1 7 ib 7 1)) (bel v 2 6 ib 11 0)) (bel v 2 7 ib 11
      1)) (bel v 3 6 ib 15 0)) (bel v 3 7 ib 15 1)) (bel v 4 6 ib 19 0)) (bel v 4 7 ib 19 1))
      (bel v 5 6 ib 23 0)) (bel v 5 7 ib 23 1)) (bel v 6 6 ib 27 0)) (bel v 6 7 ib 27 1)) (bel v
      7 6 ib 31 0)) (bel v 7 7 ib 31 1)) (bel v 8 6 ib 35 0)) (bel v 8 7 ib 35 1)) (bel v 9 6 ib
      39 0)) (bel v 9 7 ib 39 1)) (bel v 10 6 ib 43 0)) (bel v 10 7 ib 43 1)) (bel v 11 6 ib 47
      0)) (bel v 11 7 ib 47 1)) (bel v 12 6 ib 51 0)) (bel v 12 7 ib 51 1)) (bel v 13 6 ib 55 0))
      (bel v 13 7 ib 55 1)) (bel v 14 6 ib 59 0)) (bel v 14 7 ib 59 1)) (bel v 15 6 ib 63 0))
      (bel v 15 7 ib 63 1)))

theorem ba4560_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 4560 =
    (okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal
      (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32
      0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE
      [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal
      (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32
      0) (maxE [(okVal (.bits 32 0) (maxE [v.m, (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 0 0))) (okVal (.bits 32 0) (widenE (halfV v
      0 1)))) (inB p L g v 7896) (pairV v 0)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 0 0))) (okVal (.bits 32 0) (widenE (halfV v
      0 1)))) (inB p L g v 7896) (pairV v 0)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 1 0))) (okVal (.bits 32 0) (widenE (halfV v
      1 1)))) (inB p L g v 7896) (pairV v 4)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 1 0))) (okVal (.bits 32 0) (widenE (halfV v
      1 1)))) (inB p L g v 7896) (pairV v 4)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 2 0))) (okVal (.bits 32 0) (widenE (halfV v
      2 1)))) (inB p L g v 7896) (pairV v 8)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 2 0))) (okVal (.bits 32 0) (widenE (halfV v
      2 1)))) (inB p L g v 7896) (pairV v 8)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 3 0))) (okVal (.bits 32 0) (widenE (halfV v
      3 1)))) (inB p L g v 7896) (pairV v 12)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 3 0))) (okVal (.bits 32 0) (widenE (halfV v
      3 1)))) (inB p L g v 7896) (pairV v 12)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 4 0))) (okVal (.bits 32 0) (widenE (halfV v
      4 1)))) (inB p L g v 7896) (pairV v 16)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 4 0))) (okVal (.bits 32 0) (widenE (halfV v
      4 1)))) (inB p L g v 7896) (pairV v 16)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 5 0))) (okVal (.bits 32 0) (widenE (halfV v
      5 1)))) (inB p L g v 7896) (pairV v 20)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 5 0))) (okVal (.bits 32 0) (widenE (halfV v
      5 1)))) (inB p L g v 7896) (pairV v 20)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 6 0))) (okVal (.bits 32 0) (widenE (halfV v
      6 1)))) (inB p L g v 7896) (pairV v 24)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 6 0))) (okVal (.bits 32 0) (widenE (halfV v
      6 1)))) (inB p L g v 7896) (pairV v 24)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 7 0))) (okVal (.bits 32 0) (widenE (halfV v
      7 1)))) (inB p L g v 7896) (pairV v 28)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 7 0))) (okVal (.bits 32 0) (widenE (halfV v
      7 1)))) (inB p L g v 7896) (pairV v 28)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 8 0))) (okVal (.bits 32 0) (widenE (halfV v
      8 1)))) (inB p L g v 7896) (pairV v 32)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 8 0))) (okVal (.bits 32 0) (widenE (halfV v
      8 1)))) (inB p L g v 7896) (pairV v 32)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 9 0))) (okVal (.bits 32 0) (widenE (halfV v
      9 1)))) (inB p L g v 7896) (pairV v 36)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 9 0))) (okVal (.bits 32 0) (widenE (halfV v
      9 1)))) (inB p L g v 7896) (pairV v 36)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 10 0))) (okVal (.bits 32 0) (widenE (halfV
      v 10 1)))) (inB p L g v 7896) (pairV v 40)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 10 0))) (okVal (.bits 32 0) (widenE (halfV
      v 10 1)))) (inB p L g v 7896) (pairV v 40)))).2])), (splitValue 64 (okVal (.bits 64 0)
      (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 11 0))) (okVal (.bits 32 0) (widenE
      (halfV v 11 1)))) (inB p L g v 7896) (pairV v 44)))).1, (splitValue 64 (okVal (.bits 64 0)
      (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 11 0))) (okVal (.bits 32 0) (widenE
      (halfV v 11 1)))) (inB p L g v 7896) (pairV v 44)))).2])), (splitValue 64 (okVal (.bits 64
      0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 12 0))) (okVal (.bits 32 0)
      (widenE (halfV v 12 1)))) (inB p L g v 7896) (pairV v 48)))).1, (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 12 0))) (okVal (.bits
      32 0) (widenE (halfV v 12 1)))) (inB p L g v 7896) (pairV v 48)))).2])), (splitValue 64
      (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 13 0))) (okVal
      (.bits 32 0) (widenE (halfV v 13 1)))) (inB p L g v 7896) (pairV v 52)))).1, (splitValue 64
      (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 13 0))) (okVal
      (.bits 32 0) (widenE (halfV v 13 1)))) (inB p L g v 7896) (pairV v 52)))).2])), (splitValue
      64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 14 0)))
      (okVal (.bits 32 0) (widenE (halfV v 14 1)))) (inB p L g v 7896) (pairV v 56)))).1,
      (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v
      14 0))) (okVal (.bits 32 0) (widenE (halfV v 14 1)))) (inB p L g v 7896) (pairV v
      56)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 15 0))) (okVal (.bits 32 0) (widenE (halfV v 15 1)))) (inB p L g v 7896)
      (pairV v 60)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 15 0))) (okVal (.bits 32 0) (widenE (halfV v 15 1)))) (inB p L g v 7896)
      (pairV v 60)))).2])), (okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits
      32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0)
      (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE
      [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal
      (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32
      0) (maxE [(splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE
      (halfV v 0 2))) (okVal (.bits 32 0) (widenE (halfV v 0 3)))) (inB p L g v 7896) (pairV v
      1)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE
      (halfV v 0 2))) (okVal (.bits 32 0) (widenE (halfV v 0 3)))) (inB p L g v 7896) (pairV v
      1)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 1 2))) (okVal (.bits 32 0) (widenE (halfV v 1 3)))) (inB p L g v 7896)
      (pairV v 5)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 1 2))) (okVal (.bits 32 0) (widenE (halfV v 1 3)))) (inB p L g v 7896)
      (pairV v 5)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32
      0) (widenE (halfV v 2 2))) (okVal (.bits 32 0) (widenE (halfV v 2 3)))) (inB p L g v 7896)
      (pairV v 9)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 2 2))) (okVal (.bits 32 0) (widenE (halfV v 2 3)))) (inB p L g v 7896)
      (pairV v 9)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32
      0) (widenE (halfV v 3 2))) (okVal (.bits 32 0) (widenE (halfV v 3 3)))) (inB p L g v 7896)
      (pairV v 13)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 3 2))) (okVal (.bits 32 0) (widenE (halfV v 3 3)))) (inB p L g v 7896)
      (pairV v 13)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32
      0) (widenE (halfV v 4 2))) (okVal (.bits 32 0) (widenE (halfV v 4 3)))) (inB p L g v 7896)
      (pairV v 17)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 4 2))) (okVal (.bits 32 0) (widenE (halfV v 4 3)))) (inB p L g v 7896)
      (pairV v 17)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32
      0) (widenE (halfV v 5 2))) (okVal (.bits 32 0) (widenE (halfV v 5 3)))) (inB p L g v 7896)
      (pairV v 21)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 5 2))) (okVal (.bits 32 0) (widenE (halfV v 5 3)))) (inB p L g v 7896)
      (pairV v 21)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32
      0) (widenE (halfV v 6 2))) (okVal (.bits 32 0) (widenE (halfV v 6 3)))) (inB p L g v 7896)
      (pairV v 25)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 6 2))) (okVal (.bits 32 0) (widenE (halfV v 6 3)))) (inB p L g v 7896)
      (pairV v 25)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32
      0) (widenE (halfV v 7 2))) (okVal (.bits 32 0) (widenE (halfV v 7 3)))) (inB p L g v 7896)
      (pairV v 29)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 7 2))) (okVal (.bits 32 0) (widenE (halfV v 7 3)))) (inB p L g v 7896)
      (pairV v 29)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32
      0) (widenE (halfV v 8 2))) (okVal (.bits 32 0) (widenE (halfV v 8 3)))) (inB p L g v 7896)
      (pairV v 33)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 8 2))) (okVal (.bits 32 0) (widenE (halfV v 8 3)))) (inB p L g v 7896)
      (pairV v 33)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32
      0) (widenE (halfV v 9 2))) (okVal (.bits 32 0) (widenE (halfV v 9 3)))) (inB p L g v 7896)
      (pairV v 37)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 9 2))) (okVal (.bits 32 0) (widenE (halfV v 9 3)))) (inB p L g v 7896)
      (pairV v 37)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32
      0) (widenE (halfV v 10 2))) (okVal (.bits 32 0) (widenE (halfV v 10 3)))) (inB p L g v
      7896) (pairV v 41)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits
      32 0) (widenE (halfV v 10 2))) (okVal (.bits 32 0) (widenE (halfV v 10 3)))) (inB p L g v
      7896) (pairV v 41)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal
      (.bits 32 0) (widenE (halfV v 11 2))) (okVal (.bits 32 0) (widenE (halfV v 11 3)))) (inB p
      L g v 7896) (pairV v 45)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal
      (.bits 32 0) (widenE (halfV v 11 2))) (okVal (.bits 32 0) (widenE (halfV v 11 3)))) (inB p
      L g v 7896) (pairV v 45)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue
      (okVal (.bits 32 0) (widenE (halfV v 12 2))) (okVal (.bits 32 0) (widenE (halfV v 12 3))))
      (inB p L g v 7896) (pairV v 49)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue
      (okVal (.bits 32 0) (widenE (halfV v 12 2))) (okVal (.bits 32 0) (widenE (halfV v 12 3))))
      (inB p L g v 7896) (pairV v 49)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 13 2))) (okVal (.bits 32 0) (widenE (halfV
      v 13 3)))) (inB p L g v 7896) (pairV v 53)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 13 2))) (okVal (.bits 32 0) (widenE (halfV
      v 13 3)))) (inB p L g v 7896) (pairV v 53)))).2])), (splitValue 64 (okVal (.bits 64 0)
      (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 14 2))) (okVal (.bits 32 0) (widenE
      (halfV v 14 3)))) (inB p L g v 7896) (pairV v 57)))).1, (splitValue 64 (okVal (.bits 64 0)
      (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 14 2))) (okVal (.bits 32 0) (widenE
      (halfV v 14 3)))) (inB p L g v 7896) (pairV v 57)))).2])), (splitValue 64 (okVal (.bits 64
      0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 15 2))) (okVal (.bits 32 0)
      (widenE (halfV v 15 3)))) (inB p L g v 7896) (pairV v 61)))).1, (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 15 2))) (okVal (.bits
      32 0) (widenE (halfV v 15 3)))) (inB p L g v 7896) (pairV v 61)))).2]))])), (okVal (.bits
      32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0)
      (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE
      [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal
      (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32
      0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 0 4))) (okVal (.bits 32
      0) (widenE (halfV v 0 5)))) (inB p L g v 7896) (pairV v 2)))).1, (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 0 4))) (okVal (.bits 32
      0) (widenE (halfV v 0 5)))) (inB p L g v 7896) (pairV v 2)))).2])), (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 1 4))) (okVal (.bits 32
      0) (widenE (halfV v 1 5)))) (inB p L g v 7896) (pairV v 6)))).1, (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 1 4))) (okVal (.bits 32
      0) (widenE (halfV v 1 5)))) (inB p L g v 7896) (pairV v 6)))).2])), (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 2 4))) (okVal (.bits 32
      0) (widenE (halfV v 2 5)))) (inB p L g v 7896) (pairV v 10)))).1, (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 2 4))) (okVal (.bits 32
      0) (widenE (halfV v 2 5)))) (inB p L g v 7896) (pairV v 10)))).2])), (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 3 4))) (okVal (.bits 32
      0) (widenE (halfV v 3 5)))) (inB p L g v 7896) (pairV v 14)))).1, (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 3 4))) (okVal (.bits 32
      0) (widenE (halfV v 3 5)))) (inB p L g v 7896) (pairV v 14)))).2])), (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 4 4))) (okVal (.bits 32
      0) (widenE (halfV v 4 5)))) (inB p L g v 7896) (pairV v 18)))).1, (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 4 4))) (okVal (.bits 32
      0) (widenE (halfV v 4 5)))) (inB p L g v 7896) (pairV v 18)))).2])), (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 5 4))) (okVal (.bits 32
      0) (widenE (halfV v 5 5)))) (inB p L g v 7896) (pairV v 22)))).1, (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 5 4))) (okVal (.bits 32
      0) (widenE (halfV v 5 5)))) (inB p L g v 7896) (pairV v 22)))).2])), (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 6 4))) (okVal (.bits 32
      0) (widenE (halfV v 6 5)))) (inB p L g v 7896) (pairV v 26)))).1, (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 6 4))) (okVal (.bits 32
      0) (widenE (halfV v 6 5)))) (inB p L g v 7896) (pairV v 26)))).2])), (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 7 4))) (okVal (.bits 32
      0) (widenE (halfV v 7 5)))) (inB p L g v 7896) (pairV v 30)))).1, (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 7 4))) (okVal (.bits 32
      0) (widenE (halfV v 7 5)))) (inB p L g v 7896) (pairV v 30)))).2])), (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 8 4))) (okVal (.bits 32
      0) (widenE (halfV v 8 5)))) (inB p L g v 7896) (pairV v 34)))).1, (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 8 4))) (okVal (.bits 32
      0) (widenE (halfV v 8 5)))) (inB p L g v 7896) (pairV v 34)))).2])), (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 9 4))) (okVal (.bits 32
      0) (widenE (halfV v 9 5)))) (inB p L g v 7896) (pairV v 38)))).1, (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 9 4))) (okVal (.bits 32
      0) (widenE (halfV v 9 5)))) (inB p L g v 7896) (pairV v 38)))).2])), (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 10 4))) (okVal (.bits
      32 0) (widenE (halfV v 10 5)))) (inB p L g v 7896) (pairV v 42)))).1, (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 10 4))) (okVal (.bits
      32 0) (widenE (halfV v 10 5)))) (inB p L g v 7896) (pairV v 42)))).2])), (splitValue 64
      (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 11 4))) (okVal
      (.bits 32 0) (widenE (halfV v 11 5)))) (inB p L g v 7896) (pairV v 46)))).1, (splitValue 64
      (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 11 4))) (okVal
      (.bits 32 0) (widenE (halfV v 11 5)))) (inB p L g v 7896) (pairV v 46)))).2])), (splitValue
      64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 12 4)))
      (okVal (.bits 32 0) (widenE (halfV v 12 5)))) (inB p L g v 7896) (pairV v 50)))).1,
      (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v
      12 4))) (okVal (.bits 32 0) (widenE (halfV v 12 5)))) (inB p L g v 7896) (pairV v
      50)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 13 4))) (okVal (.bits 32 0) (widenE (halfV v 13 5)))) (inB p L g v 7896)
      (pairV v 54)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 13 4))) (okVal (.bits 32 0) (widenE (halfV v 13 5)))) (inB p L g v 7896)
      (pairV v 54)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32
      0) (widenE (halfV v 14 4))) (okVal (.bits 32 0) (widenE (halfV v 14 5)))) (inB p L g v
      7896) (pairV v 58)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits
      32 0) (widenE (halfV v 14 4))) (okVal (.bits 32 0) (widenE (halfV v 14 5)))) (inB p L g v
      7896) (pairV v 58)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal
      (.bits 32 0) (widenE (halfV v 15 4))) (okVal (.bits 32 0) (widenE (halfV v 15 5)))) (inB p
      L g v 7896) (pairV v 62)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal
      (.bits 32 0) (widenE (halfV v 15 4))) (okVal (.bits 32 0) (widenE (halfV v 15 5)))) (inB p
      L g v 7896) (pairV v 62)))).2])), (okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE
      [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal
      (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32
      0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE
      [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal
      (.bits 32 0) (maxE [(splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32
      0) (widenE (halfV v 0 6))) (okVal (.bits 32 0) (widenE (halfV v 0 7)))) (inB p L g v 7896)
      (pairV v 3)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 0 6))) (okVal (.bits 32 0) (widenE (halfV v 0 7)))) (inB p L g v 7896)
      (pairV v 3)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32
      0) (widenE (halfV v 1 6))) (okVal (.bits 32 0) (widenE (halfV v 1 7)))) (inB p L g v 7896)
      (pairV v 7)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 1 6))) (okVal (.bits 32 0) (widenE (halfV v 1 7)))) (inB p L g v 7896)
      (pairV v 7)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32
      0) (widenE (halfV v 2 6))) (okVal (.bits 32 0) (widenE (halfV v 2 7)))) (inB p L g v 7896)
      (pairV v 11)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 2 6))) (okVal (.bits 32 0) (widenE (halfV v 2 7)))) (inB p L g v 7896)
      (pairV v 11)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32
      0) (widenE (halfV v 3 6))) (okVal (.bits 32 0) (widenE (halfV v 3 7)))) (inB p L g v 7896)
      (pairV v 15)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 3 6))) (okVal (.bits 32 0) (widenE (halfV v 3 7)))) (inB p L g v 7896)
      (pairV v 15)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32
      0) (widenE (halfV v 4 6))) (okVal (.bits 32 0) (widenE (halfV v 4 7)))) (inB p L g v 7896)
      (pairV v 19)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 4 6))) (okVal (.bits 32 0) (widenE (halfV v 4 7)))) (inB p L g v 7896)
      (pairV v 19)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32
      0) (widenE (halfV v 5 6))) (okVal (.bits 32 0) (widenE (halfV v 5 7)))) (inB p L g v 7896)
      (pairV v 23)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 5 6))) (okVal (.bits 32 0) (widenE (halfV v 5 7)))) (inB p L g v 7896)
      (pairV v 23)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32
      0) (widenE (halfV v 6 6))) (okVal (.bits 32 0) (widenE (halfV v 6 7)))) (inB p L g v 7896)
      (pairV v 27)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 6 6))) (okVal (.bits 32 0) (widenE (halfV v 6 7)))) (inB p L g v 7896)
      (pairV v 27)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32
      0) (widenE (halfV v 7 6))) (okVal (.bits 32 0) (widenE (halfV v 7 7)))) (inB p L g v 7896)
      (pairV v 31)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 7 6))) (okVal (.bits 32 0) (widenE (halfV v 7 7)))) (inB p L g v 7896)
      (pairV v 31)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32
      0) (widenE (halfV v 8 6))) (okVal (.bits 32 0) (widenE (halfV v 8 7)))) (inB p L g v 7896)
      (pairV v 35)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 8 6))) (okVal (.bits 32 0) (widenE (halfV v 8 7)))) (inB p L g v 7896)
      (pairV v 35)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32
      0) (widenE (halfV v 9 6))) (okVal (.bits 32 0) (widenE (halfV v 9 7)))) (inB p L g v 7896)
      (pairV v 39)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0)
      (widenE (halfV v 9 6))) (okVal (.bits 32 0) (widenE (halfV v 9 7)))) (inB p L g v 7896)
      (pairV v 39)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32
      0) (widenE (halfV v 10 6))) (okVal (.bits 32 0) (widenE (halfV v 10 7)))) (inB p L g v
      7896) (pairV v 43)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits
      32 0) (widenE (halfV v 10 6))) (okVal (.bits 32 0) (widenE (halfV v 10 7)))) (inB p L g v
      7896) (pairV v 43)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal
      (.bits 32 0) (widenE (halfV v 11 6))) (okVal (.bits 32 0) (widenE (halfV v 11 7)))) (inB p
      L g v 7896) (pairV v 47)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue (okVal
      (.bits 32 0) (widenE (halfV v 11 6))) (okVal (.bits 32 0) (widenE (halfV v 11 7)))) (inB p
      L g v 7896) (pairV v 47)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue
      (okVal (.bits 32 0) (widenE (halfV v 12 6))) (okVal (.bits 32 0) (widenE (halfV v 12 7))))
      (inB p L g v 7896) (pairV v 51)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E (joinValue
      (okVal (.bits 32 0) (widenE (halfV v 12 6))) (okVal (.bits 32 0) (widenE (halfV v 12 7))))
      (inB p L g v 7896) (pairV v 51)))).2])), (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 13 6))) (okVal (.bits 32 0) (widenE (halfV
      v 13 7)))) (inB p L g v 7896) (pairV v 55)))).1, (splitValue 64 (okVal (.bits 64 0) (fma2E
      (joinValue (okVal (.bits 32 0) (widenE (halfV v 13 6))) (okVal (.bits 32 0) (widenE (halfV
      v 13 7)))) (inB p L g v 7896) (pairV v 55)))).2])), (splitValue 64 (okVal (.bits 64 0)
      (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 14 6))) (okVal (.bits 32 0) (widenE
      (halfV v 14 7)))) (inB p L g v 7896) (pairV v 59)))).1, (splitValue 64 (okVal (.bits 64 0)
      (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 14 6))) (okVal (.bits 32 0) (widenE
      (halfV v 14 7)))) (inB p L g v 7896) (pairV v 59)))).2])), (splitValue 64 (okVal (.bits 64
      0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 15 6))) (okVal (.bits 32 0)
      (widenE (halfV v 15 7)))) (inB p L g v 7896) (pairV v 63)))).1, (splitValue 64 (okVal
      (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 15 6))) (okVal (.bits
      32 0) (widenE (halfV v 15 7)))) (inB p L g v 7896) (pairV v 63)))).2]))])) := by
  kernel_rfl

theorem ba4560 (p : Params) (L : Launch) (g : Nat) (v : V) {m : EReal} {ibr : ℝ}
    (hm : v.m = erealValue .f32 m)
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) : vBA p L g v 4560 = erealValue .f32 (maxBA v m ibr) := by
  rw [ba4560_raw, hm]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0, split_pair, maxE_ee2, maxE_ee3]
  rfl

/-- The guarded maximum `%r4561`: the maximum, or `0` when it is `-∞`. -/
@[expose] def g4561 (x : Value) : Value :=
  if okPred (setpE (.unord .ne) x (.bits 32 (BitVec.ofNat 64 4286578688))) then x
  else .bits 32 (BitVec.ofNat 64 0)

/-- The scaled difference `%r4563 = σ · (m - guarded max)`. -/
@[expose] def x4563 (m x sc : Value) : Value :=
  okVal (.bits 32 0) (mulE sc (okVal (.bits 32 0) (subE m (g4561 x))))

/-- The lazy-rescale keep test `%p636`. -/
@[expose] def keepB (m x sc : Value) : Bool :=
  okPred (setpE (.ord .ge) (x4563 m x sc) (.bits 32 (BitVec.ofNat 64 3238002688)))

theorem ba7256_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 7256 = if keepB v.m (vBA p L g v 4560) (inB p L g v 7132) then v.m
      else vBA p L g v 4560 := by
  kernel_rfl

theorem ba1362_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 1362 = if keepB v.m (vBA p L g v 4560) (inB p L g v 7132)
      then .bits 32 (BitVec.ofNat 64 1065353216)
      else okVal (.bits 32 0) (ex2E true (x4563 v.m (vBA p L g v 4560) (inB p L g v 7132))) := by
  kernel_rfl

theorem bev_ne_top (v : V) (c h : Nat) : bev v c h ≠ ⊤ := ev_ne_top _ _


theorem maxBA_ne_top (v : V) {m : EReal} (hm : m ≠ ⊤) {ib : ℝ} (hib : 0 < ib) :
    maxBA v m ib ≠ ⊤ := by
  simp only [maxBA, ne_eq, max_eq_top, not_or, hm, bel_ne_top v _ _ hib, not_false_eq_true,
    and_self]

theorem le_maxBA (v : V) (m : EReal) (ib : EReal) : m ≤ maxBA v m ib := by
  simp only [maxBA, le_max_iff, le_refl, true_or]


theorem read_g4561 {M : EReal} (hM : M ≠ ⊤) :
    readEReal .f32 (g4561 (erealValue .f32 M)) = some (.ok ((gBA M : ℝ) : EReal)) := by
  unfold g4561 gBA
  rw [setpE_ne_ninf']
  by_cases hb : M = ⊥
  · simp only [hb, ne_eq, not_true_eq_false, decide_false, okPred, Bool.false_eq_true,
      ↓reduceIte, readEReal_b0B]
  · simp only [ne_eq, hb, not_false_eq_true, decide_true, okPred, ↓reduceIte, readEReal_ereal]
    rw [EReal.coe_toReal hM hb]

/-- **The Bias round's maximum, keep test and factor** (the end of stretch `BA`): with the
previous maximum `m` (finite or `-∞`), the inverse scale pair `ibr > 0` and the scale `σ > 0`,
`M` the round's maximum (`maxBA`), `X = σ (m - G)` with `G` the guarded maximum, the keep test is
`-8 ≤ X`, the new maximum `%r6196` is `m` on keep and `M` otherwise, and the factor `%r1362` is
the bits of one on keep and `ex2 X` otherwise. -/
theorem ba_closed (p : Params) (L : Launch) (g : Nat) (v : V) {m : EReal} {ibr σ : ℝ}
    (hm : v.m = erealValue .f32 m) (hmt : m ≠ ⊤)
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (hib0 : 0 < ibr) (hσ : readEReal .f32 (inB p L g v 7132) = some (.ok (σ : EReal)))
    (hσ0 : 0 < σ) :
    let M := maxBA v m ibr
    let X : EReal := (σ : EReal) * (m + -((gBA M : ℝ) : EReal))
    vBA p L g v 4560 = erealValue .f32 M ∧
    vBA p L g v 7256 =
      (if ((-8 : ℝ) : EReal) ≤ X then erealValue .f32 m else erealValue .f32 M) ∧
    vBA p L g v 1362 = (if ((-8 : ℝ) : EReal) ≤ X then .bits 32 (BitVec.ofNat 64 1065353216)
      else okVal (.bits 32 0) (ex2E true (erealValue .f32 X))) := by
  intro M X
  have h4560 := ba4560 p L g v hm hib hib0.ne'
  have hMt := maxBA_ne_top v hmt hib0
  have hx : x4563 v.m (vBA p L g v 4560) (inB p L g v 7132) = erealValue .f32 X := by
    rw [h4560, hm]
    unfold x4563
    rw [subE_er (readEReal_ereal m) (read_g4561 hMt), okVal_ok,
      mulE_er hσ0.ne' hσ (readEReal_ereal _), okVal_ok]
  have hk : keepB v.m (vBA p L g v 4560) (inB p L g v 7132) =
      decide (((-8 : ℝ) : EReal) ≤ X) := by
    unfold keepB
    rw [hx, setpE_ge_m8']
    rfl
  refine ⟨h4560, ?_, ?_⟩
  · rw [ba7256_raw, hk, h4560, hm]
    by_cases h : ((-8 : ℝ) : EReal) ≤ X
    · simp only [h, decide_true, ↓reduceIte]
    · simp only [h, decide_false, ↓reduceIte, Bool.false_eq_true]; rfl
  · rw [ba1362_raw, hk, hx]
    by_cases h : ((-8 : ℝ) : EReal) ≤ X <;>
      simp only [h, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]

/-- The factor `ex2 X` of a non-kept round: `2 ^ (σ (m - G))` for a finite previous maximum,
`0` after an all-masked prefix (`m = -∞`). -/
theorem ex2_factor {m : EReal} {σ G : ℝ} (hσ0 : 0 < σ) (hmt : m ≠ ⊤) :
    okVal (.bits 32 0) (ex2E true (erealValue .f32 ((σ : EReal) * (m + -((G : ℝ) : EReal))))) =
      if m = ⊥ then .float .f32 0 else .float .f32 (Real.rpow 2 (σ * (m.toReal - G))) := by
  induction m using EReal.rec with
  | bot =>
    rw [EReal.bot_add, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hσ0), ex2E_ninfB]
    simp
  | coe r =>
    rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_mul, ex2E_coe]
    simp [EReal.coe_ne_bot, sub_eq_add_neg]
  | top => exact absurd rfl hmt


theorem split_join_ef {z : EReal} (hz : z ≠ ⊤) (x : ℝ) :
    splitValue 64 (joinValue (erealValue .f32 z) (.float .f32 x)) =
      (erealValue .f32 z, .float .f32 x) := by
  rcases erealValue_cases hz with h | ⟨y, h⟩ <;> rw [h] <;> rfl


theorem ba4565_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 4565 = if keepB v.m (vBA p L g v 4560) (inB p L g v 7132) then v.m
      else g4561 (vBA p L g v 4560) := by
  kernel_rfl

theorem mulE_rr {va vb : Value} {x y : ℝ} (ha : readEReal .f32 va = some (.ok (x : EReal)))
    (hb : readEReal .f32 vb = some (.ok (y : EReal))) :
    mulE va vb = .ok (.float .f32 (x * y)) := by
  unfold mulE
  simp [idealMul, ha, hb, bindRead, mulEReal, EReal.coe_ne_top, EReal.coe_ne_bot,
    ← EReal.coe_mul, erealValue, pure, Except.pure]

/-- **The exponent offset of a Bias round** (`%r4572 = -s · m'`): `m'` is the previous maximum
on keep (finite: the keep test fails at `-∞`) and the guarded maximum otherwise. -/
theorem ba_a (p : Params) (L : Launch) (g : Nat) (v : V) {m : EReal} {ibr σ : ℝ}
    (hm : v.m = erealValue .f32 m) (hmt : m ≠ ⊤)
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (hib0 : 0 < ibr) (hσ : readEReal .f32 (inB p L g v 7132) = some (.ok (σ : EReal)))
    (hσ0 : 0 < σ) :
    let M := maxBA v m ibr
    let X : EReal := (σ : EReal) * (m + -((gBA M : ℝ) : EReal))
    mulE (inBB p L g v 4565) (inBB p L g v 1230) =
      .ok (.float .f32 ((if ((-8 : ℝ) : EReal) ≤ X then m.toReal else gBA M) *
        ((-Softmax.scl p : ℚ) : ℝ))) := by
  intro M X
  have h4560 := ba4560 p L g v hm hib hib0.ne'
  have hMt := maxBA_ne_top v hmt hib0
  have hx : x4563 v.m (vBA p L g v 4560) (inB p L g v 7132) = erealValue .f32 X := by
    rw [h4560, hm]
    unfold x4563
    rw [subE_er (readEReal_ereal m) (read_g4561 hMt), okVal_ok,
      mulE_er hσ0.ne' hσ (readEReal_ereal _), okVal_ok]
  have hk : keepB v.m (vBA p L g v 4560) (inB p L g v 7132) =
      decide (((-8 : ℝ) : EReal) ≤ X) := by
    unfold keepB
    rw [hx, setpE_ge_m8']
    rfl
  have h1230 : inBB p L g v 1230 = .float .f32 ((-Softmax.scl p : ℚ) : ℝ) := by
    simp [inBB, Softmax.negS]
  rw [inBB_of (r := 4565) (by decide) (by decide), ba4565_raw, hk, h1230]
  have hr : readEReal .f32 (.float .f32 ((-Softmax.scl p : ℚ) : ℝ)) =
      some (.ok (((-Softmax.scl p : ℚ) : ℝ) : EReal)) := rfl
  by_cases h : ((-8 : ℝ) : EReal) ≤ X
  · simp only [h, decide_true, ↓reduceIte]
    have hmb : m ≠ ⊥ := by
      rintro rfl
      have : X = ⊥ := by
        change (σ : EReal) * (⊥ + _) = ⊥
        rw [EReal.bot_add, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hσ0)]
      rw [this] at h
      exact absurd h (by simp)
    rw [hm]
    refine mulE_rr ?_ hr
    rw [readEReal_ereal, EReal.coe_toReal hmt hmb]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [h4560]
    exact mulE_rr (read_g4561 hMt) hr


set_option maxRecDepth 100000 in
theorem hC_5048 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 5048 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9573)).2 (splitValue
      64 (W 9573)).1)) (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9574)).2 (splitValue 64 (W
      9574)).1)))).1 := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hA_9573 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9573 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1363))) (okVal (.bits 32 0) (ex2E true (W
      1364)))) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hA_9574 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9574 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1365))) (okVal (.bits 32 0) (ex2E true (W
      1366)))) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hB_1363 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1363 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8317) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hB_1364 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1364 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8317) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hB_1365 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1365 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8319) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hB_1366 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1366 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8319) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_5049 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 5049 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9573)).2 (splitValue
      64 (W 9573)).1)) (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9574)).2 (splitValue 64 (W
      9574)).1)))).2 := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_5050 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 5050 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9575)).2 (splitValue
      64 (W 9575)).1)) (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9576)).2 (splitValue 64 (W
      9576)).1)))).1 := by
  kernel_rfl


set_option maxRecDepth 100000 in
theorem hU3_4827 (W : Nat → Value) :
    chainV W pcsBU3 4827 =
    (W 4827) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4828 (W : Nat → Value) :
    chainV W pcsBU3 4828 =
    (W 4828) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4831 (W : Nat → Value) :
    chainV W pcsBU3 4831 =
    (W 4831) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4832 (W : Nat → Value) :
    chainV W pcsBU3 4832 =
    (W 4832) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4835 (W : Nat → Value) :
    chainV W pcsBU3 4835 =
    (W 4835) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4836 (W : Nat → Value) :
    chainV W pcsBU3 4836 =
    (W 4836) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4839 (W : Nat → Value) :
    chainV W pcsBU3 4839 =
    (W 4839) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4840 (W : Nat → Value) :
    chainV W pcsBU3 4840 =
    (W 4840) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4843 (W : Nat → Value) :
    chainV W pcsBU3 4843 =
    (W 4843) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4844 (W : Nat → Value) :
    chainV W pcsBU3 4844 =
    (W 4844) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4847 (W : Nat → Value) :
    chainV W pcsBU3 4847 =
    (W 4847) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4848 (W : Nat → Value) :
    chainV W pcsBU3 4848 =
    (W 4848) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4851 (W : Nat → Value) :
    chainV W pcsBU3 4851 =
    (W 4851) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4852 (W : Nat → Value) :
    chainV W pcsBU3 4852 =
    (W 4852) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4855 (W : Nat → Value) :
    chainV W pcsBU3 4855 =
    (W 4855) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4856 (W : Nat → Value) :
    chainV W pcsBU3 4856 =
    (W 4856) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4859 (W : Nat → Value) :
    chainV W pcsBU3 4859 =
    (W 4859) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4860 (W : Nat → Value) :
    chainV W pcsBU3 4860 =
    (W 4860) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4863 (W : Nat → Value) :
    chainV W pcsBU3 4863 =
    (W 4863) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4864 (W : Nat → Value) :
    chainV W pcsBU3 4864 =
    (W 4864) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4867 (W : Nat → Value) :
    chainV W pcsBU3 4867 =
    (W 4867) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4868 (W : Nat → Value) :
    chainV W pcsBU3 4868 =
    (W 4868) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4871 (W : Nat → Value) :
    chainV W pcsBU3 4871 =
    (W 4871) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4872 (W : Nat → Value) :
    chainV W pcsBU3 4872 =
    (W 4872) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4875 (W : Nat → Value) :
    chainV W pcsBU3 4875 =
    (W 4875) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4876 (W : Nat → Value) :
    chainV W pcsBU3 4876 =
    (W 4876) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4879 (W : Nat → Value) :
    chainV W pcsBU3 4879 =
    (W 4879) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4880 (W : Nat → Value) :
    chainV W pcsBU3 4880 =
    (W 4880) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4883 (W : Nat → Value) :
    chainV W pcsBU3 4883 =
    (W 4883) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4884 (W : Nat → Value) :
    chainV W pcsBU3 4884 =
    (W 4884) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4887 (W : Nat → Value) :
    chainV W pcsBU3 4887 =
    (W 4887) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4888 (W : Nat → Value) :
    chainV W pcsBU3 4888 =
    (W 4888) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_4905 (W : Nat → Value) :
    chainV W pcsBU3 4905 =
    (W 4905) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_7252 (W : Nat → Value) :
    chainV W pcsBU3 7252 =
    (W 7252) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9541 (W : Nat → Value) :
    chainV W pcsBU3 9541 =
    (W 9541) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9542 (W : Nat → Value) :
    chainV W pcsBU3 9542 =
    (W 9542) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9543 (W : Nat → Value) :
    chainV W pcsBU3 9543 =
    (W 9543) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9544 (W : Nat → Value) :
    chainV W pcsBU3 9544 =
    (W 9544) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9545 (W : Nat → Value) :
    chainV W pcsBU3 9545 =
    (W 9545) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9546 (W : Nat → Value) :
    chainV W pcsBU3 9546 =
    (W 9546) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9547 (W : Nat → Value) :
    chainV W pcsBU3 9547 =
    (W 9547) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9548 (W : Nat → Value) :
    chainV W pcsBU3 9548 =
    (W 9548) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9549 (W : Nat → Value) :
    chainV W pcsBU3 9549 =
    (W 9549) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9550 (W : Nat → Value) :
    chainV W pcsBU3 9550 =
    (W 9550) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9551 (W : Nat → Value) :
    chainV W pcsBU3 9551 =
    (W 9551) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9552 (W : Nat → Value) :
    chainV W pcsBU3 9552 =
    (W 9552) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9553 (W : Nat → Value) :
    chainV W pcsBU3 9553 =
    (W 9553) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9554 (W : Nat → Value) :
    chainV W pcsBU3 9554 =
    (W 9554) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9555 (W : Nat → Value) :
    chainV W pcsBU3 9555 =
    (W 9555) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9573 (W : Nat → Value) :
    chainV W pcsBU3 9573 =
    (W 9573) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9574 (W : Nat → Value) :
    chainV W pcsBU3 9574 =
    (W 9574) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9575 (W : Nat → Value) :
    chainV W pcsBU3 9575 =
    (W 9575) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9576 (W : Nat → Value) :
    chainV W pcsBU3 9576 =
    (W 9576) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9577 (W : Nat → Value) :
    chainV W pcsBU3 9577 =
    (W 9577) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9578 (W : Nat → Value) :
    chainV W pcsBU3 9578 =
    (W 9578) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9579 (W : Nat → Value) :
    chainV W pcsBU3 9579 =
    (W 9579) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9580 (W : Nat → Value) :
    chainV W pcsBU3 9580 =
    (W 9580) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9581 (W : Nat → Value) :
    chainV W pcsBU3 9581 =
    (W 9581) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9582 (W : Nat → Value) :
    chainV W pcsBU3 9582 =
    (W 9582) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9583 (W : Nat → Value) :
    chainV W pcsBU3 9583 =
    (W 9583) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9584 (W : Nat → Value) :
    chainV W pcsBU3 9584 =
    (W 9584) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9585 (W : Nat → Value) :
    chainV W pcsBU3 9585 =
    (W 9585) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9586 (W : Nat → Value) :
    chainV W pcsBU3 9586 =
    (W 9586) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9587 (W : Nat → Value) :
    chainV W pcsBU3 9587 =
    (W 9587) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9588 (W : Nat → Value) :
    chainV W pcsBU3 9588 =
    (W 9588) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9589 (W : Nat → Value) :
    chainV W pcsBU3 9589 =
    (W 9589) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9590 (W : Nat → Value) :
    chainV W pcsBU3 9590 =
    (W 9590) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9591 (W : Nat → Value) :
    chainV W pcsBU3 9591 =
    (W 9591) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9592 (W : Nat → Value) :
    chainV W pcsBU3 9592 =
    (W 9592) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9593 (W : Nat → Value) :
    chainV W pcsBU3 9593 =
    (W 9593) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9594 (W : Nat → Value) :
    chainV W pcsBU3 9594 =
    (W 9594) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9595 (W : Nat → Value) :
    chainV W pcsBU3 9595 =
    (W 9595) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9596 (W : Nat → Value) :
    chainV W pcsBU3 9596 =
    (W 9596) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9597 (W : Nat → Value) :
    chainV W pcsBU3 9597 =
    (W 9597) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9598 (W : Nat → Value) :
    chainV W pcsBU3 9598 =
    (W 9598) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9599 (W : Nat → Value) :
    chainV W pcsBU3 9599 =
    (W 9599) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9600 (W : Nat → Value) :
    chainV W pcsBU3 9600 =
    (W 9600) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9601 (W : Nat → Value) :
    chainV W pcsBU3 9601 =
    (W 9601) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9602 (W : Nat → Value) :
    chainV W pcsBU3 9602 =
    (W 9602) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9603 (W : Nat → Value) :
    chainV W pcsBU3 9603 =
    (W 9603) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_9604 (W : Nat → Value) :
    chainV W pcsBU3 9604 =
    (W 9604) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4827 (W : Nat → Value) :
    chainV W pcsBU2 4827 =
    (W 4827) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4828 (W : Nat → Value) :
    chainV W pcsBU2 4828 =
    (W 4828) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4831 (W : Nat → Value) :
    chainV W pcsBU2 4831 =
    (W 4831) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4832 (W : Nat → Value) :
    chainV W pcsBU2 4832 =
    (W 4832) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4835 (W : Nat → Value) :
    chainV W pcsBU2 4835 =
    (W 4835) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4836 (W : Nat → Value) :
    chainV W pcsBU2 4836 =
    (W 4836) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4839 (W : Nat → Value) :
    chainV W pcsBU2 4839 =
    (W 4839) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4840 (W : Nat → Value) :
    chainV W pcsBU2 4840 =
    (W 4840) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4843 (W : Nat → Value) :
    chainV W pcsBU2 4843 =
    (W 4843) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4844 (W : Nat → Value) :
    chainV W pcsBU2 4844 =
    (W 4844) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4847 (W : Nat → Value) :
    chainV W pcsBU2 4847 =
    (W 4847) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4848 (W : Nat → Value) :
    chainV W pcsBU2 4848 =
    (W 4848) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4851 (W : Nat → Value) :
    chainV W pcsBU2 4851 =
    (W 4851) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4852 (W : Nat → Value) :
    chainV W pcsBU2 4852 =
    (W 4852) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4855 (W : Nat → Value) :
    chainV W pcsBU2 4855 =
    (W 4855) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4856 (W : Nat → Value) :
    chainV W pcsBU2 4856 =
    (W 4856) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4859 (W : Nat → Value) :
    chainV W pcsBU2 4859 =
    (W 4859) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4860 (W : Nat → Value) :
    chainV W pcsBU2 4860 =
    (W 4860) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4863 (W : Nat → Value) :
    chainV W pcsBU2 4863 =
    (W 4863) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4864 (W : Nat → Value) :
    chainV W pcsBU2 4864 =
    (W 4864) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4867 (W : Nat → Value) :
    chainV W pcsBU2 4867 =
    (W 4867) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4868 (W : Nat → Value) :
    chainV W pcsBU2 4868 =
    (W 4868) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4871 (W : Nat → Value) :
    chainV W pcsBU2 4871 =
    (W 4871) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4872 (W : Nat → Value) :
    chainV W pcsBU2 4872 =
    (W 4872) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4875 (W : Nat → Value) :
    chainV W pcsBU2 4875 =
    (W 4875) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4876 (W : Nat → Value) :
    chainV W pcsBU2 4876 =
    (W 4876) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4879 (W : Nat → Value) :
    chainV W pcsBU2 4879 =
    (W 4879) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4880 (W : Nat → Value) :
    chainV W pcsBU2 4880 =
    (W 4880) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4883 (W : Nat → Value) :
    chainV W pcsBU2 4883 =
    (W 4883) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4884 (W : Nat → Value) :
    chainV W pcsBU2 4884 =
    (W 4884) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4887 (W : Nat → Value) :
    chainV W pcsBU2 4887 =
    (W 4887) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4888 (W : Nat → Value) :
    chainV W pcsBU2 4888 =
    (W 4888) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_4905 (W : Nat → Value) :
    chainV W pcsBU2 4905 =
    (W 4905) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_7252 (W : Nat → Value) :
    chainV W pcsBU2 7252 =
    (W 7252) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9541 (W : Nat → Value) :
    chainV W pcsBU2 9541 =
    (W 9541) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9542 (W : Nat → Value) :
    chainV W pcsBU2 9542 =
    (W 9542) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9543 (W : Nat → Value) :
    chainV W pcsBU2 9543 =
    (W 9543) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9544 (W : Nat → Value) :
    chainV W pcsBU2 9544 =
    (W 9544) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9545 (W : Nat → Value) :
    chainV W pcsBU2 9545 =
    (W 9545) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9546 (W : Nat → Value) :
    chainV W pcsBU2 9546 =
    (W 9546) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9547 (W : Nat → Value) :
    chainV W pcsBU2 9547 =
    (W 9547) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9548 (W : Nat → Value) :
    chainV W pcsBU2 9548 =
    (W 9548) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9549 (W : Nat → Value) :
    chainV W pcsBU2 9549 =
    (W 9549) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9550 (W : Nat → Value) :
    chainV W pcsBU2 9550 =
    (W 9550) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9551 (W : Nat → Value) :
    chainV W pcsBU2 9551 =
    (W 9551) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9552 (W : Nat → Value) :
    chainV W pcsBU2 9552 =
    (W 9552) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9553 (W : Nat → Value) :
    chainV W pcsBU2 9553 =
    (W 9553) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9554 (W : Nat → Value) :
    chainV W pcsBU2 9554 =
    (W 9554) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9555 (W : Nat → Value) :
    chainV W pcsBU2 9555 =
    (W 9555) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9573 (W : Nat → Value) :
    chainV W pcsBU2 9573 =
    (W 9573) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9574 (W : Nat → Value) :
    chainV W pcsBU2 9574 =
    (W 9574) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9575 (W : Nat → Value) :
    chainV W pcsBU2 9575 =
    (W 9575) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9576 (W : Nat → Value) :
    chainV W pcsBU2 9576 =
    (W 9576) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9577 (W : Nat → Value) :
    chainV W pcsBU2 9577 =
    (W 9577) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9578 (W : Nat → Value) :
    chainV W pcsBU2 9578 =
    (W 9578) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9579 (W : Nat → Value) :
    chainV W pcsBU2 9579 =
    (W 9579) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9580 (W : Nat → Value) :
    chainV W pcsBU2 9580 =
    (W 9580) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9581 (W : Nat → Value) :
    chainV W pcsBU2 9581 =
    (W 9581) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9582 (W : Nat → Value) :
    chainV W pcsBU2 9582 =
    (W 9582) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9583 (W : Nat → Value) :
    chainV W pcsBU2 9583 =
    (W 9583) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9584 (W : Nat → Value) :
    chainV W pcsBU2 9584 =
    (W 9584) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9585 (W : Nat → Value) :
    chainV W pcsBU2 9585 =
    (W 9585) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9586 (W : Nat → Value) :
    chainV W pcsBU2 9586 =
    (W 9586) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9587 (W : Nat → Value) :
    chainV W pcsBU2 9587 =
    (W 9587) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9588 (W : Nat → Value) :
    chainV W pcsBU2 9588 =
    (W 9588) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9589 (W : Nat → Value) :
    chainV W pcsBU2 9589 =
    (W 9589) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9590 (W : Nat → Value) :
    chainV W pcsBU2 9590 =
    (W 9590) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9591 (W : Nat → Value) :
    chainV W pcsBU2 9591 =
    (W 9591) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9592 (W : Nat → Value) :
    chainV W pcsBU2 9592 =
    (W 9592) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9593 (W : Nat → Value) :
    chainV W pcsBU2 9593 =
    (W 9593) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9594 (W : Nat → Value) :
    chainV W pcsBU2 9594 =
    (W 9594) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9595 (W : Nat → Value) :
    chainV W pcsBU2 9595 =
    (W 9595) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9596 (W : Nat → Value) :
    chainV W pcsBU2 9596 =
    (W 9596) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9597 (W : Nat → Value) :
    chainV W pcsBU2 9597 =
    (W 9597) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9598 (W : Nat → Value) :
    chainV W pcsBU2 9598 =
    (W 9598) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9599 (W : Nat → Value) :
    chainV W pcsBU2 9599 =
    (W 9599) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9600 (W : Nat → Value) :
    chainV W pcsBU2 9600 =
    (W 9600) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9601 (W : Nat → Value) :
    chainV W pcsBU2 9601 =
    (W 9601) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9602 (W : Nat → Value) :
    chainV W pcsBU2 9602 =
    (W 9602) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9603 (W : Nat → Value) :
    chainV W pcsBU2 9603 =
    (W 9603) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_9604 (W : Nat → Value) :
    chainV W pcsBU2 9604 =
    (W 9604) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4827 (W : Nat → Value) :
    chainV W pcsBU1 4827 =
    (W 4827) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4828 (W : Nat → Value) :
    chainV W pcsBU1 4828 =
    (W 4828) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4831 (W : Nat → Value) :
    chainV W pcsBU1 4831 =
    (W 4831) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4832 (W : Nat → Value) :
    chainV W pcsBU1 4832 =
    (W 4832) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4835 (W : Nat → Value) :
    chainV W pcsBU1 4835 =
    (W 4835) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4836 (W : Nat → Value) :
    chainV W pcsBU1 4836 =
    (W 4836) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4839 (W : Nat → Value) :
    chainV W pcsBU1 4839 =
    (W 4839) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4840 (W : Nat → Value) :
    chainV W pcsBU1 4840 =
    (W 4840) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4843 (W : Nat → Value) :
    chainV W pcsBU1 4843 =
    (W 4843) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4844 (W : Nat → Value) :
    chainV W pcsBU1 4844 =
    (W 4844) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4847 (W : Nat → Value) :
    chainV W pcsBU1 4847 =
    (W 4847) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4848 (W : Nat → Value) :
    chainV W pcsBU1 4848 =
    (W 4848) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4851 (W : Nat → Value) :
    chainV W pcsBU1 4851 =
    (W 4851) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4852 (W : Nat → Value) :
    chainV W pcsBU1 4852 =
    (W 4852) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4855 (W : Nat → Value) :
    chainV W pcsBU1 4855 =
    (W 4855) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4856 (W : Nat → Value) :
    chainV W pcsBU1 4856 =
    (W 4856) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4859 (W : Nat → Value) :
    chainV W pcsBU1 4859 =
    (W 4859) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4860 (W : Nat → Value) :
    chainV W pcsBU1 4860 =
    (W 4860) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4863 (W : Nat → Value) :
    chainV W pcsBU1 4863 =
    (W 4863) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4864 (W : Nat → Value) :
    chainV W pcsBU1 4864 =
    (W 4864) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4867 (W : Nat → Value) :
    chainV W pcsBU1 4867 =
    (W 4867) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4868 (W : Nat → Value) :
    chainV W pcsBU1 4868 =
    (W 4868) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4871 (W : Nat → Value) :
    chainV W pcsBU1 4871 =
    (W 4871) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4872 (W : Nat → Value) :
    chainV W pcsBU1 4872 =
    (W 4872) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4875 (W : Nat → Value) :
    chainV W pcsBU1 4875 =
    (W 4875) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4876 (W : Nat → Value) :
    chainV W pcsBU1 4876 =
    (W 4876) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4879 (W : Nat → Value) :
    chainV W pcsBU1 4879 =
    (W 4879) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4880 (W : Nat → Value) :
    chainV W pcsBU1 4880 =
    (W 4880) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4883 (W : Nat → Value) :
    chainV W pcsBU1 4883 =
    (W 4883) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4884 (W : Nat → Value) :
    chainV W pcsBU1 4884 =
    (W 4884) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4887 (W : Nat → Value) :
    chainV W pcsBU1 4887 =
    (W 4887) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4888 (W : Nat → Value) :
    chainV W pcsBU1 4888 =
    (W 4888) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_4905 (W : Nat → Value) :
    chainV W pcsBU1 4905 =
    (W 4905) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_7252 (W : Nat → Value) :
    chainV W pcsBU1 7252 =
    (W 7252) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9541 (W : Nat → Value) :
    chainV W pcsBU1 9541 =
    (W 9541) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9542 (W : Nat → Value) :
    chainV W pcsBU1 9542 =
    (W 9542) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9543 (W : Nat → Value) :
    chainV W pcsBU1 9543 =
    (W 9543) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9544 (W : Nat → Value) :
    chainV W pcsBU1 9544 =
    (W 9544) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9545 (W : Nat → Value) :
    chainV W pcsBU1 9545 =
    (W 9545) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9546 (W : Nat → Value) :
    chainV W pcsBU1 9546 =
    (W 9546) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9547 (W : Nat → Value) :
    chainV W pcsBU1 9547 =
    (W 9547) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9548 (W : Nat → Value) :
    chainV W pcsBU1 9548 =
    (W 9548) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9549 (W : Nat → Value) :
    chainV W pcsBU1 9549 =
    (W 9549) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9550 (W : Nat → Value) :
    chainV W pcsBU1 9550 =
    (W 9550) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9551 (W : Nat → Value) :
    chainV W pcsBU1 9551 =
    (W 9551) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9552 (W : Nat → Value) :
    chainV W pcsBU1 9552 =
    (W 9552) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9553 (W : Nat → Value) :
    chainV W pcsBU1 9553 =
    (W 9553) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9554 (W : Nat → Value) :
    chainV W pcsBU1 9554 =
    (W 9554) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9555 (W : Nat → Value) :
    chainV W pcsBU1 9555 =
    (W 9555) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9573 (W : Nat → Value) :
    chainV W pcsBU1 9573 =
    (W 9573) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9574 (W : Nat → Value) :
    chainV W pcsBU1 9574 =
    (W 9574) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9575 (W : Nat → Value) :
    chainV W pcsBU1 9575 =
    (W 9575) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9576 (W : Nat → Value) :
    chainV W pcsBU1 9576 =
    (W 9576) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9577 (W : Nat → Value) :
    chainV W pcsBU1 9577 =
    (W 9577) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9578 (W : Nat → Value) :
    chainV W pcsBU1 9578 =
    (W 9578) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9579 (W : Nat → Value) :
    chainV W pcsBU1 9579 =
    (W 9579) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9580 (W : Nat → Value) :
    chainV W pcsBU1 9580 =
    (W 9580) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9581 (W : Nat → Value) :
    chainV W pcsBU1 9581 =
    (W 9581) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9582 (W : Nat → Value) :
    chainV W pcsBU1 9582 =
    (W 9582) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9583 (W : Nat → Value) :
    chainV W pcsBU1 9583 =
    (W 9583) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9584 (W : Nat → Value) :
    chainV W pcsBU1 9584 =
    (W 9584) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9585 (W : Nat → Value) :
    chainV W pcsBU1 9585 =
    (W 9585) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9586 (W : Nat → Value) :
    chainV W pcsBU1 9586 =
    (W 9586) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9587 (W : Nat → Value) :
    chainV W pcsBU1 9587 =
    (W 9587) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9588 (W : Nat → Value) :
    chainV W pcsBU1 9588 =
    (W 9588) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9589 (W : Nat → Value) :
    chainV W pcsBU1 9589 =
    (W 9589) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9590 (W : Nat → Value) :
    chainV W pcsBU1 9590 =
    (W 9590) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9591 (W : Nat → Value) :
    chainV W pcsBU1 9591 =
    (W 9591) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9592 (W : Nat → Value) :
    chainV W pcsBU1 9592 =
    (W 9592) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9593 (W : Nat → Value) :
    chainV W pcsBU1 9593 =
    (W 9593) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9594 (W : Nat → Value) :
    chainV W pcsBU1 9594 =
    (W 9594) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9595 (W : Nat → Value) :
    chainV W pcsBU1 9595 =
    (W 9595) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9596 (W : Nat → Value) :
    chainV W pcsBU1 9596 =
    (W 9596) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9597 (W : Nat → Value) :
    chainV W pcsBU1 9597 =
    (W 9597) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9598 (W : Nat → Value) :
    chainV W pcsBU1 9598 =
    (W 9598) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9599 (W : Nat → Value) :
    chainV W pcsBU1 9599 =
    (W 9599) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9600 (W : Nat → Value) :
    chainV W pcsBU1 9600 =
    (W 9600) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9601 (W : Nat → Value) :
    chainV W pcsBU1 9601 =
    (W 9601) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9602 (W : Nat → Value) :
    chainV W pcsBU1 9602 =
    (W 9602) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9603 (W : Nat → Value) :
    chainV W pcsBU1 9603 =
    (W 9603) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_9604 (W : Nat → Value) :
    chainV W pcsBU1 9604 =
    (W 9604) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4827 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4827 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9557)).1)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4828 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4828 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9557)).2)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4831 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4831 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9558)).1)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4832 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4832 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9558)).2)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4835 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4835 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9559)).1)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4836 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4836 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9559)).2)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4839 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4839 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9560)).1)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4840 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4840 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9560)).2)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4843 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4843 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9561)).1)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4844 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4844 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9561)).2)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4847 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4847 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9562)).1)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4848 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4848 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9562)).2)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4851 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4851 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9563)).1)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4852 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4852 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9563)).2)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4855 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4855 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9564)).1)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4856 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4856 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9564)).2)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4859 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4859 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9565)).1)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4860 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4860 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9565)).2)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4863 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4863 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9566)).1)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4864 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4864 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9566)).2)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4867 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4867 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9567)).1)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4868 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4868 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9567)).2)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4871 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4871 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9568)).1)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4872 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4872 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9568)).2)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4875 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4875 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9569)).1)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4876 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4876 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9569)).2)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4879 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4879 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9570)).1)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4880 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4880 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9570)).2)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4883 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4883 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9571)).1)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4884 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4884 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9571)).2)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4887 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4887 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9572)).1)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4888 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4888 =
    (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9572)).2)) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_4905 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 4905 =
    (splitValue 64 (W 9556)).1 := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_7252 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 7252 =
    (W 7252) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9541 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9541 =
    (W 9541) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9542 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9542 =
    (W 9542) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9543 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9543 =
    (W 9543) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9544 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9544 =
    (W 9544) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9545 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9545 =
    (W 9545) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9546 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9546 =
    (W 9546) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9547 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9547 =
    (W 9547) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9548 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9548 =
    (W 9548) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9549 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9549 =
    (W 9549) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9550 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9550 =
    (W 9550) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9551 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9551 =
    (W 9551) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9552 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9552 =
    (W 9552) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9553 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9553 =
    (W 9553) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9554 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9554 =
    (W 9554) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9555 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9555 =
    (W 9555) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9573 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9573 =
    (W 9573) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9574 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9574 =
    (W 9574) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9575 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9575 =
    (W 9575) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9576 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9576 =
    (W 9576) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9577 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9577 =
    (W 9577) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9578 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9578 =
    (W 9578) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9579 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9579 =
    (W 9579) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9580 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9580 =
    (W 9580) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9581 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9581 =
    (W 9581) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9582 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9582 =
    (W 9582) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9583 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9583 =
    (W 9583) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9584 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9584 =
    (W 9584) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9585 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9585 =
    (W 9585) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9586 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9586 =
    (W 9586) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9587 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9587 =
    (W 9587) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9588 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9588 =
    (W 9588) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9589 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9589 =
    (W 9589) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9590 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9590 =
    (W 9590) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9591 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9591 =
    (W 9591) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9592 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9592 =
    (W 9592) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9593 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9593 =
    (W 9593) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9594 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9594 =
    (W 9594) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9595 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9595 =
    (W 9595) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9596 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9596 =
    (W 9596) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9597 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9597 =
    (W 9597) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9598 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9598 =
    (W 9598) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9599 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9599 =
    (W 9599) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9600 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9600 =
    (W 9600) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9601 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9601 =
    (W 9601) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9602 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9602 =
    (W 9602) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9603 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9603 =
    (W 9603) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_9604 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 9604 =
    (W 9604) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_7257 (W : Nat → Value) :
    chainV W pcsBU3 7257 =
    (W 7257) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_7257 (W : Nat → Value) :
    chainV W pcsBU2 7257 =
    (W 7257) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_7257 (W : Nat → Value) :
    chainV W pcsBU1 7257 =
    (W 7257) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_7257 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 7257 =
    (W 7257) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hA_7257 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 7257 =
    (W 7257) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hB_7257 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 7257 =
    (W 7257) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU3_1362 (W : Nat → Value) :
    chainV W pcsBU3 1362 =
    (W 1362) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU2_1362 (W : Nat → Value) :
    chainV W pcsBU2 1362 =
    (W 1362) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hU1_1362 (W : Nat → Value) :
    chainV W pcsBU1 1362 =
    (W 1362) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hC_1362 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 1362 =
    (W 1362) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hA_1362 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 1362 =
    (W 1362) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hB_1362 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1362 =
    (W 1362) := by
  kernel_rfl

theorem vB3h_7257 (p : Params) (L : Launch) (g : Nat) (v : V)
    (hb : bPath p L g v = false) : vB3 p L g v 7257 = vBA p L g v 7257 := by
  simp only [vB3, vB2, vB1]
  simp only [hU3_7257, hU2_7257, hU1_7257]
  rw [vB0_hw p L g v hb]
  simp only [hC_7257, hA_7257, hB_7257]
  exact inBB_of (by decide) (by decide)

theorem vB3h_1362 (p : Params) (L : Launch) (g : Nat) (v : V)
    (hb : bPath p L g v = false) : vB3 p L g v 1362 = vBA p L g v 1362 := by
  simp only [vB3, vB2, vB1]
  simp only [hU3_1362, hU2_1362, hU1_1362]
  rw [vB0_hw p L g v hb]
  simp only [hC_1362, hA_1362, hB_1362]
  exact inBB_of (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem bEh (p : Params) (L : Launch) (g : Nat) (v : V)
    (hb : bPath p L g v = false) {ibr σ a lf : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (hib0 : 0 < ibr) (hσ0 : 0 < σ)
    (hσ2 : pairRead (joinValue (inBB p L g v 7132) (inBB p L g v 7132)) =
      some (.ok ((σ : EReal), (σ : EReal))))
    (ha : mulE (inBB p L g v 4565) (inBB p L g v 1230) = .ok (.float .f32 a))
    (hlf : mulE (vB3 p L g v 7257) (vB3 p L g v 1362) = .ok (.float .f32 lf)) :
    vBE p L g v 7257 = .float .f32 (lf + sumB v ibr σ a) := by
  rw [vBE, bE_raw]
  simp only [hlf, okVal_ok]
  simp only [vB3, vB2, vB1]
  simp only [hU3_4827, hU3_4828, hU3_4831, hU3_4832, hU3_4835, hU3_4836, hU3_4839, hU3_4840,
    hU3_4843, hU3_4844, hU3_4847, hU3_4848, hU3_4851, hU3_4852, hU3_4855, hU3_4856, hU3_4859,
    hU3_4860, hU3_4863, hU3_4864, hU3_4867, hU3_4868, hU3_4871, hU3_4872, hU3_4875, hU3_4876,
    hU3_4879, hU3_4880, hU3_4883, hU3_4884, hU3_4887, hU3_4888, hU3_4905, hU3_7252, hU3_9541,
    hU3_9542, hU3_9543, hU3_9544, hU3_9545, hU3_9546, hU3_9547, hU3_9548, hU3_9549, hU3_9550,
    hU3_9551, hU3_9552, hU3_9553, hU3_9554, hU3_9555, hU3_9573, hU3_9574, hU3_9575, hU3_9576,
    hU3_9577, hU3_9578, hU3_9579, hU3_9580, hU3_9581, hU3_9582, hU3_9583, hU3_9584, hU3_9585,
    hU3_9586, hU3_9587, hU3_9588, hU3_9589, hU3_9590, hU3_9591, hU3_9592, hU3_9593, hU3_9594,
    hU3_9595, hU3_9596, hU3_9597, hU3_9598, hU3_9599, hU3_9600, hU3_9601, hU3_9602, hU3_9603,
    hU3_9604]
  simp only [hU2_4827, hU2_4828, hU2_4831, hU2_4832, hU2_4835, hU2_4836, hU2_4839, hU2_4840,
    hU2_4843, hU2_4844, hU2_4847, hU2_4848, hU2_4851, hU2_4852, hU2_4855, hU2_4856, hU2_4859,
    hU2_4860, hU2_4863, hU2_4864, hU2_4867, hU2_4868, hU2_4871, hU2_4872, hU2_4875, hU2_4876,
    hU2_4879, hU2_4880, hU2_4883, hU2_4884, hU2_4887, hU2_4888, hU2_4905, hU2_7252, hU2_9541,
    hU2_9542, hU2_9543, hU2_9544, hU2_9545, hU2_9546, hU2_9547, hU2_9548, hU2_9549, hU2_9550,
    hU2_9551, hU2_9552, hU2_9553, hU2_9554, hU2_9555, hU2_9573, hU2_9574, hU2_9575, hU2_9576,
    hU2_9577, hU2_9578, hU2_9579, hU2_9580, hU2_9581, hU2_9582, hU2_9583, hU2_9584, hU2_9585,
    hU2_9586, hU2_9587, hU2_9588, hU2_9589, hU2_9590, hU2_9591, hU2_9592, hU2_9593, hU2_9594,
    hU2_9595, hU2_9596, hU2_9597, hU2_9598, hU2_9599, hU2_9600, hU2_9601, hU2_9602, hU2_9603,
    hU2_9604]
  simp only [hU1_4827, hU1_4828, hU1_4831, hU1_4832, hU1_4835, hU1_4836, hU1_4839, hU1_4840,
    hU1_4843, hU1_4844, hU1_4847, hU1_4848, hU1_4851, hU1_4852, hU1_4855, hU1_4856, hU1_4859,
    hU1_4860, hU1_4863, hU1_4864, hU1_4867, hU1_4868, hU1_4871, hU1_4872, hU1_4875, hU1_4876,
    hU1_4879, hU1_4880, hU1_4883, hU1_4884, hU1_4887, hU1_4888, hU1_4905, hU1_7252, hU1_9541,
    hU1_9542, hU1_9543, hU1_9544, hU1_9545, hU1_9546, hU1_9547, hU1_9548, hU1_9549, hU1_9550,
    hU1_9551, hU1_9552, hU1_9553, hU1_9554, hU1_9555, hU1_9573, hU1_9574, hU1_9575, hU1_9576,
    hU1_9577, hU1_9578, hU1_9579, hU1_9580, hU1_9581, hU1_9582, hU1_9583, hU1_9584, hU1_9585,
    hU1_9586, hU1_9587, hU1_9588, hU1_9589, hU1_9590, hU1_9591, hU1_9592, hU1_9593, hU1_9594,
    hU1_9595, hU1_9596, hU1_9597, hU1_9598, hU1_9599, hU1_9600, hU1_9601, hU1_9602, hU1_9603,
    hU1_9604]
  rw [vB0_hw p L g v hb]
  simp only [hC_4827, hC_4828, hC_4831, hC_4832, hC_4835, hC_4836, hC_4839, hC_4840, hC_4843,
    hC_4844, hC_4847, hC_4848, hC_4851, hC_4852, hC_4855, hC_4856, hC_4859, hC_4860, hC_4863,
    hC_4864, hC_4867, hC_4868, hC_4871, hC_4872, hC_4875, hC_4876, hC_4879, hC_4880, hC_4883,
    hC_4884, hC_4887, hC_4888, hC_4905, hC_7252, hC_9541, hC_9542, hC_9543, hC_9544, hC_9545,
    hC_9546, hC_9547, hC_9548, hC_9549, hC_9550, hC_9551, hC_9552, hC_9553, hC_9554, hC_9555,
    hC_9573, hC_9574, hC_9575, hC_9576, hC_9577, hC_9578, hC_9579, hC_9580, hC_9581, hC_9582,
    hC_9583, hC_9584, hC_9585, hC_9586, hC_9587, hC_9588, hC_9589, hC_9590, hC_9591, hC_9592,
    hC_9593, hC_9594, hC_9595, hC_9596, hC_9597, hC_9598, hC_9599, hC_9600, hC_9601, hC_9602,
    hC_9603, hC_9604, hA_7252, hA_9541, hA_9542, hA_9543, hA_9544, hA_9545, hA_9546, hA_9547,
    hA_9548, hA_9549, hA_9550, hA_9551, hA_9552, hA_9553, hA_9554, hA_9555, hA_9556, hA_9557,
    hA_9558, hA_9559, hA_9560, hA_9561, hA_9562, hA_9563, hA_9564, hA_9565, hA_9566, hA_9567,
    hA_9568, hA_9569, hA_9570, hA_9571, hA_9572, hA_9573, hA_9574, hA_9575, hA_9576, hA_9577,
    hA_9578, hA_9579, hA_9580, hA_9581, hA_9582, hA_9583, hA_9584, hA_9585, hA_9586, hA_9587,
    hA_9588, hA_9589, hA_9590, hA_9591, hA_9592, hA_9593, hA_9594, hA_9595, hA_9596, hA_9597,
    hA_9598, hA_9599, hA_9600, hA_9601, hA_9602, hA_9603, hA_9604, hB_1363, hB_1364, hB_1365,
    hB_1366, hB_1367, hB_1368, hB_1369, hB_1370, hB_1371, hB_1372, hB_1373, hB_1374, hB_1375,
    hB_1376, hB_1377, hB_1378, hB_1379, hB_1380, hB_1381, hB_1382, hB_1383, hB_1384, hB_1385,
    hB_1386, hB_1387, hB_1388, hB_1389, hB_1390, hB_1391, hB_1392, hB_1393, hB_1394, hB_1395,
    hB_1396, hB_1397, hB_1398, hB_1399, hB_1400, hB_1401, hB_1402, hB_1403, hB_1404, hB_1405,
    hB_1406, hB_1407, hB_1408, hB_1409, hB_1410, hB_1411, hB_1412, hB_1413, hB_1414, hB_1415,
    hB_1416, hB_1417, hB_1418, hB_1419, hB_1420, hB_1421, hB_1422, hB_1423, hB_1424, hB_1425,
    hB_1426, hB_1427, hB_1428, hB_1429, hB_1430, hB_1431, hB_1432, hB_1433, hB_1434, hB_1435,
    hB_1436, hB_1437, hB_1438, hB_1439, hB_1440, hB_1441, hB_1442, hB_1443, hB_1444, hB_1445,
    hB_1446, hB_1447, hB_1448, hB_1449, hB_1450, hB_1451, hB_1452, hB_1453, hB_1454, hB_1455,
    hB_1456, hB_1457, hB_1458, hB_1459, hB_1460, hB_1461, hB_1462, hB_1463, hB_1464, hB_1465,
    hB_1466, hB_1467, hB_1468, hB_1469, hB_1470, hB_1471, hB_1472, hB_1473, hB_1474, hB_1475,
    hB_1476, hB_1477, hB_1478, hB_1479, hB_1480, hB_1481, hB_1482, hB_1483, hB_1484, hB_1485,
    hB_1486, hB_1487, hB_1488, hB_1489, hB_1490]
  simp only [ha, okVal_ok, join_fb, bprod_8317 p L g v hib hib0.ne',
    bprod_8319 p L g v hib hib0.ne', bprod_8321 p L g v hib hib0.ne',
    bprod_8323 p L g v hib hib0.ne', bprod_8325 p L g v hib hib0.ne',
    bprod_8327 p L g v hib hib0.ne', bprod_8329 p L g v hib hib0.ne',
    bprod_8331 p L g v hib hib0.ne', bprod_8333 p L g v hib hib0.ne',
    bprod_8335 p L g v hib hib0.ne', bprod_8337 p L g v hib hib0.ne',
    bprod_8339 p L g v hib hib0.ne', bprod_8341 p L g v hib hib0.ne',
    bprod_8343 p L g v hib hib0.ne', bprod_8345 p L g v hib hib0.ne',
    bprod_8347 p L g v hib hib0.ne', bprod_8349 p L g v hib hib0.ne',
    bprod_8351 p L g v hib hib0.ne', bprod_8353 p L g v hib hib0.ne',
    bprod_8355 p L g v hib hib0.ne', bprod_8357 p L g v hib hib0.ne',
    bprod_8359 p L g v hib hib0.ne', bprod_8361 p L g v hib hib0.ne',
    bprod_8363 p L g v hib hib0.ne', bprod_8365 p L g v hib hib0.ne',
    bprod_8367 p L g v hib hib0.ne', bprod_8369 p L g v hib hib0.ne',
    bprod_8371 p L g v hib hib0.ne', bprod_8373 p L g v hib hib0.ne',
    bprod_8375 p L g v hib hib0.ne', bprod_8377 p L g v hib hib0.ne',
    bprod_8379 p L g v hib hib0.ne', bprod_8381 p L g v hib hib0.ne',
    bprod_8383 p L g v hib hib0.ne', bprod_8385 p L g v hib hib0.ne',
    bprod_8387 p L g v hib hib0.ne', bprod_8389 p L g v hib hib0.ne',
    bprod_8391 p L g v hib hib0.ne', bprod_8393 p L g v hib hib0.ne',
    bprod_8395 p L g v hib hib0.ne', bprod_8397 p L g v hib hib0.ne',
    bprod_8399 p L g v hib hib0.ne', bprod_8401 p L g v hib hib0.ne',
    bprod_8403 p L g v hib hib0.ne', bprod_8405 p L g v hib hib0.ne',
    bprod_8407 p L g v hib hib0.ne', bprod_8409 p L g v hib hib0.ne',
    bprod_8411 p L g v hib hib0.ne', bprod_8413 p L g v hib hib0.ne',
    bprod_8415 p L g v hib hib0.ne', bprod_8417 p L g v hib hib0.ne',
    bprod_8419 p L g v hib hib0.ne', bprod_8421 p L g v hib hib0.ne',
    bprod_8423 p L g v hib hib0.ne', bprod_8425 p L g v hib hib0.ne',
    bprod_8427 p L g v hib hib0.ne', bprod_8429 p L g v hib hib0.ne',
    bprod_8431 p L g v hib hib0.ne', bprod_8433 p L g v hib hib0.ne',
    bprod_8435 p L g v hib hib0.ne', bprod_8437 p L g v hib hib0.ne',
    bprod_8439 p L g v hib hib0.ne', bprod_8441 p L g v hib hib0.ne',
    bprod_8443 p L g v hib hib0.ne', fma2_P hσ2 hσ0.ne', split_pair, ex2_bel v _ _ hib0 hσ0,
    split_join_ee, bel_ne_top' v _ _ hib0 hσ0, ne_eq, not_false_eq_true, add2E_ff_ffB, add2E_fb_ffB,
    addE_ffB]
  rw [Value.float.injEq]
  refine ⟨rfl, ?_⟩
  simp only [sumB, zB, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

theorem bPh_5048 (p : Params) (L : Launch) (g : Nat) (v : V)
    (hb : bPath p L g v = false) {ibr σ a : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (hib0 : 0 < ibr) (hσ0 : 0 < σ)
    (hσ2 : pairRead (joinValue (inBB p L g v 7132) (inBB p L g v 7132)) =
      some (.ok ((σ : EReal), (σ : EReal))))
    (ha : mulE (inBB p L g v 4565) (inBB p L g v 1230) = .ok (.float .f32 a)) :
    vB0 p L g v 5048 = pwB v ibr σ a 0 := by
  rw [vB0_hw p L g v hb]
  simp only [hC_5048, hA_9573, hA_9574, hB_1363, hB_1364, hB_1365, hB_1366]
  simp only [ha, okVal_ok, join_ff, bprod_8317 p L g v hib hib0.ne',
    bprod_8319 p L g v hib hib0.ne', fma2_P hσ2 hσ0.ne', split_pair, ex2_bel v _ _ hib0 hσ0,
    cvtPE_ff, join_pp]
  rfl

theorem bPh_5049 (p : Params) (L : Launch) (g : Nat) (v : V)
    (hb : bPath p L g v = false) {ibr σ a : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (hib0 : 0 < ibr) (hσ0 : 0 < σ)
    (hσ2 : pairRead (joinValue (inBB p L g v 7132) (inBB p L g v 7132)) =
      some (.ok ((σ : EReal), (σ : EReal))))
    (ha : mulE (inBB p L g v 4565) (inBB p L g v 1230) = .ok (.float .f32 a)) :
    vB0 p L g v 5049 = pwB v ibr σ a 1 := by
  rw [vB0_hw p L g v hb]
  simp only [hC_5049, hA_9573, hA_9574, hB_1363, hB_1364, hB_1365, hB_1366]
  simp only [ha, okVal_ok, join_ff, bprod_8317 p L g v hib hib0.ne',
    bprod_8319 p L g v hib hib0.ne', fma2_P hσ2 hσ0.ne', split_pair, ex2_bel v _ _ hib0 hσ0,
    cvtPE_ff, join_pp]
  rfl

theorem bPh_5050 (p : Params) (L : Launch) (g : Nat) (v : V)
    (hb : bPath p L g v = false) {ibr σ a : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (hib0 : 0 < ibr) (hσ0 : 0 < σ)
    (hσ2 : pairRead (joinValue (inBB p L g v 7132) (inBB p L g v 7132)) =
      some (.ok ((σ : EReal), (σ : EReal))))
    (ha : mulE (inBB p L g v 4565) (inBB p L g v 1230) = .ok (.float .f32 a)) :
    vB0 p L g v 5050 = pwB v ibr σ a 2 := by
  rw [vB0_hw p L g v hb]
  simp only [hC_5050, hA_9576, hA_9575, hB_1368, hB_1369, hB_1370, hB_1367]
  simp only [ha, okVal_ok, join_ff, bprod_8321 p L g v hib hib0.ne',
    bprod_8323 p L g v hib hib0.ne', fma2_P hσ2 hσ0.ne', split_pair, ex2_bel v _ _ hib0 hσ0,
    cvtPE_ff, join_pp]
  rfl
end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
