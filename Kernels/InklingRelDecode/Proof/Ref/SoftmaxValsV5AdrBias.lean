-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.ExecRun
import Mathlib.Tactic.IntervalCases
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5Adr
public import Kernels.InklingRelDecode.Proof.Lib.WideWord

/-! ## Ref.SoftmaxValsV5AdrBias -/

section

public section

/-! # The bias addresses' writers (`Ref/SoftmaxValsV5AdrBias.lean`)

The writers of the bias addresses' atoms of the address table (`biasW`): the row words of the
thread index (pcs 576 to 597), the row pointer `%r1957` (pcs 598 to 610), the 32-bit shape of the
columns `%r1912`, `%r501`, `%r503` (pcs 943, 1047, 1057) and the addresses of the bias loads
(pcs 615 to 678 and 1058 to 1121). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open PTX.Kernels.InklingRelDecode.Proof.Softmax PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (insAt u32 slook spath reduceSPath sx)

noncomputable section

variable {e : Entry} {L : Launch} {g : Nat}

set_option hygiene false in
/-- A word of the thread index alone, checked for each of the 256 threads. -/
local macro "tid_check'" : tactic => `(tactic| (
  simp only [Option.some.injEq, Value.bits.injEq, b32, u32, true_and]
  clear * - ht
  revert ht
  generalize g % L.block = m
  revert m
  apply Ref.Softmax.forall_tid
  decide +kernel))

theorem mod64_32 (n : Nat) : n % 18446744073709551616 % 4294967296 = n % 4294967296 :=
  Nat.mod_mod_of_dvd n (by decide)

theorem mod32_64 (n : Nat) : n % 4294967296 % 18446744073709551616 = n % 4294967296 :=
  Nat.mod_eq_of_lt (by omega)

set_option hygiene false in
/-- Closes an equation of 32- or 64-bit words by their numbers. -/
local macro "wclose" : tactic => `(tactic| (
  simp only [Option.some.injEq, Value.bits.injEq, true_and, u32, b32, b64]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_sub,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofInt, Int.ofNat_eq_natCast,
    Nat.cast_ofNat, Int.reduceMod, Int.reduceToNat, Nat.reducePow, Nat.reduceMod,
    Nat.reduceLeDiff, ↓reduceIte, Nat.reduceMul, Nat.mod_mod, mod64_32, mod32_64, Nat.cast_one,
    Nat.cast_zero, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.add_mod_mod, Nat.mod_add_mod]
  try omega))

/-- The register reads of a straight-line run, without closing the goal by evaluation. -/
local macro "rd_eval" : tactic => `(tactic| (
  simp only [PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
    PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
    PTX.V5.Cert.ite_bits, PTX.V5.Cert.ite_pred, Bool.bne_false, Bool.bne_true,
    PTX.V5.Tactics.reduceInsReg, PTX.V5.Cert.toRegsOver_insReg_apply,
    PTX.V5.Cert.toRegs_insReg_apply,
    PTX.next, PTX.skip, PTX.setReg, PTX.V5.Cert.update_toRegs, PTX.V5.Cert.update_toRegsOver,
    Nat.reduceBEq, Bool.false_eq_true, Bool.not_true, Bool.not_false,
    beq_self_eq_true, ↓reduceIte]))

theorem trunc64 (x : BitVec 64) : truncBits 64 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)) |>.trans (Nat.mod_eq_of_lt x.isLt)

theorem ofInt_nat (k : Nat) : BitVec.ofInt 64 (Int.ofNat k) = BitVec.ofNat 64 k := by
  rw [Int.ofNat_eq_natCast, BitVec.ofInt_natCast]

private theorem sx_eq (n : Nat) : Ref.Prologue.sx n = sx n := rfl

theorem sx_mod32 (n : Nat) : sx (n % 2 ^ 32) = sx n := by
  unfold sx; simp

theorem ofInt_two : BitVec.ofInt 64 (Int.ofNat 2) = BitVec.ofNat 64 2 := by decide

/-- `mad.wide.u32 d, a, 2, c`. -/
theorem madw2u (a c : Nat) :
    intBits 64 (intOf IType.u 32 (truncBits 32 (BitVec.ofNat 64 a)) *
      intOf IType.u 32 (truncBits 32 (BitVec.ofInt 64 (Int.ofNat 2))) +
      intOf IType.u 64 (truncBits 64 (BitVec.ofNat 64 c))) =
      BitVec.ofNat 64 (a % 2 ^ 32 * 2 + c) := by
  rw [ofInt_two]
  apply BitVec.eq_of_toNat_eq
  simp only [intBits, intOf, truncBits, BitVec.toNat_ofInt, BitVec.toNat_ofNat, reduceCtorEq,
    ↓reduceIte]
  norm_num
  omega

/-- `mad.wide.s32 d, a, 2, c`. -/
theorem madw2 (a c : Nat) :
    intBits 64 (intOf IType.s 32 (truncBits 32 (BitVec.ofNat 64 a)) *
      intOf IType.s 32 (truncBits 32 (BitVec.ofInt 64 (Int.ofNat 2))) +
      intOf IType.s 64 (truncBits 64 (BitVec.ofNat 64 c))) =
      BitVec.ofNat 64 (sx a * 2 + c) := by
  rw [ofInt_two, Ref.Prologue.madwide_s32, sx_eq, sx_eq,
    show sx 2 = 2 by decide]
  apply BitVec.eq_of_toNat_eq
  simp

/-! ## The row words -/

theorem ad576 : AdWr e L g 576 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  simp only [show adNew 576 = [.tw 793] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad578 : AdWr e L g 578 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h794 : s.regs 794 = _ := hT .w794 (by decide +kernel)
  simp only [show adNew 578 = [.tw 795] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h794, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad579 : AdWr e L g 579 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h793 : s.regs 793 = _ := hT (.tw 793) (by decide +kernel)
  have h795 : s.regs 795 = _ := hT (.tw 795) (by decide +kernel)
  simp only [twV] at h793 h795
  simp only [show adNew 579 = [.tw 796] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h793, h795, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad580 : AdWr e L g 580 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h796 : s.regs 796 = _ := hT (.tw 796) (by decide +kernel)
  simp only [twV] at h796
  simp only [show adNew 580 = [.tw 327] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h796, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad581 : AdWr e L g 581 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h327 : s.regs 327 = _ := hT (.tw 327) (by decide +kernel)
  simp only [twV] at h327
  simp only [show adNew 581 = [.tw 328] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h327, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad582 : AdWr e L g 582 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h328 : s.regs 328 = _ := hT (.tw 328) (by decide +kernel)
  simp only [twV] at h328
  simp only [show adNew 582 = [.tw 329] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h328, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad583 : AdWr e L g 583 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h329 : s.regs 329 = _ := hT (.tw 329) (by decide +kernel)
  simp only [twV] at h329
  simp only [show adNew 583 = [.tw 496] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h329, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad588 : AdWr e L g 588 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h797 : s.regs 797 = _ := hT .w797 (by decide +kernel)
  simp only [show adNew 588 = [.tw 798] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h797, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad593 : AdWr e L g 593 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h329 : s.regs 329 = _ := hT (.tw 329) (by decide +kernel)
  simp only [twV] at h329
  simp only [show adNew 593 = [.tw 330] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h329, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad594 : AdWr e L g 594 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h327 : s.regs 327 = _ := hT (.tw 327) (by decide +kernel)
  have h330 : s.regs 330 = _ := hT (.tw 330) (by decide +kernel)
  simp only [twV] at h327 h330
  simp only [show adNew 594 = [.tw 331] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h327, h330, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad595 : AdWr e L g 595 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h331 : s.regs 331 = _ := hT (.tw 331) (by decide +kernel)
  simp only [twV] at h331
  simp only [show adNew 595 = [.tw 801] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h331, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad596 : AdWr e L g 596 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h801 : s.regs 801 = _ := hT (.tw 801) (by decide +kernel)
  simp only [twV] at h801
  simp only [show adNew 596 = [.tw 802] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h801, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad597 : AdWr e L g 597 := by
  intro s hpc hs ha hf hT
  obtain ⟨-, -, -, -, -, h490, -⟩ := hT .inp (by decide +kernel)
  have h802 : s.regs 802 = _ := hT (.tw 802) (by decide +kernel)
  simp only [twV] at h802
  simp only [show adNew 597 = [.h497] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h490, h802, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    wclose


/-! ## The row pointer -/

theorem ad598 : AdWr e L g 598 := by
  intro s hpc hs ha hf hT
  obtain ⟨h610, hfw, -⟩ := hT .inp (by decide +kernel)
  have h496 : s.regs 496 = _ := hT (.tw 496) (by decide +kernel)
  simp only [twV] at h496
  simp only [show adNew 598 = [.c803] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath, fwN]
  revert h610 hfw
  generalize e.firstWord = fw
  intro h610 hfw
  cases fw with
  | bits w y =>
    apply Exists.intro; constructor
    · pcc_unroll_run [h610, h496, hpc]
    · refine ⟨rfl, hs, ha, rfl, ?_⟩
      rd_eval
      wclose
      simp [Control.bitsOf]
  | ptr => simp [Control.bitsOf] at hfw
  | policy => simp [Control.bitsOf, Value.bitPattern] at hfw
  | _ =>
    simp only [Control.bitsOf] at hfw ⊢
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hfw
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hn
    simp only [hn, Option.getD_some]
    apply Exists.intro; constructor
    · pcc_unroll_run [h610, h496, hpc, hk]
    · refine ⟨rfl, hs, ha, rfl, ?_⟩
      rd_eval
      wclose

theorem ad602 : AdWr e L g 602 := by
  intro s hpc hs ha hf hT
  obtain ⟨-, -, h527, -⟩ := hT .inp (by decide +kernel)
  have h803 : s.regs 803 = _ := hT .c803 (by decide +kernel)
  simp only [show adNew 602 = [.c2206] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h527, h803, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    rd_eval
    rw [Ref.Prologue.mulwide_s32, sx_eq, sx_eq, sx_mod32]
    unfold v2206
    generalize sx (fwN e + Control.token (g % L.block)) * sx e.stride = P
    wclose

set_option maxRecDepth 100000 in
theorem ad603 : AdWr e L g 603 := by
  intro s hpc hs ha hf hT
  have h2206 : s.regs 2206 = _ := hT .c2206 (by decide +kernel)
  simp only [show adNew 603 = [.c2207] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h2206, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    rd_eval
    generalize v2206 e (g % L.block) = P
    wclose

theorem ad604 : AdWr e L g 604 := by
  intro s hpc hs ha hf hT
  obtain ⟨-, -, -, h2019, -⟩ := hT .inp (by decide +kernel)
  have h2207 : s.regs 2207 = _ := hT .c2207 (by decide +kernel)
  simp only [show adNew 604 = [.c2208] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h2019, h2207, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    rd_eval
    rw [show v2208 e (g % L.block) = e.rel + v2206 e (g % L.block) * 2 from rfl]
    simp only [trunc64, b64, ← BitVec.ofNat_add]

theorem ad605 : AdWr e L g 605 := by
  intro s hpc hs ha hf hT
  have h497 : s.regs 497 = _ := hT .h497 (by decide +kernel)
  simp only [show adNew 605 = [.c806] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h497, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    rd_eval
    generalize Control.headInGroup (g % L.block) = H
    wclose

theorem ad606 : AdWr e L g 606 := by
  intro s hpc hs ha hf hT
  have h806 : s.regs 806 = _ := hT .c806 (by decide +kernel)
  have h2208 : s.regs 2208 = _ := hT .c2208 (by decide +kernel)
  simp only [show adNew 606 = [.c2209] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h806, h2208, hpc, PTX.intResult, PTX.DType.intLanes?]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    rd_eval
    rw [madw2u, show v2209 e (g % L.block) = (e.head + Control.headInGroup (g % L.block)) * 1280 %
      2 ^ 32 * 2 + v2208 e (g % L.block) from rfl]
    generalize v2208 e (g % L.block) = P
    generalize Control.headInGroup (g % L.block) = H
    wclose

set_option maxRecDepth 100000 in
theorem ad607 : AdWr e L g 607 := by
  intro s hpc hs ha hf hT
  obtain ⟨-, -, -, -, h485, -⟩ := hT .inp (by decide +kernel)
  simp only [show adNew 607 = [.c807] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h485, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    rd_eval
    wclose

theorem ad608 : AdWr e L g 608 := by
  intro s hpc hs ha hf hT
  have h807 : s.regs 807 = _ := hT .c807 (by decide +kernel)
  have h2209 : s.regs 2209 = _ := hT .c2209 (by decide +kernel)
  simp only [show adNew 608 = [.c2210] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h807, h2209, hpc, PTX.intResult, PTX.DType.intLanes?]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    rd_eval
    rw [madw2, sx_mod32]
    rfl

theorem ad610 : AdWr e L g 610 := by
  intro s hpc hs ha hf hT
  have h798 : s.regs 798 = _ := hT (.tw 798) (by decide +kernel)
  have h2210 : s.regs 2210 = _ := hT .c2210 (by decide +kernel)
  simp only [twV] at h798
  simp only [show adNew 610 = [.c1957] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h798, h2210, hpc, PTX.intResult, PTX.DType.intLanes?]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    rd_eval
    rw [madw2u, show bbN e (g % L.block) = g % L.block / 16 % 2 * 64 * 2 + v2210 e (g % L.block)
      from rfl]
    generalize v2210 e (g % L.block) = P
    wclose

/-! ## The columns -/

theorem ad943 : AdWr e L g 943 := by
  intro s hpc hs ha hf hT
  obtain ⟨-, -, -, -, -, -, h532⟩ := hT .inp (by decide +kernel)
  simp only [show adNew 943 = [.u501] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h532, hpc]
  · refine ⟨rfl, hs, ha, rfl, e.splits * 128, ?_⟩
    pcc_read_eval []
    wclose

theorem ad1047 : AdWr e L g 1047 := by
  intro s hpc hs ha hf hT
  obtain ⟨x, h503⟩ := hT .u503 (by decide +kernel)
  simp only [show adNew 1047 = [.u1912] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h503, hpc]
  · refine ⟨rfl, hs, ha, rfl, x, ?_⟩
    pcc_read_eval []

theorem ad1057 : AdWr e L g 1057 := by
  intro s hpc hs ha hf hT
  obtain ⟨x, h501⟩ := hT .u501 (by decide +kernel)
  obtain ⟨y, h1912⟩ := hT .u1912 (by decide +kernel)
  simp only [show adNew 1057 = [.u503] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h501, h1912, hpc]
  · refine ⟨rfl, hs, ha, rfl, x + y, ?_⟩
    pcc_read_eval []
    wclose

/-! ## The bias addresses -/

theorem ad615 : AdWr e L g 615 := by
  intro s hpc hs ha hf hT
  obtain ⟨x, h1912⟩ := hT .u1912 (by decide +kernel)
  have h1957 : s.regs 1957 = _ := hT .c1957 (by decide +kernel)
  simp only [show adNew 615 = [.pre 0] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h1912, h1957, hpc, PTX.intResult, PTX.DType.intLanes?]
  · refine ⟨rfl, hs, ha, rfl, x, bbN e (g % L.block), ?_, ?_, ?_⟩
    · pcc_read_eval [h1912]
    · pcc_read_eval [h1957]
    · pcc_read_eval []
      rw [madw2, sx_mod32, Nat.mul_zero, Nat.add_zero]
      rfl



set_option hygiene false in
/-- The writer of the address `j` of a family of bias loads (`add.s64` from its first address). -/
local macro "fam_tac" b:term:max p:num j:num : tactic => `(tactic| (
  intro s hpc hs ha hf hT
  obtain ⟨x, b, h1, h1957, h0⟩ := hT ($b 0) (by decide +kernel)
  simp only [show adNew $p = [$b $j] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  simp only [Nat.add_zero, Nat.mul_zero] at h0
  apply Exists.intro; constructor
  · pcc_unroll_run [h0, hpc]
  · refine ⟨rfl, hs, ha, rfl, x, b, ?_, ?_, ?_⟩
    · pcc_read_eval [h1]
    · pcc_read_eval [h1957]
    · rd_eval
      simp only [trunc64, b64, ofInt_nat, ← BitVec.ofNat_add, Nat.reduceMul]))

theorem adP1 : AdWr e L g 616 := by fam_tac AA.pre 616 1
theorem adP2 : AdWr e L g 617 := by fam_tac AA.pre 617 2
theorem adP3 : AdWr e L g 618 := by fam_tac AA.pre 618 3
theorem adP4 : AdWr e L g 619 := by fam_tac AA.pre 619 4
theorem adP5 : AdWr e L g 620 := by fam_tac AA.pre 620 5
theorem adP6 : AdWr e L g 621 := by fam_tac AA.pre 621 6
theorem adP7 : AdWr e L g 622 := by fam_tac AA.pre 622 7
theorem adP8 : AdWr e L g 623 := by fam_tac AA.pre 623 8
theorem adP9 : AdWr e L g 624 := by fam_tac AA.pre 624 9
theorem adP10 : AdWr e L g 625 := by fam_tac AA.pre 625 10
theorem adP11 : AdWr e L g 626 := by fam_tac AA.pre 626 11
theorem adP12 : AdWr e L g 627 := by fam_tac AA.pre 627 12
theorem adP13 : AdWr e L g 628 := by fam_tac AA.pre 628 13
theorem adP14 : AdWr e L g 629 := by fam_tac AA.pre 629 14
theorem adP15 : AdWr e L g 630 := by fam_tac AA.pre 630 15
theorem adP16 : AdWr e L g 631 := by fam_tac AA.pre 631 16
theorem adP17 : AdWr e L g 632 := by fam_tac AA.pre 632 17
theorem adP18 : AdWr e L g 633 := by fam_tac AA.pre 633 18
theorem adP19 : AdWr e L g 634 := by fam_tac AA.pre 634 19
theorem adP20 : AdWr e L g 635 := by fam_tac AA.pre 635 20
theorem adP21 : AdWr e L g 636 := by fam_tac AA.pre 636 21
theorem adP22 : AdWr e L g 637 := by fam_tac AA.pre 637 22
theorem adP23 : AdWr e L g 638 := by fam_tac AA.pre 638 23
theorem adP24 : AdWr e L g 639 := by fam_tac AA.pre 639 24
theorem adP25 : AdWr e L g 640 := by fam_tac AA.pre 640 25
theorem adP26 : AdWr e L g 641 := by fam_tac AA.pre 641 26
theorem adP27 : AdWr e L g 642 := by fam_tac AA.pre 642 27
theorem adP28 : AdWr e L g 643 := by fam_tac AA.pre 643 28
theorem adP29 : AdWr e L g 644 := by fam_tac AA.pre 644 29
theorem adP30 : AdWr e L g 645 := by fam_tac AA.pre 645 30
theorem adP31 : AdWr e L g 646 := by fam_tac AA.pre 646 31
theorem adP32 : AdWr e L g 647 := by fam_tac AA.pre 647 32
theorem adP33 : AdWr e L g 648 := by fam_tac AA.pre 648 33
theorem adP34 : AdWr e L g 649 := by fam_tac AA.pre 649 34
theorem adP35 : AdWr e L g 650 := by fam_tac AA.pre 650 35
theorem adP36 : AdWr e L g 651 := by fam_tac AA.pre 651 36
theorem adP37 : AdWr e L g 652 := by fam_tac AA.pre 652 37
theorem adP38 : AdWr e L g 653 := by fam_tac AA.pre 653 38
theorem adP39 : AdWr e L g 654 := by fam_tac AA.pre 654 39
theorem adP40 : AdWr e L g 655 := by fam_tac AA.pre 655 40
theorem adP41 : AdWr e L g 656 := by fam_tac AA.pre 656 41
theorem adP42 : AdWr e L g 657 := by fam_tac AA.pre 657 42
theorem adP43 : AdWr e L g 658 := by fam_tac AA.pre 658 43
theorem adP44 : AdWr e L g 659 := by fam_tac AA.pre 659 44
theorem adP45 : AdWr e L g 660 := by fam_tac AA.pre 660 45
theorem adP46 : AdWr e L g 661 := by fam_tac AA.pre 661 46
theorem adP47 : AdWr e L g 662 := by fam_tac AA.pre 662 47
theorem adP48 : AdWr e L g 663 := by fam_tac AA.pre 663 48
theorem adP49 : AdWr e L g 664 := by fam_tac AA.pre 664 49
theorem adP50 : AdWr e L g 665 := by fam_tac AA.pre 665 50
theorem adP51 : AdWr e L g 666 := by fam_tac AA.pre 666 51
theorem adP52 : AdWr e L g 667 := by fam_tac AA.pre 667 52
theorem adP53 : AdWr e L g 668 := by fam_tac AA.pre 668 53
theorem adP54 : AdWr e L g 669 := by fam_tac AA.pre 669 54
theorem adP55 : AdWr e L g 670 := by fam_tac AA.pre 670 55
theorem adP56 : AdWr e L g 671 := by fam_tac AA.pre 671 56
theorem adP57 : AdWr e L g 672 := by fam_tac AA.pre 672 57
theorem adP58 : AdWr e L g 673 := by fam_tac AA.pre 673 58
theorem adP59 : AdWr e L g 674 := by fam_tac AA.pre 674 59
theorem adP60 : AdWr e L g 675 := by fam_tac AA.pre 675 60
theorem adP61 : AdWr e L g 676 := by fam_tac AA.pre 676 61
theorem adP62 : AdWr e L g 677 := by fam_tac AA.pre 677 62
theorem adP63 : AdWr e L g 678 := by fam_tac AA.pre 678 63

theorem adN1 : AdWr e L g 1059 := by fam_tac AA.nxt 1059 1
theorem adN2 : AdWr e L g 1060 := by fam_tac AA.nxt 1060 2
theorem adN3 : AdWr e L g 1061 := by fam_tac AA.nxt 1061 3
theorem adN4 : AdWr e L g 1062 := by fam_tac AA.nxt 1062 4
theorem adN5 : AdWr e L g 1063 := by fam_tac AA.nxt 1063 5
theorem adN6 : AdWr e L g 1064 := by fam_tac AA.nxt 1064 6
theorem adN7 : AdWr e L g 1065 := by fam_tac AA.nxt 1065 7
theorem adN8 : AdWr e L g 1066 := by fam_tac AA.nxt 1066 8
theorem adN9 : AdWr e L g 1067 := by fam_tac AA.nxt 1067 9
theorem adN10 : AdWr e L g 1068 := by fam_tac AA.nxt 1068 10
theorem adN11 : AdWr e L g 1069 := by fam_tac AA.nxt 1069 11
theorem adN12 : AdWr e L g 1070 := by fam_tac AA.nxt 1070 12
theorem adN13 : AdWr e L g 1071 := by fam_tac AA.nxt 1071 13
theorem adN14 : AdWr e L g 1072 := by fam_tac AA.nxt 1072 14
theorem adN15 : AdWr e L g 1073 := by fam_tac AA.nxt 1073 15
theorem adN16 : AdWr e L g 1074 := by fam_tac AA.nxt 1074 16
theorem adN17 : AdWr e L g 1075 := by fam_tac AA.nxt 1075 17
theorem adN18 : AdWr e L g 1076 := by fam_tac AA.nxt 1076 18
theorem adN19 : AdWr e L g 1077 := by fam_tac AA.nxt 1077 19
theorem adN20 : AdWr e L g 1078 := by fam_tac AA.nxt 1078 20
theorem adN21 : AdWr e L g 1079 := by fam_tac AA.nxt 1079 21
theorem adN22 : AdWr e L g 1080 := by fam_tac AA.nxt 1080 22
theorem adN23 : AdWr e L g 1081 := by fam_tac AA.nxt 1081 23
theorem adN24 : AdWr e L g 1082 := by fam_tac AA.nxt 1082 24
theorem adN25 : AdWr e L g 1083 := by fam_tac AA.nxt 1083 25
theorem adN26 : AdWr e L g 1084 := by fam_tac AA.nxt 1084 26
theorem adN27 : AdWr e L g 1085 := by fam_tac AA.nxt 1085 27
theorem adN28 : AdWr e L g 1086 := by fam_tac AA.nxt 1086 28
theorem adN29 : AdWr e L g 1087 := by fam_tac AA.nxt 1087 29
theorem adN30 : AdWr e L g 1088 := by fam_tac AA.nxt 1088 30
theorem adN31 : AdWr e L g 1089 := by fam_tac AA.nxt 1089 31
theorem adN32 : AdWr e L g 1090 := by fam_tac AA.nxt 1090 32
theorem adN33 : AdWr e L g 1091 := by fam_tac AA.nxt 1091 33
theorem adN34 : AdWr e L g 1092 := by fam_tac AA.nxt 1092 34
theorem adN35 : AdWr e L g 1093 := by fam_tac AA.nxt 1093 35
theorem adN36 : AdWr e L g 1094 := by fam_tac AA.nxt 1094 36
theorem adN37 : AdWr e L g 1095 := by fam_tac AA.nxt 1095 37
theorem adN38 : AdWr e L g 1096 := by fam_tac AA.nxt 1096 38
theorem adN39 : AdWr e L g 1097 := by fam_tac AA.nxt 1097 39
theorem adN40 : AdWr e L g 1098 := by fam_tac AA.nxt 1098 40
theorem adN41 : AdWr e L g 1099 := by fam_tac AA.nxt 1099 41
theorem adN42 : AdWr e L g 1100 := by fam_tac AA.nxt 1100 42
theorem adN43 : AdWr e L g 1101 := by fam_tac AA.nxt 1101 43
theorem adN44 : AdWr e L g 1102 := by fam_tac AA.nxt 1102 44
theorem adN45 : AdWr e L g 1103 := by fam_tac AA.nxt 1103 45
theorem adN46 : AdWr e L g 1104 := by fam_tac AA.nxt 1104 46
theorem adN47 : AdWr e L g 1105 := by fam_tac AA.nxt 1105 47
theorem adN48 : AdWr e L g 1106 := by fam_tac AA.nxt 1106 48
theorem adN49 : AdWr e L g 1107 := by fam_tac AA.nxt 1107 49
theorem adN50 : AdWr e L g 1108 := by fam_tac AA.nxt 1108 50
theorem adN51 : AdWr e L g 1109 := by fam_tac AA.nxt 1109 51
theorem adN52 : AdWr e L g 1110 := by fam_tac AA.nxt 1110 52
theorem adN53 : AdWr e L g 1111 := by fam_tac AA.nxt 1111 53
theorem adN54 : AdWr e L g 1112 := by fam_tac AA.nxt 1112 54
theorem adN55 : AdWr e L g 1113 := by fam_tac AA.nxt 1113 55
theorem adN56 : AdWr e L g 1114 := by fam_tac AA.nxt 1114 56
theorem adN57 : AdWr e L g 1115 := by fam_tac AA.nxt 1115 57
theorem adN58 : AdWr e L g 1116 := by fam_tac AA.nxt 1116 58
theorem adN59 : AdWr e L g 1117 := by fam_tac AA.nxt 1117 59
theorem adN60 : AdWr e L g 1118 := by fam_tac AA.nxt 1118 60
theorem adN61 : AdWr e L g 1119 := by fam_tac AA.nxt 1119 61
theorem adN62 : AdWr e L g 1120 := by fam_tac AA.nxt 1120 62
theorem adN63 : AdWr e L g 1121 := by fam_tac AA.nxt 1121 63

/-- The `j`-th address of the first block's bias loads (pc `615 + j`). -/
theorem adPre {j : Nat} (h1 : 1 ≤ j) (h2 : j < 64) : AdWr e L g (615 + j) := by
  interval_cases j
  exacts [adP1, adP2, adP3, adP4, adP5, adP6, adP7, adP8, adP9, adP10, adP11, adP12, adP13, adP14,
    adP15, adP16, adP17, adP18, adP19, adP20, adP21, adP22, adP23, adP24, adP25, adP26, adP27,
    adP28, adP29, adP30, adP31, adP32, adP33, adP34, adP35, adP36, adP37, adP38, adP39, adP40,
    adP41, adP42, adP43, adP44, adP45, adP46, adP47, adP48, adP49, adP50, adP51, adP52, adP53,
    adP54, adP55, adP56, adP57, adP58, adP59, adP60, adP61, adP62, adP63]

/-- The `j`-th address of the next block's bias loads (pc `1058 + j`). -/
theorem adNxt {j : Nat} (h1 : 1 ≤ j) (h2 : j < 64) : AdWr e L g (1058 + j) := by
  interval_cases j
  exacts [adN1, adN2, adN3, adN4, adN5, adN6, adN7, adN8, adN9, adN10, adN11, adN12, adN13, adN14,
    adN15, adN16, adN17, adN18, adN19, adN20, adN21, adN22, adN23, adN24, adN25, adN26, adN27,
    adN28, adN29, adN30, adN31, adN32, adN33, adN34, adN35, adN36, adN37, adN38, adN39, adN40,
    adN41, adN42, adN43, adN44, adN45, adN46, adN47, adN48, adN49, adN50, adN51, adN52, adN53,
    adN54, adN55, adN56, adN57, adN58, adN59, adN60, adN61, adN62, adN63]

theorem ad1058 : AdWr e L g 1058 := by
  intro s hpc hs ha hf hT
  obtain ⟨x, h503⟩ := hT .u503 (by decide +kernel)
  have h1957 : s.regs 1957 = _ := hT .c1957 (by decide +kernel)
  simp only [show adNew 1058 = [.nxt 0] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h503, h1957, hpc, PTX.intResult, PTX.DType.intLanes?]
  · refine ⟨rfl, hs, ha, rfl, x, bbN e (g % L.block), ?_, ?_, ?_⟩
    · pcc_read_eval [h503]
    · pcc_read_eval [h1957]
    · pcc_read_eval []
      rw [madw2, sx_mod32, Nat.mul_zero, Nat.add_zero]
      rfl

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end
