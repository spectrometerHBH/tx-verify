-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Core.Async.Tensor.TensorTransfer
public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Machine
public import Core.Async.Tensor.TensorStoreMemory
public import Core.Async.Tensor.TensorMemory
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.TensorIssue
public import Lemmas.Hw.Tensor.TensorMulticast
public import Lemmas.Hw.Tensor.TensorDescriptor
public import Lemmas.Hw.Tensor.TensorTile
public import Lemmas.Hw.Tensor.TensorSwizzle
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.TmemRows
public import Lemmas.Hw.Tcgen05.SharedRow
public import Core.Tc.TcCopy
import Lemmas.Hw.Tensor.BoxWrite
public import Core.Tc.TcMmaSafety
public import Lemmas.Hw.Tcgen05.MmaOperandObservations
public import Lemmas.Hw.Tcgen05.TcMmaSingleLayout
public import Lemmas.Hw.Tcgen05.TcMmaSource
public import Lemmas.Hw.Tcgen05.TcMmaOperands
import Lemmas.V5.NotEvent
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Seg
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
public import Lemmas.Hw.Register.RegisterFrame
public import Lemmas.V5.Core.Tmpl
import Lemmas.Hw.Register.EventRegFrame
import Lemmas.V5.Domain.Trace
public import Lemmas.Hw.Clc.ClcExecution
public import Core.Sync.MatrixExec
import Lemmas.V5.Cert.StaticSafe
import Lemmas.V5.Domain.Ops
import Lemmas.V5.Frame
public import Lemmas.Protocol.Region
public import Lemmas.Exec.Execution.NoBarArrive
public import Core.Tc.TcMmaCollector
import Lemmas.V5.Cert.StaticTc
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.PollV5
public import Lemmas.Exec.Order.GuardSnoc
import Lemmas.V5.SafetyKit
import Lemmas.Hw.Isa.Tmpl
public import Lemmas.Exec.Order.Order
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.BarrierAddr
public import Kernels.FlashMlaSparseDecodeH64.Data.TensorMaps
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Wg0
public import Lemmas.Arith.Real.Exp2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Lemmas.Arith.Real.BlockSums
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
public import Lemmas.Hw.Isa.Rule
public import Lemmas.Exec.Quiet.StoreDrain
public import Lemmas.Hw.Step.CommitOrderExtend
public import Lemmas.Kernel.PlainStep
import Lemmas.V5.Kernel.Next
public import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Regs
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Exhaustive
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.IdleSite
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard5
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.Wg1V5
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertLookup
public import Lemmas.V5.Progress.Warp

public section

/-! # Arithmetic of the roles' 32-bit and 64-bit words -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof

export PTX.V5 (ringUses ringUses_zero ringUses_succ ringUses_here)
export PTX.V5 (arrivals arrivesOn okPolls okPoll)
open PTX
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

/-- A natural-number word used in the role register tables. -/
abbrev W (n : Nat) : BitVec 64 := BitVec.ofNat 64 n

theorem toNat_W {n : Nat} (h : n < 2 ^ 64) : (W n).toNat = n :=
  V5.Arith.toNat_ofNat_of_lt h

theorem r32_W {n : Nat} (h : n < 2 ^ 32) : r32 (W n) = W n :=
  V5.Arith.trunc32_ofNat_lt h

private theorem nonnegativeImmediate {n : Int} (h0 : 0 ≤ n) :
    BitVec.ofInt 64 n = W n.toNat := by
  calc
    BitVec.ofInt 64 n = BitVec.ofInt 64 (n.toNat : Int) :=
      congrArg (BitVec.ofInt 64) (Int.toNat_of_nonneg h0).symm
    _ = W n.toNat := BitVec.ofInt_natCast 64 n.toNat

theorem i32_int {n : Int} (h0 : 0 ≤ n) (hn : n < 2 ^ 31) : i32 n = W n.toNat := by
  change truncBits 32 (BitVec.ofInt 64 n) = W n.toNat
  rw [nonnegativeImmediate h0]
  exact V5.Arith.trunc32_ofNat_lt (by omega)

theorem i32_toNat_int {n : Int} (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    (i32 n).toNat = n.toNat := by
  rw [i32_int h0 hn, toNat_W (by omega)]

theorem i32_W {n : Nat} (h : n < 2 ^ 31) : i32 (n : Int) = W n := by
  change r32 (BitVec.ofInt 64 (n : Int)) = W n
  rw [BitVec.ofInt_natCast, r32_W (by omega)]

theorem add32_W {a b : Nat} (h : a + b < 2 ^ 32) : add32 (W a) (W b) = W (a + b) := by
  change truncBits 32 (r32 (W a) + r32 (W b)) = _
  rw [r32_W (by omega), r32_W (by omega)]
  exact V5.Arith.add_b32_lt h

theorem addi_int {a : Nat} {n : Int} (h0 : 0 ≤ n) (hn : n < 2 ^ 31) (h : a + n.toNat < 2 ^ 32) :
    addi (W a) n = W (a + n.toNat) := by
  change truncBits 32 (r32 (W a) + i32 n) = _
  rw [r32_W (by omega), i32_int h0 hn]
  exact V5.Arith.add_b32_lt h

theorem addi_W {a n : Nat} (hn : n < 2 ^ 31) (h : a + n < 2 ^ 32) :
    addi (W a) (n : Int) = W (a + n) :=
  addi_int (by omega) (by omega) h

theorem addi1_W {a : Nat} (h : a + 1 < 2 ^ 32) : addi (W a) 1 = W (a + 1) :=
  addi_W (by decide) h

theorem sub32_W {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 32) :
    sub32 (W a) (W b) = W (a - b) := by
  change truncBits 32 (r32 (W a) - r32 (W b)) = _
  rw [r32_W ha, r32_W (by omega), V5.Arith.ofNat_sub_ofNat hb (by omega)]
  exact V5.Arith.trunc32_ofNat_lt (by omega)

theorem mul32_W {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : a * b < 2 ^ 32) :
    mul32 (W a) (W b) = W (a * b) := by
  change truncBits 32 (r32 (W a) * r32 (W b)) = _
  rw [r32_W ha, r32_W hb, BitVec.ofNat_mul_ofNat]
  exact V5.Arith.trunc32_ofNat_lt h

theorem mad32_W {a b c : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : a * b + c < 2 ^ 32) : mad32 (W a) (W b) (W c) = W (a * b + c) := by
  change truncBits 32 (r32 (W a) * r32 (W b) + r32 (W c)) = _
  rw [r32_W ha, r32_W hb, r32_W (show c < 2 ^ 32 by omega)]
  exact V5.Arith.mad_b32_lt h

theorem toSigned_W {a : Nat} (h : a < 2 ^ 31) : toSigned 32 (W a) = a :=
  V5.Arith.toSigned_ofNat_of_lt (by decide) h

theorem scmpSigned {c : Cmp} {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    scmp c .s (W a) (W b) = decide (V5.Arith.cmpNat c a b) := by
  change compare c .s 32 (r32 (W a)) (r32 (W b)) = _
  rw [r32_W (by omega), r32_W (by omega), V5.Arith.compare_s, toSigned_W ha, toSigned_W hb]
  cases c <;> simp [V5.Arith.cmpNat, V5.Arith.cmpInt]

theorem scmp_lt_W {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    scmp .lt .s (W a) (W b) = decide (a < b) := scmpSigned ha hb

theorem scmp_ge_W {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    scmp .ge .s (W a) (W b) = decide (b ≤ a) := scmpSigned ha hb

theorem min32_W {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    min32 (W a) (W b) = W (min a b) := by
  change (if scmp .lt .s (W a) (W b) then r32 (W a) else r32 (W b)) = _
  rw [scmp_lt_W ha hb, r32_W (by omega), r32_W (by omega)]
  by_cases h : a < b
  · simp [h, Nat.min_eq_left h.le]
  · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)]

theorem shrs_int {a : Nat} {n : Int} (ha : a < 2 ^ 31) (h0 : 0 ≤ n) (hn : n < 32) :
    shrs (W a) n = W (a / 2 ^ n.toNat) := by
  change truncBits 32 (BitVec.ofInt 64 (toSigned 32 (r32 (W a)) / 2 ^ min (i32 n).toNat 32)) = _
  rw [r32_W (by omega), i32_toNat_int h0 (by omega)]
  exact V5.Arith.shr_s32 ha n.toNat

theorem toNat_shrs_W {a : Nat} (ha : a < 2 ^ 31) {k : Nat} (hk : k < 32) :
    shrs (W a) (k : Int) = W (a / 2 ^ k) :=
  shrs_int ha (by omega) (by omega)

theorem shru_int {a : Nat} {n : Int} (ha : a < 2 ^ 32) (h0 : 0 ≤ n) (hn : n < 32) :
    shru (W a) n = W (a / 2 ^ n.toNat) := by
  simp only [shru, i32_toNat_int h0 (by omega), show ¬ n.toNat ≥ 32 by omega, ↓reduceIte, r32_W ha]
  exact V5.Arith.ofNat_ushiftRight (by omega) n.toNat

theorem scmpi_s_W (c : Cmp) {a : Nat} {n : Int} (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    scmpi c .s (W a) n = scmp c .s (W a) (W n.toNat) := by
  simp only [scmpi, scmp, i32_int h0 hn, r32_W (show n.toNat < 2 ^ 32 by omega)]

private theorem scmpiUnsigned {c : Cmp} {k : IType} {a : Nat} {n : Int}
    (hk : k ≠ .s) (ha : a < 2 ^ 32) (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    scmpi c k (W a) n = decide (V5.Arith.cmpNat c a n.toNat) := by
  change compare c k 32 (r32 (W a)) (i32 n) = _
  rw [r32_W ha, i32_int h0 hn, V5.Arith.compare_unsigned hk,
    toNat_W (by omega), toNat_W (by omega)]

theorem scmpi_eq_b_W {a : Nat} {n : Int} (ha : a < 2 ^ 32) (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    scmpi .eq .b (W a) n = decide (a = n.toNat) := scmpiUnsigned (by decide) ha h0 hn

theorem scmpi_ne_b_W {a : Nat} {n : Int} (ha : a < 2 ^ 32) (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    scmpi .ne .b (W a) n = decide (a ≠ n.toNat) := scmpiUnsigned (by decide) ha h0 hn


theorem scmpiBit {c : Cmp} {a : Nat} {n : Int}
    (ha : a < 2 ^ 32) (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    scmpi c .b (W a) n = decide (V5.Arith.cmpNat c a n.toNat) :=
  scmpiUnsigned (by decide) ha h0 hn

theorem scmpiNatural {c : Cmp} {a : Nat} {n : Int}
    (ha : a < 2 ^ 32) (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    scmpi c .u (W a) n = decide (V5.Arith.cmpNat c a n.toNat) :=
  scmpiUnsigned (by decide) ha h0 hn

theorem scmpBit {c : Cmp} {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    scmp c .b (W a) (W b) = decide (V5.Arith.cmpNat c a b) := by
  change compare c .b 32 (r32 (W a)) (r32 (W b)) = _
  rw [r32_W ha, r32_W hb, V5.Arith.compare_b, toNat_W (by omega), toNat_W (by omega)]

theorem scmpi_gt_neg1_W {a : Nat} (ha : a < 2 ^ 31) : scmpi .gt .s (W a) (-1) = true := by
  change compare .gt .s 32 (r32 (W a)) (i32 (-1)) = true
  rw [r32_W (by omega), V5.Arith.compare_s, toSigned_W ha,
    show toSigned 32 (i32 (-1)) = -1 by decide]
  change decide ((-1 : Int) < (a : Int)) = true
  exact decide_eq_true (by omega)

theorem not32_add_W {n q : Nat} (hq : q < n) (hn : n < 2 ^ 31) :
    add32 (W n) (not32 (W q)) = W (n - 1 - q) := by
  apply BitVec.eq_of_toNat_eq
  simp only [add32, not32, r32, V5.Arith.truncBits_toNat, BitVec.toNat_add,
    BitVec.toNat_not, toNat_W (show q < 2 ^ 64 by omega),
    toNat_W (show n < 2 ^ 64 by omega), toNat_W (show n - 1 - q < 2 ^ 64 by omega)]
  omega
theorem add32_Wm {a b : Nat} :
    add32 (W a) (W b) = W ((a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 32) := by
  change truncBits 32 (truncBits 32 (W a) + truncBits 32 (W b)) = _
  rw [V5.Arith.truncBits_32_ofNat, V5.Arith.truncBits_32_ofNat,
    BitVec.ofNat_add_ofNat, V5.Arith.truncBits_32_ofNat]

theorem sub32_Wm {a b : Nat} :
    sub32 (W a) (W b) = W ((a % 2 ^ 32 + (2 ^ 32 - b % 2 ^ 32)) % 2 ^ 32) := by
  change truncBits 32 (truncBits 32 (W a) - truncBits 32 (W b)) = _
  rw [V5.Arith.truncBits_32_ofNat, V5.Arith.truncBits_32_ofNat]
  exact V5.Arith.truncBits_sub_ofNat (by decide)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

theorem addi_Wm {a : Nat} {n : Int} (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    addi (W a) n = W ((a % 2 ^ 32 + n.toNat) % 2 ^ 32) := by
  change truncBits 32 (truncBits 32 (W a) + truncBits 32 (BitVec.ofInt 64 n)) = _
  rw [nonnegativeImmediate h0, V5.Arith.truncBits_32_ofNat,
    V5.Arith.trunc32_ofNat_lt (show n.toNat < 2 ^ 32 by omega),
    BitVec.ofNat_add_ofNat, V5.Arith.truncBits_32_ofNat]

theorem addi64_eq (x : BitVec 64) {n : Int} (h : 0 ≤ n) : addi64 x n = x + W n.toNat := by
  change truncBits 64 (truncBits 64 x + truncBits 64 (BitVec.ofInt 64 n)) = _
  simp only [V5.Arith.truncBits_64, nonnegativeImmediate h]

theorem add64_W {a b : Nat} : add64 (W a) (W b) = W (a + b) := by
  change truncBits 64 (truncBits 64 (W a) + truncBits 64 (W b)) = _
  simp only [V5.Arith.truncBits_64, BitVec.ofNat_add_ofNat]

theorem shl64_2_W {a : Nat} : shl64 (W a) 2 = W (4 * a) := by
  change truncBits 64 (truncBits 64 (W a) <<< 2) = _
  rw [V5.Arith.truncBits_64, V5.Arith.truncBits_64, V5.Arith.ofNat_shiftLeft]
  rw [Nat.mul_comm]
  rfl

theorem eq_W (x : BitVec 64) : x = W x.toNat := by simp [W]

theorem shl_W {a k : Nat} (hk : k < 32) (h : a * 2 ^ k < 2 ^ 32) :
    shl (W a) (k : Int) = W (a * 2 ^ k) := by
  have hi : (i32 (k : Int)).toNat = k := by
    change (truncBits 32 (BitVec.ofInt 64 (k : Int))).toNat = k
    rw [BitVec.ofInt_natCast, V5.Arith.trunc32_ofNat_lt (by omega)]
    exact V5.Arith.toNat_ofNat_of_lt (by omega)
  have ha : a < 2 ^ 32 := lt_of_le_of_lt (Nat.le_mul_of_pos_right a Nat.one_le_two_pow) h
  simp only [shl, hi, show ¬ k ≥ 32 by omega, ↓reduceIte]
  change truncBits 32 (truncBits 32 (W a) <<< k) = _
  rw [V5.Arith.trunc32_ofNat_lt ha, V5.Arith.shl_b32_lt h]

theorem shl1_W {a : Nat} (h : a * 2 < 2 ^ 32) : shl (W a) 1 = W (a * 2) :=
  shl_W (k := 1) (by decide) h

theorem andi_W_low {a k : Nat} (ha : a < 2 ^ 32) (hk : k < 31) :
    andi (W a) ((2 ^ k - 1 : Nat) : Int) = W (a % 2 ^ k) := by
  have hb : 2 ^ k - 1 < 2 ^ 32 := by
    have := Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) hk
    omega
  change truncBits 32 (W a) &&& truncBits 32 (BitVec.ofInt 64 ((2 ^ k - 1 : Nat) : Int)) = _
  rw [BitVec.ofInt_natCast, V5.Arith.trunc32_ofNat_lt ha, V5.Arith.trunc32_ofNat_lt hb,
    V5.Arith.ofNat_and, Nat.and_two_pow_sub_one_eq_mod]

theorem andi_W_31 {a : Nat} (ha : a < 2 ^ 32) : andi (W a) 31 = W (a % 32) :=
  andi_W_low (k := 5) ha (by decide)

theorem or32_W_64 {a : Nat} (ha : a < 64) : or32 (W a) (W 64) = W (a + 64) := by
  have h : ∀ x < 64, x ||| 64 = x + 64 := by decide
  change truncBits 32 (W a) ||| truncBits 32 (W 64) = _
  rw [V5.Arith.trunc32_ofNat_lt (by omega), V5.Arith.trunc32_ofNat_lt (by decide),
    V5.Arith.ofNat_or, h a ha]

theorem sext_W {a : Nat} (ha : a < 2 ^ 31) : sext (W a) = W a := by
  have h : toSigned 32 (r32 (W a)) = a := by
    rw [r32_W (by omega)]
    exact V5.Arith.toSigned_ofNat_of_lt (by decide) ha
  simp only [sext, cvtIntBits, intSat, intOf, Bool.not_false, ↓reduceIte, h, intBits,
    BitVec.ofInt_natCast, V5.Arith.truncBits_64]

theorem mulWide_u_W {a : Nat} {n : Int} (ha : a < 2 ^ 32) (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    mulWide .u (W a) n = W (a * n.toNat) := by
  change W ((r32 (W a)).toNat * (i32 n).toNat) = _
  rw [r32_W ha, i32_toNat_int h0 hn, V5.Arith.toNat_ofNat_of_lt (by omega)]

theorem mulWideR_s_W {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    mulWideR .s (W a) (W b) = W (a * b) := by
  change truncBits 64 (BitVec.ofInt 64 (toSigned 32 (r32 (W a)) *
    toSigned 32 (r32 (W b)))) = _
  rw [r32_W (by omega), r32_W (by omega),
    V5.Arith.toSigned_ofNat_of_lt (by decide) ha, V5.Arith.toSigned_ofNat_of_lt (by decide) hb,
    ← Nat.cast_mul, BitVec.ofInt_natCast, V5.Arith.truncBits_64]

theorem max32_W {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    max32 (W a) (W b) = W (max a b) := by
  have ha' : toSigned 32 (W a) = a := V5.Arith.toSigned_ofNat_of_lt (by decide) ha
  have hb' : toSigned 32 (W b) = b := V5.Arith.toSigned_ofNat_of_lt (by decide) hb
  have hg : PTX.compare .gt .s 32 (W a) (W b) = decide (b < a) := by
    simp [PTX.compare, ha', hb']
  rw [max32, r32_W (by omega), r32_W (by omega), hg]
  by_cases h : b < a
  · simp [h, Nat.max_eq_left h.le]
  · simp [h, Nat.max_eq_right (Nat.le_of_not_lt h)]

private theorem clearLowSix {a : Nat} (ha : a < 2 ^ 32) :
    a &&& (2 ^ 32 - 64) = a - a % 64 := by
  have hm : 2 ^ 32 - 64 = (2 ^ 26 - 1) <<< 6 := by decide
  have hd : a - a % 64 = (a / 64) <<< 6 := by
    rw [Nat.shiftLeft_eq]
    have h := Nat.div_add_mod a 64
    omega
  rw [hm, hd]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one]
  change (a.testBit i && (_ && _)) = (_ && (a / 2 ^ 6).testBit (i - 6))
  rw [Nat.testBit_div_two_pow]
  by_cases hi : 6 ≤ i
  · rw [Nat.sub_add_cancel hi]
    by_cases hj : i < 32
    · simp [hi, show i - 6 < 26 by omega]
    · have hz : a.testBit i = false := by
        apply Nat.testBit_lt_two_pow
        exact ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [hi, hz]
  · simp [hi]

theorem andi_W_neg64 {a : Nat} (ha : a < 2 ^ 32) : andi (W a) (-64) = W (a - a % 64) := by
  change truncBits 32 (W a) &&& truncBits 32 (BitVec.ofInt 64 (-64)) = _
  rw [V5.Arith.trunc32_ofNat_lt ha,
    show truncBits 32 (BitVec.ofInt 64 (-64)) = W (2 ^ 32 - 64) by decide,
    V5.Arith.ofNat_and, clearLowSix ha]

theorem shl8_W {a : Nat} (h : a * 256 < 2 ^ 32) : shl (W a) 8 = W (256 * a) := by
  rw [Nat.mul_comm 256 a]
  exact shl_W (k := 8) (by decide) h

/-- Normalize natural-number words and comparisons using the V5 arithmetic results. -/
syntax "w32_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| w32_norm $[$loc]?) => `(tactic| w32_norm [] $[$loc]?)
  | `(tactic| w32_norm [$ls,*] $[$loc]?) => `(tactic|
      simp (disch := omega) only [add32_W, addi_W, addi_int, sub32_W, mul32_W, mad32_W,
        min32_W, shrs_int, shru_int, shl8_W, not32_add_W, scmpi_s_W, scmpSigned, scmpBit,
        scmpiBit, scmpiNatural, scmpi_gt_neg1_W, i32_int, r32_W, toNat_W, V5.Arith.cmpNat,
        Int.reduceToNat, Int.toNat_natCast, Nat.reducePow, Nat.reduceDiv, Nat.div_eq_of_lt,
        Nat.zero_div, Nat.add_zero, Nat.zero_add, Bool.true_and, Bool.and_true, $ls,*] $[$loc]?)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

section

public section

/-! # The box origin of a tile access of the query and output maps

A tile load or store through the query map or the output map (`encodeTiled`: extents
`512, 64, s_q, b`, a `64 x 64 x 1 x 1` box) with the origin `(x, 0, q, e)` selects only elements
inside the tensor when `x + 64 ≤ 512`, `q < s_q` and `e < b` (`tile_inBounds`). `BoxOrigin` says an
access has that origin: coordinate `i` of the origin is entry `i` of the list. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX TensorDescriptor

/-- The origin `o` of a tensor access has the coordinates `xs` (missing ones are `0`). -/
@[expose]
def BoxOrigin {n : Nat} (o : Fin (n + 1) → Int) (xs : List Nat) : Prop :=
  ∀ i : Fin (n + 1), o i = ((xs.getD i.val 0 : Nat) : Int)

/-- The first coordinate of an origin of four coordinates. -/
theorem boxOrigin_zero {n : Nat} {o : Fin (n + 1) → Int} {x y z w : Nat}
    (h : BoxOrigin o [x, y, z, w]) : o 0 = x := by
  simpa using h 0

/-- **The coordinate of a slot of a tile access of the query or output map**: the slot at column
`s0`, row `s1` of a box with the origin `(x, 0, q, e)` is at the coordinate `(x + s0, s1, q, e)`. -/
theorem tile_coord {d : Descriptor 3} {base sq b : Nat} {fill : Fill}
    {cls : AllocationClass} {sH sS sB : Nat} (hd : d = encodeTiled base sH sS sB sq b fill cls)
    {org : Fin (3 + 1) → Int} {x q e : Nat} (ho : BoxOrigin org [x, 0, q, e])
    (slot : TensorTransfer.Slot d) :
    slot.1.val < 64 ∧ slot.2.1.val < 64 ∧ slot.2.2.val < 2 ∧
      TensorTransfer.coord d org none slot =
        (![((x + slot.1.val : Nat) : Int), (slot.2.1.val : Int), (q : Int), (e : Int)] :
          Fin (3 + 1) → Int) := by
  subst hd
  have hc : TensorTile.count (encodeTiled base sH sS sB sq b fill cls).box 0 = 64 := by
    simp [encodeTiled, TensorTile.count, TensorTile.step]
  have hr : TensorTile.rows (encodeTiled base sH sS sB sq b fill cls).box = 64 := by
    simp [encodeTiled, TensorTile.rows, TensorTile.rowsOf, TensorTile.count, TensorTile.step]
  have hy : (encodeTiled base sH sS sB sq b fill cls).format.bytes = 2 := by
    simp [encodeTiled, Format.bytes]
  have o0 : org 0 = x := by simpa [List.getD] using ho 0
  have o1 : org 1 = 0 := by simpa [List.getD] using ho 1
  have o2 : org 2 = q := by simpa [List.getD] using ho 2
  have o3 : org 3 = e := by simpa [List.getD] using ho 3
  obtain ⟨⟨s0, hs0'⟩, ⟨s1, hs1'⟩, ⟨s2, hs2⟩⟩ := slot
  have hs0 : s0 < 64 := hc ▸ hs0'
  have hs1 : s1 < 64 := hr ▸ hs1'
  have hq1 : s1 % 64 = s1 := Nat.mod_eq_of_lt hs1
  have hq2 : s1 / 64 = 0 := Nat.div_eq_of_lt hs1
  have hidx : TensorTile.indexOf (encodeTiled base sH sS sB sq b fill cls).box s0 s1 =
      ![s0, s1, 0, 0] := by
    funext i
    fin_cases i <;> simp [TensorTile.indexOf, TensorTile.unflatten, TensorTile.count,
      TensorTile.step, encodeTiled, Fin.cases, hq1, hq2] <;> rfl
  refine ⟨hs0, hs1, by omega, ?_⟩
  funext i
  simp only [TensorTransfer.coord, TensorTile.coord, TensorTransfer.index, hidx]
  fin_cases i <;> simp [TensorTile.step, encodeTiled, o0, o1, o2, o3]

/-- **A tile access of the query or output map with an in-range origin is in bounds.** -/
theorem tile_inBounds {o : Nat} {d : Descriptor o} {base sq b : Nat} {fill : Fill}
    {cls : AllocationClass} {sH sS sB : Nat}
    (hd : (⟨o, d⟩ : Σ n, Descriptor n) = ⟨3, encodeTiled base sH sS sB sq b fill cls⟩)
    {org : Fin (o + 1) → Int} {x q e : Nat} (hx : x + 64 ≤ 512) (hq : q < sq) (he : e < b)
    (ho : BoxOrigin org [x, 0, q, e]) :
    ¬ TensorHasOob d org none := by
  obtain ⟨rfl, hd⟩ := Sigma.mk.inj_iff.mp hd
  cases hd
  have key := tile_coord (base := base) (sq := sq) (b := b) (fill := fill) (cls := cls)
    (sH := sH) (sS := sS) (sB := sB) rfl ho
  rintro ⟨slot, hbad⟩
  apply hbad
  intro axis
  obtain ⟨hs0, hs1, -, hco⟩ := key slot
  rw [hco]
  fin_cases axis <;> simp [geometry, encodeTiled] <;> omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Scalar parameter fields

`p0fields P L` lists the fields loaded from the by-value object `param_0`, with their
little-endian values supplied by the launch contract. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

/-- The scale's bit pattern: the four bytes of `param_0` at offset 28 (`Pre.paramScale` says such a
pattern exists). -/
@[expose]
def scaleBits (L : Launch) : Nat :=
  open Classical in
  if h : ∃ b < 2 ^ 32, ∀ k < 4, L.paramBytes (param "0") (28 + k) = some (leByte b k) then
    Classical.choose h
  else 0

theorem scaleBits_spec {P : Params} {L : Launch} {m : Mem0} (hp : Pre P L m) :
    scaleBits L < 2 ^ 32 ∧
      ∀ k < 4, L.paramBytes (param "0") (28 + k) = some (leByte (scaleBits L) k) := by
  have hex : ∃ b < 2 ^ 32, ∀ k < 4, L.paramBytes (param "0") (28 + k) = some (leByte b k) := by
    obtain ⟨b, hb, hbytes, -⟩ := hp.paramScale
    exact ⟨b, hb, hbytes⟩
  unfold scaleBits
  simp only [hex, dite_true]
  exact Classical.choose_spec hex

/-- The fields of `param_0` the kernel reads: offset, value and byte count. -/
@[expose]
def p0fields (P : Params) (L : Launch) : List (Nat × Nat × Nat) :=
  [(0, P.b, 4), (8, 64, 4), (28, scaleBits L, 4), (36, P.page, 4), (40, P.topk, 4),
    (72, P.indicesBase, 8), (88, P.sinkBase.getD 0, 8),
    (80, P.topkLenBase.getD 0, 8), (96, P.lseBase, 8), (116, P.extraPage, 4),
    (120, P.extra_topk, 4), (136, P.extraIndicesBase, 8), (144, P.extraTopkLenBase.getD 0, 8),
    (164, P.blockStride, 4), (172, P.s_q * P.topk, 4), (176, P.topk, 4),
    (180, P.s_q * 64, 4), (184, 64, 4), (200, P.extraBlockStride, 4),
    (208, P.s_q * P.extra_topk, 4), (212, P.extra_topk, 4)]

/-- Every field of `p0fields` is in the launch's bytes. -/
theorem p0fields_ok {P : Params} {L : Launch} {m : Mem0} (hp : Pre P L m) :
    ∀ f ∈ p0fields P L, ∀ k < f.2.2,
      L.paramBytes (param "0") (f.1 + k) = some (leByte f.2.1 k) := by
  intro f hf k hk
  simp only [p0fields, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hp.paramB k hk
  · exact hp.paramHq k hk
  · simpa [leByte] using (scaleBits_spec hp).2 k hk
  · exact hp.paramPage k hk
  · exact hp.paramTopk k hk
  · exact hp.paramIndices k hk
  · have h := hp.paramSink
    cases hb : P.sinkBase with
    | none => rw [hb] at h; simpa [leByte] using h.1 k hk
    | some x => rw [hb] at h; exact h.1 k hk
  · have h := hp.paramTopkLen
    cases hb : P.topkLenBase with
    | none => rw [hb] at h; simpa [leByte] using h.1 k hk
    | some x => rw [hb] at h; exact h.1 k hk
  · exact hp.paramLse k hk
  · exact hp.paramExtraPage k hk
  · exact hp.paramExtraTopk k hk
  · exact hp.paramExtraIndices k hk
  · have h := hp.paramExtraTopkLen
    cases hb : P.extraTopkLenBase with
    | none => rw [hb] at h; simpa [leByte] using h.1 k hk
    | some x => rw [hb] at h; exact h.1 k hk
  · exact hp.paramStrideKvBlock k hk
  · exact hp.paramStrideIndicesB k hk
  · exact hp.paramStrideIndicesSq k hk
  · exact hp.paramStrideLseB k hk
  · exact hp.paramStrideLseSq k hk
  · exact hp.paramStrideExtraKvBlock k hk
  · exact hp.paramStrideExtraIndicesB k hk
  · exact hp.paramStrideExtraIndicesSq k hk

/-- The little-endian number of the `n` bytes of `x` from byte `k`. -/
@[expose]
def leNat (x : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | k, n + 1 => (leByte x k).toNat + 256 * leNat x (k + 1) n

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

section
public section

/-! # The in-bounds global bytes of the kernel's tensor maps

A tensor load reads, and a tensor store writes, a global byte only for an element inside the
tensor (`readLoc_lookup`, `writeLoc_lookup`: the byte is an address the geometry's `lookup`
returns). For the kernel's maps these addresses are the input formulas of `Pre`: a byte of the
`(b, s_q, 64, 512)` bf16 view (`tiled_in`, Q and O) or of a 528-byte row of a cache (`kv_in`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX TensorDescriptor

/-- **A cache map**: the main cache's map, or the extra cache's when it is on. -/
@[expose]
def KvMap (P : Params) (y : Σ n, Descriptor n) : Prop :=
  y = ⟨1, mapKv P.kvBase P.numBlocks P.blockStride P.kvClass⟩ ∨
    (P.extra_topk ≠ 0 ∧
      y = ⟨1, mapExtraKv P.extraKvBase P.extraNumBlocks P.extraBlockStride P.extraKvClass⟩)

/-- A tensor load's global byte is an in-bounds address of its descriptor's geometry. -/
theorem readLoc_lookup {s : TensorCopy.Spec} {x y k : Nat} {l : Loc}
    (h : TensorCopy.readLoc s x y k = some l) :
    ∃ coord byte addr, TensorAddress.lookup (geometry s.descriptor) coord byte = some addr ∧
      l = ⟨.global, 0, addr⟩ := by
  simp only [TensorCopy.readLoc, TensorTransfer.sourceLoc, TensorTransfer.globalAddress,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨slot, -, addr, ha, rfl⟩ := h
  exact ⟨_, _, addr, ha, rfl⟩

/-- A tensor store's global byte is an in-bounds address of its descriptor's geometry. -/
theorem writeLoc_lookup {s : TensorStore.Spec} {x y k : Nat} {l : Loc}
    (h : TensorStore.writeLoc s x y k = some l) :
    ∃ coord byte addr, TensorAddress.lookup (geometry s.descriptor) coord byte = some addr ∧
      l = ⟨.global, 0, addr⟩ := by
  simp only [TensorStore.writeLoc, TensorStore.destination,
    TensorBox.globalAddress, TensorTransfer.globalAddress, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at h
  obtain ⟨slot, -, addr, ha, rfl⟩ := h
  exact ⟨_, _, addr, ha, rfl⟩

/-- **The coordinates of an in-bounds byte of a tiled map** (Q, O): byte `y < 2` of element
`(e, q, h, t)` of the `(b, s_q, 64, 512)` view at `base`, whose coordinates are `(t, h, q, e)`. -/
theorem tiled_coord {o : Nat} {d : Descriptor o} {base sq b : Nat} {fill : Fill}
    {cls : AllocationClass}
    (hd : (⟨o, d⟩ : Σ n, Descriptor n) =
      ⟨3, encodeTiled base 512 32768 (sq * 32768) sq b fill cls⟩)
    {coord : Fin (o + 1) → Int} {byte addr : Nat}
    (h : TensorAddress.lookup (geometry d) coord byte = some addr) :
    ∃ e : Nat, e < b ∧ ∃ q : Nat, q < sq ∧ ∃ hh : Nat, hh < 64 ∧ ∃ t : Nat, t < 512 ∧
      ∃ y : Nat, y < 2 ∧ coord 0 = t ∧ coord 1 = hh ∧ coord 2 = q ∧ coord 3 = e ∧ byte = y ∧
      addr = base + 2 * (((e * sq + q) * 64 + hh) * 512 + t) + y := by
  obtain ⟨rfl, hd⟩ := Sigma.mk.inj_iff.mp hd
  cases hd
  unfold TensorAddress.lookup at h
  split_ifs at h with hb
  obtain ⟨hc, hy⟩ := hb
  cases h
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  simp only [geometry, encodeTiled, Format.bytes, Matrix.cons_val, Fin.isValue] at h0 h1 h2 h3 hy
  refine ⟨(coord 3).toNat, by omega, (coord 2).toNat, by omega, (coord 1).toNat, by omega,
    (coord 0).toNat, by omega, byte, hy, by omega, by omega, by omega, by omega, rfl, ?_⟩
  simp [TensorAddress.byteAddress, Fin.sum_univ_succ, geometry, encodeTiled, Format.bytes]
  ring

/-- **An in-bounds byte of a tiled map** (Q, O) is byte `y < 2` of element `(e, q, h, t)` of the
`(b, s_q, 64, 512)` view at `base`. -/
theorem tiled_in {o : Nat} {d : Descriptor o} {base sq b : Nat} {fill : Fill}
    {cls : AllocationClass}
    (hd : (⟨o, d⟩ : Σ n, Descriptor n) =
      ⟨3, encodeTiled base 512 32768 (sq * 32768) sq b fill cls⟩)
    {coord : Fin (o + 1) → Int} {byte addr : Nat}
    (h : TensorAddress.lookup (geometry d) coord byte = some addr) :
    ∃ e < b, ∃ q < sq, ∃ hh < 64, ∃ t < 512, ∃ y < 2,
      addr = base + 2 * (((e * sq + q) * 64 + hh) * 512 + t) + y := by
  obtain ⟨e, he, q, hq, hh, hhh, t, ht, y, hy, -, -, -, -, -, ha⟩ := tiled_coord hd h
  exact ⟨e, he, q, hq, hh, hhh, t, ht, y, hy, ha⟩

/-- **An in-bounds byte of a cache map** is byte `y < 528` of row `r` of the cache at `base`. -/
theorem kv_in {o : Nat} {d : Descriptor o} {base nb bs : Nat} {cls : AllocationClass}
    (hd : (⟨o, d⟩ : Σ n, Descriptor n) = ⟨1, encodeKv base nb bs cls⟩)
    {coord : Fin (o + 1) → Int} {byte addr : Nat}
    (h : TensorAddress.lookup (geometry d) coord byte = some addr) :
    ∃ r < nb * (bs / 528), ∃ y < 528, addr = base + r * 528 + y := by
  obtain ⟨rfl, hd⟩ := Sigma.mk.inj_iff.mp hd
  cases hd
  unfold TensorAddress.lookup at h
  split_ifs at h with hb
  obtain ⟨hc, hy⟩ := hb
  cases h
  have h0 := hc 0
  have h1 := hc 1
  simp only [geometry, encodeKv, Format.bytes, Matrix.cons_val, Fin.isValue] at h0 h1 hy
  refine ⟨(coord 1).toNat, by omega, 4 * (coord 0).toNat + byte, by omega, ?_⟩
  simp [TensorAddress.byteAddress, Fin.sum_univ_succ, geometry, encodeKv, Format.bytes]
  ring

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # The tensor loads of the code: unicast, routed, with a valid nonempty descriptor

Every tensor load of the kernel is unicast (a static scan of the decoded code), so it is routed
from its issuing CTA and goes through a map of a valid descriptor whose transfer box is valid and
nonempty (`tensorLoadForm`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX TensorDescriptor

noncomputable section

/-- The four-row form of a valid descriptor is valid. -/
theorem valid_fourRows {o : Nat} {d : Descriptor o} (h : Valid d) : Valid d.fourRows := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, h8, h9, ?_⟩
  · intro i
    simp only [Descriptor.fourRows]
    split_ifs
    · omega
    · exact h5 i
  · intro i
    simp only [Descriptor.fourRows]
    split_ifs
    · omega
    · exact h6 i
  · simpa [Descriptor.fourRows] using h7
  · simpa [Descriptor.fourRows] using h10

/-- A valid descriptor has a nonempty box. -/
theorem bytes_pos {o : Nat} {d : Descriptor o} (h : Valid d) : 0 < TensorTransfer.bytes d := by
  have hstep := effective_step_pos h
  obtain ⟨-, -, -, -, hbox, -⟩ := h
  have count_pos (axis : Fin (o + 1)) : 0 < TensorTile.count d.box axis := by
    apply (TensorTile.index_lt_count_iff d.box axis (hstep axis) 0).mpr
    simpa only [Nat.zero_mul] using (hbox axis).1
  have h0 := count_pos 0
  have h1 := TensorTile.rows_pos count_pos
  have hb := format_bytes_pos d.format
  exact Nat.mul_pos (Nat.mul_pos h0 h1) hb

/-- The transfer descriptor of a mode of a valid descriptor is valid. -/
theorem valid_transfer {o : Nat} {d : Descriptor o} (lm : TensorMode) (h : Valid d) :
    Valid (lm.transfer d) := by
  cases lm
  · exact h
  · exact valid_fourRows h

private def multicastLoad : Op → Bool
  | .cpTensor _ _ _ _ _ _ _ _ (some _) _ _ => true
  | _ => false

private theorem noMulticastCode :
    kernel.code.all (fun i => !multicastLoad i.op) = true := by
  decide +kernel

private theorem unicastRoute {A : List Assumption} {l : Launch}
    {g pc dst mb addr : Nat} {t : TState} {ca group : Bool} {off mbarOff : Int}
    {map : Opnd} {coord : List Opnd} {mode : TensorMode} {policy : Option Opnd}
    {sp : TensorCopy.Spec} {o : Option TState}
    (hf : Fires pc (eventTmpl A l g t
        (.cpTensor ca group dst off map coord mb mbarOff none mode policy))
      ⟨pc, .tensorIssue addr sp⟩ o) :
    TensorCopy.RoutingOk l (g / l.block) sp ∧ Valid sp.descriptor := by
  have hcopy := tensorIssueCopy hf rfl
  obtain ⟨-, -, d, -, hv, hdesc, -⟩ := tensorLoadCopy_ok hcopy
  refine ⟨?_, hdesc ▸ valid_transfer mode hv⟩
  change Fires pc (tensorTmpl l g t
    (.cpTensor ca group dst off map coord mb mbarOff none mode policy)) _ _ at hf
  simp only [tensorTmpl, ofExec, bind, Except.bind, pure, Except.pure] at hf
  rcases hp : cachePolicyRead l g t policy with fault | success
  · simp [hp, Fires] at hf
  rcases hc : tensorLoadCopy l g t ca group dst off map coord mb mbarOff mode with fault | ⟨a, s⟩
  · simp [hp, hc, Fires] at hf
  by_cases hr : TensorRoute l (g / l.block) s.clusterAddress s.group s.sharedBase s.mbar
  · simp [hp, hc, hr, Fires] at hf
    obtain ⟨⟨_, hSpec⟩, _⟩ := hf
    rw [hSpec]
    exact hr
  · simp [hp, hc, hr, Fires, throw, throwThe, MonadExceptOf.throw] at hf

/-- **Every tensor load is routed, with a valid nonempty descriptor.** -/
theorem tensorLoadForm {A : List Assumption} {l : Launch} {m : Mem0} {X : Execution}
    (hX : Consistent l kernel A m X) {i : EvId} {addr : Nat} {s : TensorCopy.Spec}
    (hTensor : X.TensorIssue i addr s) :
    TensorCopy.RoutingOk l (i.1 / l.block) s ∧ Valid s.descriptor ∧
      0 < TensorTransfer.bytes s.descriptor := by
  obtain ⟨pc, he⟩ := hTensor
  rcases get_source hX he with ⟨_, hu⟩ | ⟨_, ins, _, _, hCode, hf⟩
  · cases hu
  have h : V5.EventInClass (V5.opEventClass ins.op) (.tensorIssue addr s) :=
    V5.fires_eventClass hf
  have hClass : V5.opEventClass ins.op = .tensorIssue := by
    cases hOp : V5.opEventClass ins.op <;> simp_all [V5.EventInClass]
  have hn := List.all_eq_true.mp noMulticastCode ins (List.mem_of_getElem? hCode)
  cases hOp : ins.op <;> simp only [hOp, V5.opEventClass] at hClass
  all_goals try (first | contradiction | (split at hClass <;> contradiction))
  rename_i ca group dst off map coord mb moff mask mode policy
  cases mask with
  | none =>
    rw [hOp] at hf
    obtain ⟨hr, hv⟩ := unicastRoute hf
    exact ⟨hr, hv, bytes_pos hv⟩
  | some mask => simp [hOp, multicastLoad] at hn

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # A tensor load whose operands pass the checks is no undefined behaviour

-- domain: consistent

`tensorLoadCopy_of`: the copy of a unicast tensor load from the results of its operand checks
(map, destination, barrier, coordinates, box alignment); `route_self`: a CTA's own shared words
are routed in a launch of one-CTA clusters; `tensor_nonub`: with them the issue event is no
fault. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- **The copy of a tensor load from its operand checks.** -/
theorem tensorLoadCopy_of {t : TState} {ca gt : Bool} {dst mb : Nat} {off moff : Int}
    {map : Opnd} {cs : List Opnd} {lm : TensorMode} {a outer : Nat}
    {d : TensorDescriptor.Descriptor outer} {dl ml : Loc} {vs : List (BitVec 64)}
    (hmap : tensorMap L g t map cs lm = .ok (a, ⟨outer, d⟩))
    (hdst : sharedEffAddr L g t ca dst off = .ok dl) (h128 : dl.addr % 128 = 0)
    (hmb : (if ca then mbarClusterLoc L g t mb moff else PTX.mbarLoc L g t mb moff) = .ok ml)
    (hvs : cs.mapM (readBits L g t 32) = .ok vs)
    (hba : TensorDescriptor.BoxAligned (lm.transfer d)
      (fun axis : Fin (outer + 1) => (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt)) :
    tensorLoadCopy L g t ca gt dst off map cs mb moff lm = .ok (a,
      ⟨⟨outer, lm.transfer d,
        fun axis : Fin (outer + 1) => (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt, dl,
        lm.rowCoordinates fun j : Fin 4 => (BitVec.ofNat 32 (vs.getD (j.val + 1) 0).toNat).toInt⟩,
        ml, ca, if gt then CtaGroup.two else CtaGroup.one⟩) := by
  unfold tensorLoadCopy
  cases ca <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at hmb hdst ⊢ <;>
    simp only [bind, Except.bind, pure, Except.pure, hmap, hdst, h128, hmb, hvs, ↓reduceIte,
      requireBoxAligned, hba]

/-- A CTA's own shared words are routed in a launch of one-CTA clusters. -/
theorem route_self (hp : Pre P L m) {c a b : Nat} {ca : Bool} (hc : c < L.grid) :
    TensorRoute L c ca .one ⟨.shared, c, a⟩ ⟨.shared, c, b⟩ := by
  refine ⟨hp.launchValid.1, rfl, rfl, ⟨hc, hc, rfl⟩, ⟨hc, hc, rfl⟩, fun _ => ⟨rfl, rfl⟩,
    ⟨⟨hc, hc, rfl⟩, ?_⟩⟩
  simp [Launch.ctaGroupRanks, CtaGroup.size]

/-- **A unicast tensor load that passes its checks is no fault.** -/
theorem tensor_nonub {A : List Assumption} {t : TState} {ca gt : Bool} {dst mb : Nat}
    {off moff : Int} {map : Opnd} {cs : List Opnd} {lm : TensorMode} {pol : Option Opnd}
    {pc : Nat} {e : Event} {o : Option TState} {a : Nat} {s : TensorCopy.Spec}
    (hpol : cachePolicyRead L g t pol = .ok ())
    (hc : tensorLoadCopy L g t ca gt dst off map cs mb moff lm = .ok (a, s))
    (hr : TensorRoute L (g / L.block) s.clusterAddress s.group s.sharedBase s.mbar)
    (hf : Fires pc (eventTmpl A L g t (.cpTensor ca gt dst off map cs mb moff none lm pol)) e o) :
    ∀ f, e.kind ≠ .ub f := by
  have hf' : Fires pc (tensorTmpl L g t (.cpTensor ca gt dst off map cs mb moff none lm pol)) e
      o := hf
  simp only [tensorTmpl, ofExec, bind, Except.bind, pure, Except.pure, hpol, hc, hr,
    ↓reduceIte, Fires] at hf'
  rw [hf'.1]
  intro f h
  cases h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: complete
public section

/-! # The box of a gather4 load of a cache map

A gather4 load through a cache map (`encodeKv`, 132 words of 528-byte rows, a 144-word by one-row
box, four rows) copies, for slot `(x, y, z)` (column `x < 144`, box row `y < 4`, byte `z < 4`), the
word of tensor row `rows y`, column `origin 0 + x`, to the shared byte `576 y + 4 x + z` after its
base. The element is in the tensor when the column is below 132 and the row is below the map's
rows (`globalAddress`: byte `4 x + z` of row `r` is at `base + 528 r + 4 x + z`), and a row of
`-1` is outside it (`invalidAddress`, the zero fill). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.GatherBox
open PTX TensorDescriptor

noncomputable section

/-- A gather tile covers four rows of the selected cache. -/
@[expose]
def box (base blocks stride : Nat) (cls : AllocationClass) (dst : Loc) (origin : Fin 2 → Int)
    (rows : Option (Fin 4 → Int)) : TensorBox :=
  ⟨1, (encodeKv base blocks stride cls).fourRows, origin, dst, rows⟩

theorem shape (base blocks stride : Nat) (cls : AllocationClass) :
    let d := (encodeKv base blocks stride cls).fourRows
    TensorTile.count d.box 0 = 144 ∧ TensorTile.rows d.box = 4 ∧ d.format.bytes = 4 := by
  norm_num [encodeKv, Descriptor.fourRows, TensorTile.count, TensorTile.step, TensorTile.rows,
    TensorTile.rowsOf, Fin.cases, Format.bytes]

/-- The slot of column `x`, box row `row` and byte `b`. -/
@[expose]
def slot (base blocks stride : Nat) (cls : AllocationClass) (row : Fin 4) (x : Fin 144)
    (b : Fin 4) : TensorTransfer.Slot (encodeKv base blocks stride cls).fourRows :=
  have hs := shape base blocks stride cls
  ⟨⟨x.val, by rw [hs.1]; exact x.isLt⟩,
    ⟨row.val, by rw [hs.2.1]; exact row.isLt⟩,
    ⟨b.val, by rw [hs.2.2]; exact b.isLt⟩⟩

theorem slotAt (base blocks stride : Nat) (cls : AllocationClass) (row : Fin 4) (x : Fin 144)
    (b : Fin 4) :
    TensorTransfer.slotAt (encodeKv base blocks stride cls).fourRows x.val row.val b.val =
      some (slot base blocks stride cls row x b) := by
  obtain ⟨hx, hr, hb⟩ := shape base blocks stride cls
  unfold TensorTransfer.slotAt
  simp only [hx, hr, hb, x.isLt, row.isLt, b.isLt, dite_eq_left]
  rfl

private theorem coords {base blocks stride : Nat} {cls : AllocationClass} (dst : Loc)
    (o : Fin 2 → Int) (rows : Fin 4 → Int) (row : Fin 4) (x : Fin 144) (b : Fin 4) :
    let t := box base blocks stride cls dst o (some rows)
    TensorTransfer.coord t.descriptor t.origin t.rows (slot base blocks stride cls row x b) =
      ![o 0 + (x.val : Int), rows row] := by
  funext i
  have hmod : row.val % 4 = row.val := Nat.mod_eq_of_lt row.isLt
  fin_cases i <;> simp [box, TensorTransfer.coord, slot, hmod]

/-- **A selected element's global byte**: the origin's column is `0`, the row `rows row` is the
row `r` of the cache, the column is below 132. -/
theorem globalAddress {base blocks stride : Nat} {cls : AllocationClass} (dst : Loc)
    (o : Fin 2 → Int) (rows : Fin 4 → Int) (row : Fin 4) (x : Fin 144) (b : Fin 4)
    (ho : o 0 = 0) {r : Nat} (hr : rows row = r) (hrow : r < blocks * (stride / 528))
    (hx : x.val < 132) :
    (box base blocks stride cls dst o (some rows)).globalAddress
        (slot base blocks stride cls row x b) = some (base + r * 528 + 4 * x.val + b.val) := by
  unfold TensorBox.globalAddress TensorTransfer.globalAddress
  rw [coords, ho, hr]
  let geom := geometry (encodeKv base blocks stride cls).fourRows
  let c : Fin 2 → Int := ![0 + (x.val : Int), r]
  have hin : TensorAddress.InBounds geom c := by
    intro i
    fin_cases i <;> simp [geom, c, geometry, encodeKv, Descriptor.fourRows, hx]
    exact_mod_cast hrow
  have hb : b.val < geom.elementBytes := b.isLt
  change TensorAddress.lookup geom c b.val = _
  rw [TensorAddress.lookup, ite_eq_left ⟨hin, hb⟩]
  congr 1
  simp [TensorAddress.byteAddress, geometry, geom, c, encodeKv, Descriptor.fourRows,
    Fin.sum_univ_succ, Fin.cases, Format.bytes]
  omega

/-- **A row `-1` has no global byte**: the slot is the map's fill. -/
theorem invalidAddress {base blocks stride : Nat} {cls : AllocationClass} (dst : Loc)
    (o : Fin 2 → Int) (rows : Fin 4 → Int) (row : Fin 4) (x : Fin 144) (b : Fin 4)
    (hr : rows row = -1) :
    (box base blocks stride cls dst o (some rows)).globalAddress
        (slot base blocks stride cls row x b) = none := by
  unfold TensorBox.globalAddress TensorTransfer.globalAddress
  rw [coords]
  unfold TensorAddress.lookup
  apply ite_eq_right
  intro hh
  have hrow := hh.1 (1 : Fin 2)
  simp [hr] at hrow

/-- **The shared byte of a slot**: a 576-byte row pitch, no swizzle. -/
theorem sharedLoc {base blocks stride : Nat} {cls : AllocationClass} (dst : Loc)
    (o : Fin 2 → Int) (rows : Option (Fin 4 → Int)) (row : Fin 4) (x : Fin 144) (b : Fin 4) :
    (box base blocks stride cls dst o rows).sharedLoc (slot base blocks stride cls row x b) =
      dst.at (576 * row.val + 4 * x.val + b.val) := by
  have hp : TensorTile.rowBytes (encodeKv base blocks stride cls).fourRows.box 4 .none = 576 := by
    simp only [TensorTile.rowBytes, (shape base blocks stride cls).1]
    rfl
  unfold TensorBox.sharedLoc TensorTile.sharedByte TensorTile.linearByte
  change { dst with addr := dst.addr + (TensorSwizzle.offset .none dst.addr
    (row.val * TensorTile.rowBytes (encodeKv base blocks stride cls).fourRows.box 4 .none
      + x.val * 4 + b.val)) } = _
  rw [TensorSwizzle.offset_none, hp]
  simp only [Loc.at]
  congr 1
  omega

/-- **The canonical box of a gather spec**: a box of the cache map `encodeKv` is `box` of its own
origin and rows. -/
theorem canonicalBox {s : TensorBox} {base blocks stride : Nat} {cls : AllocationClass}
    (hd : (⟨s.outer, s.descriptor⟩ : Σ outer, Descriptor outer) =
      ⟨1, (encodeKv base blocks stride cls).fourRows⟩) :
    ∃ o : Fin 2 → Int, s = box base blocks stride cls s.sharedBase o s.rows := by
  rcases s with ⟨outer, descriptor, origin, dst, rows'⟩
  obtain ⟨ho, hd⟩ := Sigma.mk.inj hd
  dsimp only at ho hd
  subst outer
  have he := eq_of_heq hd
  subst descriptor
  exact ⟨origin, rfl⟩

/-! ### The same for a gather spec -/

section Spec
variable {base blocks stride : Nat} {cls : AllocationClass} {s : TensorCopy.Spec}

/-- **The shared byte of a slot of a gather spec**. -/
theorem spec_writeLoc
    (hD : (⟨s.outer, s.descriptor⟩ : Σ n, Descriptor n) =
      ⟨1, (encodeKv base blocks stride cls).fourRows⟩)
    {x y z : Nat} (hx : x < 144) (hy : y < 4) (hz : z < 4) :
    TensorCopy.writeLoc s x y z = some (s.sharedBase.at (576 * y + 4 * x + z)) := by
  rcases s with ⟨⟨outer, desc, origin, dst, rows'⟩, mbar, ca, grp⟩
  obtain ⟨ho, hd⟩ := Sigma.mk.inj hD
  dsimp only at ho hd ⊢
  subst ho
  have := eq_of_heq hd
  subst this
  unfold TensorCopy.writeLoc
  have h1 := slotAt base blocks stride cls ⟨y, hy⟩ ⟨x, hx⟩ ⟨z, hz⟩
  have h2 := sharedLoc (base := base) (blocks := blocks) (stride := stride) (cls := cls) dst
    origin rows' ⟨y, hy⟩ ⟨x, hx⟩ ⟨z, hz⟩
  simp only at h1 h2
  rw [h1]
  exact congrArg some h2

/-- **A slot with a selected row has the cache byte as its source.** -/
theorem spec_source_global
    (hD : (⟨s.outer, s.descriptor⟩ : Σ n, Descriptor n) =
      ⟨1, (encodeKv base blocks stride cls).fourRows⟩)
    {ys : Fin 4 → Int} (hr : s.rows = some ys) (h0 : s.origin 0 = 0) {x y z r : Nat}
    (hx : x < 132) (hy : y < 4) (hz : z < 4) (hrow : ys ⟨y, hy⟩ = r)
    (hrng : r < blocks * (stride / 528)) :
    ∃ slot, TensorTransfer.slotAt s.descriptor x y z = some slot ∧
      TensorCopy.source s slot = .global (base + r * 528 + 4 * x + z) := by
  rcases s with ⟨⟨outer, desc, origin, dst, rows'⟩, mbar, ca, grp⟩
  obtain ⟨ho, hd⟩ := Sigma.mk.inj hD
  dsimp only at ho hd hr h0 ⊢
  subst ho
  have := eq_of_heq hd
  subst this
  subst hr
  refine ⟨slot base blocks stride cls ⟨y, hy⟩ ⟨x, by omega⟩ ⟨z, hz⟩,
    slotAt base blocks stride cls ⟨y, hy⟩ ⟨x, by omega⟩ ⟨z, hz⟩, ?_⟩
  have h := globalAddress (base := base) (blocks := blocks) (stride := stride) (cls := cls) dst
    origin ys ⟨y, hy⟩ ⟨x, by omega⟩ ⟨z, hz⟩ h0 hrow hrng hx
  change (match (box base blocks stride cls dst origin (some ys)).globalAddress
    (slot base blocks stride cls ⟨y, hy⟩ ⟨x, by omega⟩ ⟨z, hz⟩) with
    | some address => TensorTransfer.Source.global address
    | none => _) = _
  rw [h]

/-- **A slot with the row word `-1` has the zero fill as its source.** -/
theorem spec_source_fill
    (hD : (⟨s.outer, s.descriptor⟩ : Σ n, Descriptor n) =
      ⟨1, (encodeKv base blocks stride cls).fourRows⟩)
    {ys : Fin 4 → Int} (hr : s.rows = some ys) {x y z : Nat}
    (hx : x < 144) (hy : y < 4) (hz : z < 4) (hrow : ys ⟨y, hy⟩ = -1) :
    ∃ slot, TensorTransfer.slotAt s.descriptor x y z = some slot ∧
      TensorCopy.source s slot = .fill .zero .u32 z := by
  rcases s with ⟨⟨outer, desc, origin, dst, rows'⟩, mbar, ca, grp⟩
  obtain ⟨ho, hd⟩ := Sigma.mk.inj hD
  dsimp only at ho hd hr ⊢
  subst ho
  have := eq_of_heq hd
  subst this
  subst hr
  refine ⟨slot base blocks stride cls ⟨y, hy⟩ ⟨x, hx⟩ ⟨z, hz⟩,
    slotAt base blocks stride cls ⟨y, hy⟩ ⟨x, hx⟩ ⟨z, hz⟩, ?_⟩
  have h := invalidAddress (base := base) (blocks := blocks) (stride := stride) (cls := cls) dst
    origin ys ⟨y, hy⟩ ⟨x, hx⟩ ⟨z, hz⟩ hrow
  change (match (box base blocks stride cls dst origin (some ys)).globalAddress
    (slot base blocks stride cls ⟨y, hy⟩ ⟨x, hx⟩ ⟨z, hz⟩) with
    | some address => TensorTransfer.Source.global address
    | none => TensorTransfer.Source.fill _ _ _) = _
  rw [h]
  rfl

/-- **The fill of a gather spec is the zero of `.u32`.** -/
theorem spec_fill
    (hD : (⟨s.outer, s.descriptor⟩ : Σ n, Descriptor n) =
      ⟨1, (encodeKv base blocks stride cls).fourRows⟩) :
    s.descriptor.fill = .zero ∧ s.descriptor.format = .u32 := by
  rcases s with ⟨⟨outer, desc, origin, dst, rows'⟩, mbar, ca, grp⟩
  obtain ⟨ho, hd⟩ := Sigma.mk.inj hD
  dsimp only at ho hd ⊢
  subst ho
  have := eq_of_heq hd
  subst this
  exact ⟨rfl, rfl⟩

end Spec

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.GatherBox
end
end

section
public section

/-! # The shared bytes the MMA warp's operations read

Pure geometry of the MMA warp's shared operands. The descriptors the code builds, from a tile's
first byte `B` (a multiple of 128):

* `keyDesc B k`: QK MMA `k`'s B (and copy `k`'s source): K-major, 128-byte swizzle, start
  `B + 16 qkDelta k`; its bytes lie in `[B, B + 65536)` (`key_foot`, `copy_foot`);
* `valueDesc B k`: PV MMA `k`'s B: MN-major (the PV word transposes B), 128-byte swizzle, leading
  offset 8192, start `B + 16 pvDelta k`; its bytes lie in `[B, B + 65536)` (`value_foot`);
* `probDesc B k`: PV MMA `k`'s A (the P tile): K-major, no swizzle, leading offset 1024, stride
  128, start `B + 2048 (k / 2)`; its bytes lie in `[B, B + 8192)` (`prob_foot`);
* a QK MMA reads no A byte from shared memory (`tmemA_none`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
open PTX

/-- The descriptor offsets (in 16-byte units) of QK MMA `k`'s B and of PV MMA `k`'s B. -/
@[expose]
def qkDelta (k : Nat) : Nat := 1024 * (k / 4) + 2 * (k % 4)
@[expose]
def pvDelta (k : Nat) : Nat := 128 * (k / 2) + 2048 * (k % 2)

/-- The decoded QK and PV instruction descriptors. -/
@[expose]
def qkD : TcMma.Descriptor :=
  { group := .one, kind := .f16 .bf16 .f32, m := 64, n := 128, negateA := false,
    negateB := false, transposeA := false, transposeB := false, ws := true }
@[expose]
def pvD : TcMma.Descriptor :=
  { group := .one, kind := .f16 .bf16 .f32, m := 64, n := 256, negateA := false,
    negateB := false, transposeA := false, transposeB := true, ws := true }

theorem qkD_eq {d : TcMma.Descriptor} (h : TcMma.decode .one true .f16 TmemRow.qkIdesc = some d) :
    d = qkD := by
  have : TcMma.decode .one true .f16 TmemRow.qkIdesc = some qkD := by decide
  rw [this] at h
  exact (Option.some.inj h).symm

theorem pvD_eq {d : TcMma.Descriptor} (h : TcMma.decode .one true .f16 TmemRow.pvIdesc = some d) :
    d = pvD := by
  have : TcMma.decode .one true .f16 TmemRow.pvIdesc = some pvD := by decide
  rw [this] at h
  exact (Option.some.inj h).symm

theorem qkD_valid : TcMma.Valid qkD := by decide
theorem pvD_valid : TcMma.Valid pvD := by decide

/-- The shared descriptors the code builds. -/
@[expose]
def keyDesc (B k : Nat) : TcShared.Descriptor :=
  ⟨B + 16 * qkDelta k, 16, 1024, 0, false, false, .b128⟩
@[expose]
def valueDesc (B k : Nat) : TcShared.Descriptor :=
  ⟨B + 16 * pvDelta k, 8192, 1024, 0, false, false, .b128⟩
@[expose]
def probDesc (B k : Nat) : TcShared.Descriptor :=
  ⟨B + 2048 * (k / 2), 1024, 128, 0, false, false, .none⟩

/-- A row's bound from its 128-byte row. -/
private theorem row_bound {B a x n : Nat} (hB : B % 128 = 0) (h : a / 128 = x / 128)
    (hlo : B ≤ x) (hhi : x < B + n) (hn : n % 128 = 0) : B ≤ a ∧ a < B + n := by
  omega

/-- **QK MMA `k`'s B bytes lie in `[B, B + 65536)`** of the low CTA. -/
theorem key_foot {s : TcMma.OperandSpec} (hD : s.descriptor = qkD) {B k : Nat}
    (hB : B % 128 = 0) (hk : k < 16) (hs : s.b = keyDesc B k) {idx : Nat} {l : Loc}
    (h : s.byteLoc .b idx = some l) :
    l.space = .shared ∧ l.cta = s.lowCta ∧ B ≤ l.addr ∧ l.addr < B + 65536 := by
  unfold TcMma.OperandSpec.byteLoc at h
  simp only [hD, qkD, TcMma.Operand.extent, TcMma.Operand.major, CtaGroup.size, hs,
    TcMma.Kind.k, TcMma.Kind.width] at h
  have hv := qkD_valid
  simp only [qkD] at hv
  simp [hv] at h
  obtain ⟨hrow, h⟩ := h
  obtain ⟨a, hba, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := (Option.some.inj h).symm
  have h1 := TcShared.byteAddress_b128_row rfl hba
  simp only [TcShared.linear, TcShared.Swizzle.sectors, keyDesc, qkDelta, reduceCtorEq,
    ↓reduceIte] at h1
  refine ⟨rfl, by simp [hrow], ?_⟩
  exact row_bound hB h1 (by omega) (by omega) (by decide)

/-- **PV MMA `k`'s B bytes lie in `[B, B + 65536)`** of the low CTA. -/
theorem value_foot {s : TcMma.OperandSpec} (hD : s.descriptor = pvD) {B k : Nat}
    (hB : B % 128 = 0) (hk : k < 8) (hs : s.b = valueDesc B k) {idx : Nat} {l : Loc}
    (h : s.byteLoc .b idx = some l) :
    l.space = .shared ∧ l.cta = s.lowCta ∧ B ≤ l.addr ∧ l.addr < B + 65536 := by
  unfold TcMma.OperandSpec.byteLoc at h
  simp only [hD, pvD, TcMma.Operand.extent, TcMma.Operand.major, CtaGroup.size, hs,
    TcMma.Kind.k, TcMma.Kind.width] at h
  have hv := pvD_valid
  simp only [pvD] at hv
  simp [hv] at h
  obtain ⟨hrow, h⟩ := h
  obtain ⟨a, hba, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := (Option.some.inj h).symm
  have h1 := TcShared.byteAddress_b128_row rfl hba
  simp only [TcShared.linear, TcShared.Swizzle.sectors, valueDesc, pvDelta, reduceCtorEq,
    ↓reduceIte] at h1
  refine ⟨rfl, by simp [hrow], ?_⟩
  exact row_bound hB h1 (by omega) (by omega) (by decide)

/-- **PV MMA `k`'s A bytes (the P tile) lie in `[B, B + 8192)`** of the low or high CTA. -/
theorem prob_foot {s : TcMma.OperandSpec} (hD : s.descriptor = pvD) {B k : Nat}
    (hk : k < 8) (hs : s.a = probDesc B k) (haT : s.aTmem = none) {idx : Nat} {l : Loc}
    (h : s.byteLoc .a idx = some l) :
    l.space = .shared ∧ (l.cta = s.lowCta ∨ l.cta = s.highCta) ∧ B ≤ l.addr ∧
      l.addr < B + 8192 := by
  unfold TcMma.OperandSpec.byteLoc at h
  simp only [hD, pvD, TcMma.Operand.extent, TcMma.Operand.major, CtaGroup.size, hs, haT,
    TcMma.Kind.k, TcMma.Kind.width] at h
  have hv := pvD_valid
  simp only [pvD] at hv
  simp [hv] at h
  obtain ⟨hrow, h⟩ := h
  obtain ⟨a, hba, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := (Option.some.inj h).symm
  have h1 := TcShared.byteAddress_none_eq rfl hba
  simp only [TcShared.linear, TcShared.Swizzle.sectors, probDesc, ↓reduceIte] at h1
  refine ⟨rfl, by split <;> simp, ?_⟩
  show B ≤ a ∧ a < B + 8192
  omega

/-- **An MMA with A in Tensor Memory reads no A byte from shared memory.** -/
theorem tmemA_none {s : TcMma.OperandSpec} {a : Nat} (haT : s.aTmem = some a) (idx : Nat) :
    s.byteLoc .a idx = none := by
  unfold TcMma.OperandSpec.byteLoc
  simp [haT]

/-- **Copy `k`'s source bytes lie in `[B, B + 65536)`** of the copying CTA. -/
theorem copy_foot {B k cta idx : Nat} (hB : B % 128 = 0) (hk : k < 16) {l : Loc}
    (h : TcCopy.byteLoc .s128x256b (keyDesc B k) cta idx = some l) :
    l.space = .shared ∧ l.cta = cta ∧ B ≤ l.addr ∧ l.addr < B + 65536 := by
  unfold TcCopy.byteLoc at h
  split at h
  · rename_i hi
    obtain ⟨a, hba, rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 := TcShared.byteAddress_b128_row rfl hba
    simp only [TcShared.linear, TcShared.Swizzle.sectors, keyDesc, qkDelta, reduceCtorEq,
      ↓reduceIte, TcCpShape.sourceBytes, TcCpShape.rowBytes, TcCpShape.rows] at h1 hi
    refine ⟨rfl, rfl, ?_⟩
    exact row_bound hB h1 (by omega) (by omega) (by decide)
  · cases h

/-! ### Decoding the descriptor words -/

/-- A descriptor word's start field added to a word with start field 0. -/
theorem decode_start_add {n x : Nat} {d : TcShared.Descriptor}
    (hn : n < 2 ^ 15) (hx : x % 2 ^ 15 = 0) (hb : x + 2 ^ 15 ≤ 2 ^ 64)
    (hd : TcShared.decode x = some d) :
    TcShared.decode (n + x) = some { d with start := 16 * n } := by
  have hlo : (n + x) % 2 ^ 15 = n := by omega
  have hbase : (n + x) / 2 ^ 15 = x / 2 ^ 15 := by omega
  have hfld (s : Nat) (hs : 15 ≤ s) : (n + x) / 2 ^ s = x / 2 ^ s := by
    have he : 2 ^ s = 2 ^ 15 * 2 ^ (s - 15) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hs]
    rw [he, ← Nat.div_div_eq_div_mul, hbase, Nat.div_div_eq_div_mul]
  have hn64 : n + x < 2 ^ 64 := by omega
  have hx64 : x < 2 ^ 64 := by omega
  have he : TcShared.decode (n + x) =
      (TcShared.decode x).map (fun d => { d with start := 16 * n }) := by
    unfold TcShared.decode
    simp only [hfld 61 (by decide), hfld 15 (by decide), hfld 31 (by decide),
      hfld 46 (by decide), hfld 54 (by decide), hfld 16 (by decide), hfld 32 (by decide),
      hfld 49 (by decide), hfld 52 (by decide), hfld 53 (by decide),
      hlo, hn64, hx64, true_and]
    split
    · rfl
    · split <;> simp [Nat.mul_comm n 16]
  rw [he, hd]
  rfl

/-- The high constants of the key (and query copy), value and P descriptor words. -/
abbrev keyHi : Nat := 4611756662049538048
abbrev valueHi : Nat := 4611756662083026944
abbrev probHi : Nat := 70403108110336

theorem decode_key {n : Nat} (hn : n < 2 ^ 15) :
    TcShared.decode (n + keyHi) = some ⟨16 * n, 16, 1024, 0, false, false, .b128⟩ :=
  decode_start_add (d := ⟨0, 16, 1024, 0, false, false, .b128⟩) hn (by decide) (by decide)
    (by decide)

theorem decode_value {n : Nat} (hn : n < 2 ^ 15) :
    TcShared.decode (n + valueHi) = some ⟨16 * n, 8192, 1024, 0, false, false, .b128⟩ :=
  decode_start_add (d := ⟨0, 8192, 1024, 0, false, false, .b128⟩) hn (by decide) (by decide)
    (by decide)

theorem decode_prob {n : Nat} (hn : n < 2 ^ 15) :
    TcShared.decode (n + probHi) = some ⟨16 * n, 1024, 128, 0, false, false, .none⟩ :=
  decode_start_add (d := ⟨0, 1024, 128, 0, false, false, .none⟩) hn (by decide) (by decide)
    (by decide)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
end
end

section
public section

/-! # The geometry of the query tile

The eight query loads of the MMA lane (load `a` has box origin `(64 a, 0, q, e)`) write the 128-byte
swizzled box of 64 heads by 64 features at `S + 8192 a` (`q_writeLoc`), and read the bytes
`2 · element + z` of the contiguous `(b, s_q, 64, 512)` bf16 view (`q_readLoc`). Copy `k` of the
query to Tensor Memory reads source byte `2 (16 r + t) + z` from the `keyDesc` tile at the swizzled
address of the linear byte of head `r % 64`, feature `128 (k / 4) + 64 (r / 64) + 16 (k % 4) + t`
(`qcopy_byteLoc`), and this is the box byte of that head and feature (`q_linear`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.QueryTile
open PTX TensorDescriptor MmaFoot

/-- The linear (unswizzled) byte of feature `f` of head `h` of the tile at `B`. -/
@[expose]
def linear (B h f z : Nat) : Nat := B + 128 * h + 8192 * (f / 64) + 2 * (f % 64) + z

/-- The query feature of contraction element `t` of the A row `r` of QK MMA `k`. -/
@[expose]
def feature (k r t : Nat) : Nat := 128 * (k / 4) + 64 * (r / 64) + 16 * (k % 4) + t

/-- **The shared byte a query copy reads**: source byte `2 t + z` of row `r` of copy `k`. -/
theorem qcopy_byteLoc {B k cta r t z : Nat} (hr : r < 128) (ht : t < 16) (hz : z < 2) :
    TcCopy.byteLoc .s128x256b (keyDesc B k) cta (32 * r + 2 * t + z) =
      some ⟨.shared, cta, TensorSwizzle.offset .b128 0 (linear B (r % 64) (feature k r t) z)⟩ := by
  have h1 : (32 * r + 2 * t + z) / 32 = r := by omega
  have h2 : (32 * r + 2 * t + z) % 32 = 2 * t + z := by omega
  have hlim : 32 * r + 2 * t + z < 4096 := by omega
  simp [TcCopy.byteLoc, TcCpShape.sourceBytes, TcCpShape.rowBytes, TcCpShape.rows, hlim, h1, h2,
    keyDesc, TcShared.byteAddress, TcShared.linear, TcShared.Swizzle.sectors, linear, feature,
    qkDelta, TcShared.Swizzle.offset]
  congr 1
  omega

/-- The query map. -/
abbrev qMap (P : Params) : Σ n, Descriptor n :=
  ⟨3, mapQ P.qBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.qClass⟩

/-- A load through the query map has a 64-column, 64-row, two-byte, 128-byte swizzled box. -/
theorem q_shape (P : Params) :
    TensorTile.count (mapQ P.qBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.qClass).box 0 =
        64 ∧
      TensorTile.rows (mapQ P.qBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.qClass).box =
        64 ∧
      (mapQ P.qBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.qClass).format.bytes = 2 ∧
      (mapQ P.qBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.qClass).swizzle = .b128 := by
  norm_num [mapQ, encodeTiled, TensorTile.count, TensorTile.step, TensorTile.rows,
    TensorTile.rowsOf, Fin.cases, Format.bytes]

/-- A slot a query load writes is in the 64 by 64 two-byte box. -/
theorem q_bounds {P : Params} {s : TensorCopy.Spec} {x y z : Nat} {l : Loc}
    (hmap : (⟨s.outer, s.descriptor⟩ : Σ n, Descriptor n) = qMap P)
    (h : TensorCopy.writeLoc s x y z = some l) : x < 64 ∧ y < 64 ∧ z < 2 := by
  obtain ⟨hx, hy, hz⟩ := TensorCopy.writeLoc_bounds h
  rcases s with ⟨⟨o, d, org, sb, rw⟩, mb, f1, f2⟩
  simp only [qMap] at hmap hx hy hz
  obtain ⟨rfl, hd⟩ := Sigma.mk.inj_iff.mp hmap
  cases hd
  obtain ⟨hc0, hr0, hb0, -⟩ := q_shape P
  rw [hc0] at hx
  rw [hr0] at hy
  rw [hb0] at hz
  exact ⟨hx, hy, hz⟩

/-- **The shared byte of a query load's slot**: the swizzled linear byte of head `y`, feature
`64 a + x` of the tile at `S` (`S` a multiple of 128). -/
theorem q_writeLoc {P : Params} {s : TensorCopy.Spec} {a cta S x y z : Nat}
    (hmap : (⟨s.outer, s.descriptor⟩ : Σ n, Descriptor n) = qMap P)
    (hsb : s.sharedBase = ⟨.shared, cta, S + 8192 * a⟩) (hS : S % 128 = 0)
    (hx : x < 64) (hy : y < 64) (hz : z < 2) :
    TensorCopy.writeLoc s x y z =
      some ⟨.shared, cta, TensorSwizzle.offset .b128 0 (linear S y (64 * a + x) z)⟩ := by
  rcases s with ⟨⟨o, d, org, sb, rw⟩, mb, f1, f2⟩
  simp only [qMap] at hmap hsb
  obtain ⟨rfl, hd⟩ := Sigma.mk.inj_iff.mp hmap
  cases hd
  obtain ⟨hc0, hr0, hb0, hsw⟩ := q_shape P
  have hbase : (S + 8192 * a) % 128 = 0 := by omega
  unfold TensorCopy.writeLoc TensorTransfer.slotAt
  rw [dite_eq_left (by rw [hc0]; exact hx), dite_eq_left (by rw [hr0]; exact hy),
    dite_eq_left (by rw [hb0]; exact hz)]
  simp only [Option.map_some, TensorBox.sharedLoc, TensorTile.sharedByte, TensorTile.linearByte,
    TensorTile.rowBytes, hc0, hb0, hsw, TensorTile.swizzleWidth, hsb]
  rw [← TensorSwizzle.offset_add_base .b128 (S + 8192 * a) _ hbase]
  congr 3
  simp only [linear, Nat.reduceMul, max_self]
  omega

/-- **The global byte of a query load's slot**: byte `z` of element `(e, q, y, 64 a + x)` of the
`(b, s_q, 64, 512)` bf16 view, for a box at origin `(64 a, 0, q, e)`. -/
theorem q_readLoc {P : Params} {s : TensorCopy.Spec} {a cx cy : Nat} (hcx : cx < P.s_q)
    (hcy : cy < P.b) (ha : a < 8)
    (hmap : (⟨s.outer, s.descriptor⟩ : Σ n, Descriptor n) = qMap P)
    (horg : BoxOrigin s.origin [64 * a, 0, cx, cy]) (hr : s.rows = none)
    {x y z : Nat} (hx : x < 64) (hy : y < 64) (hz : z < 2) :
    TensorCopy.readLoc s x y z = some ⟨.global, 0,
      P.qBase + 2 * (((cy * P.s_q + cx) * 64 + y) * 512 + (64 * a + x)) + z⟩ := by
  rcases s with ⟨⟨o, d, org, sb, rw⟩, mb, f1, f2⟩
  simp only [qMap] at hmap horg hr
  obtain ⟨rfl, hd⟩ := Sigma.mk.inj_iff.mp hmap
  cases hd
  subst hr
  obtain ⟨hc0, hr0, hb0, hsw⟩ := q_shape P
  have h0 : org 0 = ((64 * a : Nat) : Int) := by simpa using horg 0
  have h1 : org 1 = 0 := by simpa using horg 1
  have h2 : org 2 = cx := by simpa using horg 2
  have h3 : org 3 = cy := by simpa using horg 3
  obtain ⟨slot, hsl, hs1, hs2, hs3⟩ : ∃ slot : TensorTransfer.Slot
      (mapQ P.qBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.qClass),
      TensorTransfer.slotAt (mapQ P.qBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.qClass)
        x y z = some slot ∧ slot.1.val = x ∧ slot.2.1.val = y ∧ slot.2.2.val = z := by
    unfold TensorTransfer.slotAt
    rw [dite_eq_left (by rw [hc0]; exact hx), dite_eq_left (by rw [hr0]; exact hy),
      dite_eq_left (by rw [hb0]; exact hz)]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  have hco : TensorTransfer.coord
      (mapQ P.qBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.qClass) org none slot =
      ![((64 * a + x : Nat) : Int), (y : Int), (cx : Int), (cy : Int)] := by
    have hmod : y % 64 = y := Nat.mod_eq_of_lt hy
    have hdiv : y / 64 = 0 := Nat.div_eq_of_lt hy
    funext i
    fin_cases i <;>
      simp [TensorTransfer.coord, TensorTransfer.index, TensorTile.coord, TensorTile.indexOf,
        TensorTile.unflatten, TensorTile.count, TensorTile.step, mapQ, encodeTiled, Fin.cases,
        h0, h1, h2, h3, hs1, hs2, hmod, hdiv]
    all_goals rfl
  have hga : TensorTransfer.globalAddress
      (mapQ P.qBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.qClass) org none slot =
      some (P.qBase + 2 * (((cy * P.s_q + cx) * 64 + y) * 512 + (64 * a + x)) + z) := by
    unfold TensorTransfer.globalAddress
    rw [hco, hs3]
    have hin : TensorAddress.InBounds (geometry
        (mapQ P.qBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.qClass))
        ![((64 * a + x : Nat) : Int), (y : Int), (cx : Int), (cy : Int)] := by
      intro i
      fin_cases i <;> simp [geometry, mapQ, encodeTiled] <;> omega
    unfold TensorAddress.lookup
    rw [ite_eq_left ⟨hin, by simp [geometry, mapQ, encodeTiled, Format.bytes]; omega⟩]
    congr 1
    simp [TensorAddress.byteAddress, geometry, mapQ, encodeTiled, Fin.sum_univ_succ, Fin.cases,
      Format.bytes]
    rw [show (64 * (a : Int) + x).toNat = 64 * a + x by omega]
    ring
  unfold TensorCopy.readLoc TensorTransfer.sourceLoc
  rw [hsl]
  simp only [bind, Option.bind, hga]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.QueryTile
end
end

section
public section

/-! # The two bytes of a 16-bit operand element are adjacent

Byte `2 m + 1` of a 16-bit element of an MMA's shared operand lies one byte after byte `2 m`, and
byte `2 m` is at an even address (`byteLoc_pair`), when the descriptor's start, leading and stride
offsets are even: the address is the swizzle of `start + linear + byte`, and the swizzle permutes
16-byte chunks and keeps the byte within the chunk. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
open PTX

/-- A swizzle keeps an even byte's successor adjacent. -/
theorem swz_succ (mode : TensorSwizzle.Mode) {x : Nat} (hx : x % 2 = 0) :
    TensorSwizzle.offset mode 0 (x + 1) = TensorSwizzle.offset mode 0 x + 1 := by
  have h1 : (x + 1) / 128 = x / 128 := by omega
  have h2 : (x + 1) / 16 = x / 16 := by omega
  unfold TensorSwizzle.offset
  rw [h1, h2]
  omega

theorem swz_even (mode : TensorSwizzle.Mode) {x : Nat} (hx : x % 2 = 0) :
    TensorSwizzle.offset mode 0 x % 2 = 0 := by
  unfold TensorSwizzle.offset
  omega

/-- **Bytes `2 m` and `2 m + 1` of a 16-bit operand element are at adjacent addresses.** -/
theorem byteAddress_pair {major : TcShared.Major} {d : TcShared.Descriptor} {row k : Nat}
    {a : Nat} (h0 : d.start % 2 = 0) (h1 : d.leading % 2 = 0)
    (h2 : d.stride % 2 = 0) (h : TcShared.byteAddress 2 major d row k 0 = some a) :
    TcShared.byteAddress 2 major d row k 1 = some (a + 1) ∧ a % 2 = 0 := by
  unfold TcShared.byteAddress at h ⊢
  split_ifs at h with hc
  obtain ⟨c1, c2, c3, -, c5, c6⟩ := hc
  have hsw : d.swizzle ≠ .b128x32 := by
    cases major
    · exact c5 rfl
    · intro hh
      have := (c6 rfl).mp hh
      omega
  have hev : (d.start + TcShared.linear 2 major d.swizzle d row k) % 2 = 0 := by
    cases major <;> cases hs : d.swizzle <;>
      simp [TcShared.linear, TcShared.Swizzle.sectors, h0, h1, h2, Nat.add_mod, Nat.mul_mod]
  split_ifs with hc2
  · simp only [Option.some.injEq] at h ⊢
    subst h
    cases hs : d.swizzle <;> simp only [hs, TcShared.Swizzle.offset, Nat.add_zero] at hev hsw ⊢
    all_goals first | exact ⟨swz_succ _ hev, swz_even _ hev⟩ | exact absurd rfl hsw
  · exact absurd ⟨c1, c2, c3, by omega, c5, c6⟩ hc2

/-- **Bytes `2 m` and `2 m + 1` of a shared operand element of a valid 16-bit MMA.** -/
theorem byteLoc_pair {s : TcMma.OperandSpec} {op : TcMma.Operand} {m : Nat} {l : Loc}
    (hk : s.descriptor.kind = .f16 .bf16 .f32)
    (hd : (match op with | .a => s.a | .b => s.b).start % 2 = 0 ∧
      (match op with | .a => s.a | .b => s.b).leading % 2 = 0 ∧
      (match op with | .a => s.a | .b => s.b).stride % 2 = 0)
    (h : s.byteLoc op (2 * m) = some l) :
    s.byteLoc op (2 * m + 1) = some ⟨l.space, l.cta, l.addr + 1⟩ ∧ l.addr % 2 = 0 := by
  have hw : s.descriptor.kind.width = 2 := by simp [hk, TcMma.Kind.width]
  have hk16 : s.descriptor.kind.k = 16 := by simp [hk, TcMma.Kind.k]
  have e1 : (2 * m + 1) / 32 = 2 * m / 32 := by omega
  have e2 : (2 * m + 1) / 2 = 2 * m / 2 := by omega
  have hm : (2 * m + 1) % 2 = 1 := by omega
  have hm0 : 2 * m % 2 = 0 := by omega
  unfold TcMma.OperandSpec.byteLoc at h ⊢
  simp only [hw, hk16, show 16 * 2 = 32 from rfl, e1, e2, hm, hm0] at h ⊢
  have c1 : TcMma.Valid s.descriptor ∧ 2 * m / 32 <
      (if op = TcMma.Operand.a ∧ s.descriptor.ws = true ∧ s.descriptor.m < 128 then 128
        else op.extent s.descriptor) := by
    by_contra hn
    rw [ite_eq_left hn] at h
    cases h
  have c2 : ¬(op = TcMma.Operand.a ∧ s.aTmem.isSome = true) := by
    intro hn
    rw [ite_eq_right (not_not.mpr c1), ite_eq_left hn] at h
    cases h
  rw [ite_eq_right (not_not.mpr c1), ite_eq_right c2] at h ⊢
  obtain ⟨addr, hba, hl⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hb1, ha2⟩ := byteAddress_pair hd.1 hd.2.1 hd.2.2 hba
  obtain rfl := (Option.some.inj hl)
  refine ⟨?_, ha2⟩
  simp only [bind, pure] at hl ⊢
  exact (congrArg (fun o => Option.bind o _) hb1).trans rfl

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
end
end

section
public section

/-! # The 16 query copies cover the tile

Surjectivity beside `MmaFoot.copy_foot`: every byte of `[B, B + 65536)` of a CTA is a source byte
of one of the 16 copies `keyDesc B k` (`copy_cover`), and a B byte of one of the 16 QK MMAs
(`key_cover`). The 128-byte swizzle is an involution
within a 128-byte row, so the preimage of a byte is found by swizzling it once. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
open PTX

/-- **Every byte of `[B, B + 65536)` is a source byte of one of the 16 copies.** -/
theorem copy_cover {B cta a : Nat} (hB : B % 128 = 0) (hlo : B ≤ a) (hhi : a < B + 65536) :
    ∃ k idx, k < 16 ∧ idx < 4096 ∧
      TcCopy.byteLoc .s128x256b (keyDesc B k) cta idx = some ⟨.shared, cta, a⟩ := by
  have hrow := TensorSwizzle.offset_row .b128 0 a
  obtain ⟨u, hu⟩ : ∃ u, u = TensorSwizzle.offset .b128 0 a := ⟨_, rfl⟩
  rw [← hu] at hrow
  have hinv : TensorSwizzle.offset .b128 0 u = a := by
    rw [hu, TensorSwizzle.offset_involutive]
  have hu1 : B ≤ u := by omega
  have hu2 : u < B + 65536 := by omega
  refine ⟨4 * ((u - B) / 16384) + (u - B) % 128 / 32,
    32 * ((u - B) / 128 % 128) + (u - B) % 32, by omega, by omega, ?_⟩
  have hlt : 32 * ((u - B) / 128 % 128) + (u - B) % 32 < TcCpShape.s128x256b.sourceBytes := by
    simp only [TcCpShape.sourceBytes, TcCpShape.rows, TcCpShape.rowBytes]; omega
  unfold TcCopy.byteLoc TcShared.byteAddress
  simp [keyDesc, hlt]
  simp only [TcShared.linear, TcShared.Swizzle.sectors, TcCpShape.rowBytes, qkDelta,
    reduceCtorEq, ↓reduceIte]
  have : B + 16 * (1024 * ((4 * ((u - B) / 16384) + (u - B) % 128 / 32) / 4) +
      2 * ((4 * ((u - B) / 16384) + (u - B) % 128 / 32) % 4)) +
      (16 * 8 * ((32 * ((u - B) / 128 % 128) + (u - B) % 32) / 32 % 8) +
        1024 * ((32 * ((u - B) / 128 % 128) + (u - B) % 32) / 32 / 8) +
        1 * ((32 * ((u - B) / 128 % 128) + (u - B) % 32) % 32)) = u := by omega
  rw [this]
  exact hinv

/-- **Every byte of `[B, B + 65536)` is a B byte of the QK MMA `k`** whose B descriptor is
`keyDesc B k`, for some `k < 16` (the 16 MMAs read 4096 bytes each). -/
theorem key_cover {B a : Nat} (hB : B % 128 = 0) (hlo : B ≤ a) (hhi : a < B + 65536) :
    ∃ k, k < 16 ∧ ∀ {s : TcMma.OperandSpec}, s.descriptor = qkD → s.b = keyDesc B k →
      ∃ idx, s.byteLoc .b idx = some ⟨.shared, s.lowCta, a⟩ := by
  have hrow := TensorSwizzle.offset_row .b128 0 a
  obtain ⟨u, hu⟩ : ∃ u, u = TensorSwizzle.offset .b128 0 a := ⟨_, rfl⟩
  rw [← hu] at hrow
  have hinv : TensorSwizzle.offset .b128 0 u = a := by
    rw [hu, TensorSwizzle.offset_involutive]
  have hu1 : B ≤ u := by omega
  have hu2 : u < B + 65536 := by omega
  refine ⟨4 * ((u - B) / 16384) + (u - B) % 128 / 32, by omega, fun {s} hD hs => ?_⟩
  refine ⟨32 * ((u - B) / 128 % 128) + (u - B) % 32, ?_⟩
  have hv := qkD_valid
  unfold TcMma.OperandSpec.byteLoc
  simp only [hD, qkD, TcMma.Operand.extent, TcMma.Operand.major, CtaGroup.size, hs,
    TcMma.Kind.k, TcMma.Kind.width]
  simp only [qkD] at hv
  simp [hv]
  refine ⟨by omega, ?_⟩
  have hlt : (32 * ((u - B) / 128 % 128) + (u - B) % 32) / 32 < 128 := by omega
  rw [ite_eq_left hlt]
  unfold TcShared.byteAddress
  simp [keyDesc]
  simp only [TcShared.linear, TcShared.Swizzle.sectors, qkDelta, reduceCtorEq, ↓reduceIte]
  rw [ite_eq_left (by omega), Option.bind_some]
  have key : ∀ x, x = u → TcShared.Swizzle.b128.offset x = a := fun x hx => by
    subst hx
    exact hinv
  rw [key]
  omega
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
end
end

section
public section

/-! # The MMAs' issue checks

Pure geometry: a QK MMA (descriptor `qkD`, D at column 400, A in Tensor Memory at
`256 + 8 k`, B and A words `keyDesc B k`) and a PV MMA (descriptor `pvD`, D at column 0 or 128,
A `probDesc B' k`, B `valueDesc B k`) pass `TcMma.IssueShape`: both shared descriptors are
encoded and every operand byte has an address. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
open PTX

private theorem enc_key {B k : Nat} (hk : k < 16) (h16 : B % 16 = 0) (hB : B + 131072 ≤ 2 ^ 18) :
    TcMma.SharedEncoded (keyDesc B k) := by
  simp only [TcMma.SharedEncoded, keyDesc, qkDelta, and_true]
  omega

private theorem enc_value {B k : Nat} (hk : k < 8) (h16 : B % 16 = 0)
    (hB : B + 131072 ≤ 2 ^ 18) : TcMma.SharedEncoded (valueDesc B k) := by
  simp only [TcMma.SharedEncoded, valueDesc, pvDelta, and_true]
  omega

private theorem enc_prob {B k : Nat} (hk : k < 8) (h16 : B % 16 = 0) (hB : B + 8192 ≤ 2 ^ 18) :
    TcMma.SharedEncoded (probDesc B k) := by
  simp only [TcMma.SharedEncoded, probDesc, and_true]
  omega

/-- Every B byte of a QK MMA has a shared address. -/
private theorem qk_bLoc {s : TcMma.OperandSpec} {B k : Nat} (hD : s.descriptor = qkD)
    (hs : s.b = keyDesc B k) {idx : Nat} (hi : idx < TcMma.Operand.bytes .b qkD) :
    ∃ loc, s.byteLoc .b idx = some loc := by
  have hv := qkD_valid
  simp only [qkD] at hv
  unfold TcMma.OperandSpec.byteLoc
  simp only [hD, qkD, TcMma.Operand.extent, TcMma.Operand.major, CtaGroup.size, hs,
    TcMma.Kind.k, TcMma.Kind.width, TcMma.Operand.bytes, TcMma.Operand.rows] at hi ⊢
  simp [hv]
  simp at hi
  refine ⟨by omega, ?_⟩
  unfold TcShared.byteAddress
  simp [keyDesc, show idx % 2 ≤ 1 by omega]


/-- Every B byte of a PV MMA has a shared address. -/
private theorem pv_bLoc {s : TcMma.OperandSpec} {B k : Nat} (hD : s.descriptor = pvD)
    (hs : s.b = valueDesc B k) {idx : Nat} (hi : idx < TcMma.Operand.bytes .b pvD) :
    ∃ loc, s.byteLoc .b idx = some loc := by
  have hv := pvD_valid
  simp only [pvD] at hv
  unfold TcMma.OperandSpec.byteLoc
  simp only [hD, pvD, TcMma.Operand.extent, TcMma.Operand.major, CtaGroup.size, hs,
    TcMma.Kind.k, TcMma.Kind.width, TcMma.Operand.bytes, TcMma.Operand.rows] at hi ⊢
  simp [hv]
  simp at hi
  refine ⟨by omega, ?_⟩
  unfold TcShared.byteAddress
  simp [valueDesc, show idx % 2 ≤ 1 by omega]

/-- Every A byte of a PV MMA has a shared address. -/
private theorem pv_aLoc {s : TcMma.OperandSpec} {B k : Nat} (hD : s.descriptor = pvD)
    (hs : s.a = probDesc B k) (haT : s.aTmem = none) {idx : Nat}
    (hi : idx < TcMma.Operand.bytes .a pvD) : ∃ loc, s.byteLoc .a idx = some loc := by
  have hv := pvD_valid
  simp only [pvD] at hv
  unfold TcMma.OperandSpec.byteLoc
  simp only [hD, pvD, TcMma.Operand.extent, TcMma.Operand.major, CtaGroup.size, hs, haT,
    TcMma.Kind.k, TcMma.Kind.width, TcMma.Operand.bytes, TcMma.Operand.rows] at hi ⊢
  simp [hv]
  simp at hi
  refine ⟨by omega, ?_⟩
  unfold TcShared.byteAddress
  simp [probDesc, show idx % 2 ≤ 1 by omega]

/-- Every A byte of a QK MMA has a Tensor Memory cell. -/
private theorem qk_aCell {s : TcMma.OperandSpec} {k : Nat} (hk : k < 16) (hD : s.descriptor = qkD)
    (haT : s.aTmem = some (256 + 8 * k)) {idx : Nat} (hi : idx < TcMma.Operand.bytes .a qkD) :
    ∃ c, TcMma.aCell s idx = some c := by
  have hv := qkD_valid
  simp only [qkD] at hv
  unfold TcMma.aCell
  simp only [hD, qkD, haT, TcMma.Kind.k, TcMma.Kind.width, TcMma.Operand.bytes,
    TcMma.Operand.rows, Option.bind_some] at hi ⊢
  simp [hv, TcMma.halfDatapath]
  simp at hi
  exact ⟨by omega, by omega, .inr (by omega)⟩


/-- **A QK MMA passes the issue checks**: D at column 400, A in Tensor Memory at `256 + 8 k`, A
and B words `keyDesc B k`. -/
theorem qk_issueShape {L : Launch} {i : EvId} {d : Nat} {s : TcMma.OperandSpec} {mask : List Nat}
    {B k : Nat} (hi : i.1 < L.threads) (hk : k < 16) (h16 : B % 16 = 0)
    (hB : B + 131072 ≤ 2 ^ 18) (hd : d = 400) (hm : mask = [0, 0, 0, 0])
    (hD : s.descriptor = qkD) (haT : s.aTmem = some (256 + 8 * k))
    (hL : s.MatchesLaunch L (i.1 / L.block)) (ha : s.a = keyDesc B k) (hb : s.b = keyDesc B k) :
    TcMma.IssueShape L i d s mask := by
  subst hd hm
  refine ⟨hi, hD ▸ qkD_valid, hD ▸ (by decide), hL, ha ▸ enc_key hk h16 hB,
    hb ▸ enc_key hk h16 hB, hD ▸ .inl (by decide), fun a _ hh => ?_, hD ▸ (by decide), ?_⟩
  · rw [hD] at hh
    exact absurd hh (by decide)
  · intro op idx hidx
    cases op
    · exact .inr ⟨rfl, qk_aCell hk hD haT (hD ▸ hidx)⟩
    · exact .inl (qk_bLoc hD hb (hD ▸ hidx))

/-- **A PV MMA passes the issue checks**: D at column `c` (0 or 128), A in shared memory, A word
`probDesc B' k`, B word `valueDesc B k`. -/
theorem pv_issueShape {L : Launch} {i : EvId} {d : Nat} {s : TcMma.OperandSpec} {mask : List Nat}
    {B B' k : Nat} (hi : i.1 < L.threads) (hk : k < 8) (h16 : B % 16 = 0) (h16' : B' % 16 = 0)
    (hB : B + 131072 ≤ 2 ^ 18) (hB' : B' + 8192 ≤ 2 ^ 18) (hd : d = 0 ∨ d = 128)
    (hm : mask = [0, 0, 0, 0]) (hD : s.descriptor = pvD) (haT : s.aTmem = none)
    (hL : s.MatchesLaunch L (i.1 / L.block)) (ha : s.a = probDesc B' k)
    (hb : s.b = valueDesc B k) : TcMma.IssueShape L i d s mask := by
  subst hm
  have hd' : d / 2 ^ 16 = 0 ∧ d % 2 ^ 16 = d := by rcases hd with rfl | rfl <;> decide
  refine ⟨hi, hD ▸ pvD_valid, hD ▸ (by decide), hL, ha ▸ enc_prob hk h16' hB',
    hb ▸ enc_value hk h16 hB, hD ▸ (hd'.1 ▸ .inl rfl), fun a h => by simp [haT] at h, ?_, ?_⟩
  · rw [hD, hd'.2]
    rcases hd with rfl | rfl <;> decide
  · intro op idx hidx
    cases op
    · exact .inl (pv_aLoc hD ha haT (hD ▸ hidx))
    · exact .inl (pv_bLoc hD hb (hD ▸ hidx))


/-- **A query copy passes `CopySafe`**: shape `128x256b`, source `keyDesc B k`. -/
theorem cp_safe {c : TcCopy.Spec} {B k : Nat} (hk : k < 16) (h16 : B % 16 = 0)
    (hB : B + 131072 ≤ 2 ^ 18) (hsh : c.shape = .s128x256b) (hs : c.src = keyDesc B k) :
    TcMma.CopySafe c := by
  refine ⟨hs ▸ enc_key hk h16 hB, fun cta _ idx hidx => ?_⟩
  rw [hsh, hs] at *
  unfold TcCopy.byteLoc
  simp only [hidx, ↓reduceIte]
  unfold TcShared.byteAddress
  simp [keyDesc]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
end
end

section
public section

/-! # The MMAs' groups and layouts, from the code

Every MMA of the code is of one CTA (`cta_group::1`, a static scan; `mmaOwnership`), so its output
layout is injective (`mmaLayoutInjective`): the premise `TcMma.LayoutInjective` of the MMA
completions (`Sched.mma_steps_cpQ`) and of a released lane's step (`NextEnvQ.layout`). The form is
tml-fa4's (`Lib/MmaLayout.lean`), restated on this kernel's program. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.EventFrame

noncomputable section

private def hasMmaGroup (l : Launch) (cta : Nat) (group : CtaGroup) : Tmpl → Prop
  | .tc (.mma _ s _ _) _ => s.descriptor.group = group ∧ s.MatchesLaunch l cta
  | _ => True

private theorem operandsGroup {l : Launch} {cta bits : Nat} {group : CtaGroup}
    {ws : Bool} {kind : MmaKind} {d : TcMma.Descriptor} {a b : TcShared.Descriptor}
    {s : TcMma.OperandSpec} (hd : TcMma.decode group ws kind bits = some d)
    (hs : TcMma.makeOperands l cta d a b = some s) :
    s.descriptor.group = group ∧ s.MatchesLaunch l cta := by
  have hCtas := TcMma.makeOperands_matches hs
  unfold TcMma.makeOperands at hs
  obtain ⟨ctas, _, rest⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨low, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨high, _, hspec⟩ := Option.bind_eq_some_iff.mp rest
  have h : s = ⟨d, a, b, low, high, none, {}⟩ := by simpa using hspec.symm
  exact ⟨h.symm ▸ TcMma.decode_group hd, hCtas⟩

private theorem ofExec_hasMmaGroup {l : Launch} {cta : Nat} {group : CtaGroup} {r : Exec Tmpl}
    (h : AllOk (hasMmaGroup l cta group) r) : hasMmaGroup l cta group (ofExec r) := by
  cases r with
  | error => trivial
  | ok _ => exact h

private theorem fires_hasMmaGroup {l : Launch} {cta pc dst : Nat}
    {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {group : CtaGroup} {tmpl : Tmpl} {o : Option TState}
    (hf : Fires pc tmpl ⟨pc, .tc (.mma dst s acc mask)⟩ o)
    (hg : hasMmaGroup l cta group tmpl) :
    s.descriptor.group = group ∧ s.MatchesLaunch l cta := by
  cases tmpl <;> simp [Fires] at hf
  case tc k _ =>
    rcases hf with ⟨rfl, _⟩
    exact hg

private theorem mmaTmplGroup (l : Launch) (g : Nat) (t : TState) (m : TcMmaInstr) :
    hasMmaGroup l (g / l.block) m.group (mmaTmpl l g t m) := by
  unfold mmaTmpl
  split
  · simp only [mmaSmemTmpl]
    apply ofExec_hasMmaGroup
    repeat' first | trivial | (apply allOk_bind; intro) | (apply allOk_ite) | split
    rename_i hspec
    have hGroup := operandsGroup (by assumption) hspec
    exact hGroup
  · simp only [mmaTmemTmpl]
    apply ofExec_hasMmaGroup
    repeat' first | trivial | (apply allOk_bind; intro) | (apply allOk_ite) | split
    rename_i hspec
    have hGroup := operandsGroup (by assumption) hspec
    exact hGroup
  · trivial

private def singleMmaOp : Op → Bool
  | .tcMma op => op.group == .one
  | _ => true

private theorem singleMmaCode : kernel.code.all (fun i => singleMmaOp i.op) = true := by
  decide +kernel

/-- All actual MMA operand descriptors have the CTA-group qualifier of the frozen instructions. -/
theorem mmaOwnership {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) {i : EvId} {dst : Nat} {s : TcMma.OperandSpec}
    {acc : Bool} {mask : List Nat} (hi : X.MmaIssue i dst s acc mask) :
    s.descriptor.group = .one ∧ s.MatchesLaunch l (i.1 / l.block) := by
  obtain ⟨pc, he⟩ := hi
  rcases PTX.V5.Core.get_source hX he with ⟨_, hBad⟩ | ⟨t, ins, _, _, hc, hf⟩
  · cases hBad
  have hOp : PTX.V5.opEventClass ins.op = .tcMma := by
    have h := PTX.V5.fires_eventClass hf
    generalize PTX.V5.opEventClass ins.op = c at h ⊢
    cases c <;> first | rfl | cases h
  have hSingle := List.all_eq_true.mp singleMmaCode ins (List.mem_of_getElem? hc)
  cases hInstr : ins.op <;> simp only [hInstr, PTX.V5.opEventClass] at hOp
  all_goals try contradiction
  all_goals try (split at hOp <;> contradiction)
  rename_i op
  have hGroup : op.group = .one := by simpa [hInstr, singleMmaOp] using hSingle
  rw [hInstr] at hf
  change Fires pc (mmaTmpl l i.1 t op) ⟨pc, .tc (.mma dst s acc mask)⟩ _ at hf
  obtain ⟨hD, hCtas⟩ := fires_hasMmaGroup hf (mmaTmplGroup l i.1 t op)
  exact ⟨hD.trans hGroup, hCtas⟩

/-- Every MMA uses the frozen single-CTA group. -/
theorem mmaGroup {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) {i : EvId} {dst : Nat} {s : TcMma.OperandSpec}
    {acc : Bool} {mask : List Nat} (hi : X.MmaIssue i dst s acc mask) :
    s.descriptor.group = .one :=
  (mmaOwnership hX hi).1

/-- The actual issue layouts are injective independently of operand or commit completion. -/
theorem mmaLayoutInjective {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) : TcMma.LayoutInjective X := by
  intro i dst s acc mask hi row col row' col' cell h h'
  exact TcMma.writeCell_one_injective (mmaGroup hX hi) h h'

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # The two lanes of a row pair cover the 512 features

The QK chain of the lane of row `r` of a 128-row tile sums the features
`feature k r t = 128 (k / 4) + 64 (r / 64) + 16 (k % 4) + t`, `k, t < 16`; the lane `r ^^^ 64`
(the same head, the other half of the contraction) sums the other 256 features. The two sums
are the sum over the 512 features (`pair_sum`). -/

/-! # The features of the two halves of a QK product

The contraction elements `(half, k, t)` (`half < 2` the 64-column half of the A row / B column,
`k < 16` the MMA, `t < 16` the element) are the 512 features exactly once:
`QueryTile.feature k (64 half) t = 128 (k / 4) + 64 half + 16 (k % 4) + t` (`sum_features`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.QueryTile

open Finset

/-- **The two halves of a QK product cover the 512 features once.** -/
theorem sum_features (f : Nat → ℝ) :
    ∑ half ∈ range 2, ∑ k ∈ range 16, ∑ t ∈ range 16, f (feature k (64 * half) t) =
      ∑ i ∈ range 512, f i := by
  have h : ∑ x ∈ range 2 ×ˢ (range 16 ×ˢ range 16), f (feature x.2.1 (64 * x.1) x.2.2) =
      ∑ i ∈ range 512, f i := by
    refine Finset.sum_bij' (fun x _ => feature x.2.1 (64 * x.1) x.2.2)
      (fun i _ => (i / 64 % 2, (4 * (i / 128) + i % 64 / 16, i % 16))) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_product, mem_range] at hx ⊢
      simp only [feature]
      omega
    · intro i hi
      simp only [mem_product, mem_range] at hi ⊢
      omega
    · intro x hx
      obtain ⟨a, b, c⟩ := x
      simp only [mem_product, mem_range] at hx
      simp only [feature, Prod.mk.injEq]
      omega
    · intro i hi
      simp only [mem_range] at hi
      simp only [feature]
      omega
    · intro x hx
      rfl
  rw [← h, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_product]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.QueryTile

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.QueryTile

open Finset

/-- **A row's half and its partner row's half** (`r < 128`). -/
theorem feature_half (r : Nat) (k t : Nat) :
    feature k r t = feature k (64 * (r / 64)) t := by
  simp only [feature]
  omega

/-- **The two lanes of a pair cover the features** (`r < 128`). -/
theorem pair_sum (f : Nat → ℝ) {r : Nat} (hr : r < 128) :
    ∑ k ∈ range 16, ∑ t ∈ range 16, f (feature k r t) +
      ∑ k ∈ range 16, ∑ t ∈ range 16, f (feature k (r ^^^ 64) t) = ∑ i ∈ range 512, f i := by
  have hx : (r ^^^ 64) / 64 = 1 - r / 64 := by
    have key : ∀ x < 128, (x ^^^ 64) / 64 = 1 - x / 64 := by decide
    exact key r hr
  have h2 : ∀ g : Nat → ℝ, ∑ h ∈ range 2, g h = g 0 + g 1 := fun g => by
    simp [Finset.sum_range_succ]
  rw [← sum_features f, h2]
  simp only [feature_half r, feature_half (r ^^^ 64), hx]
  have h : r / 64 = 0 ∨ r / 64 = 1 := by omega
  rcases h with h | h
  · rw [h]
  · rw [h, add_comm]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.QueryTile
end
end

end

end

section

section

public section

/-! # Integer forms of the code the library vocabulary does not have

The register words are defined with the launch facts in `Lib/Launch.lean`. One form
stays here, the term Core's rule evaluates to, so that a table entry closes its segment by `rfl`:
`setp.eq.b64` against `0` as the walk writes it (D-P2-GAPS, G7). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

/-- `setp.eq.b64` against the immediate `0`. -/
abbrev eqz64 (x : BitVec 64) : Bool :=
  PTX.compare .eq .b 64 (r64 x) (truncBits 64 (BitVec.ofInt 64 0))

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The kernel assumptions preserve the instruction's local frame

Copied from the old tree's `Thread/LocalRuleFrame.lean` under the new namespace: every local
rule of `Assumptions.all` (the numeric readings, the parameter pointers, the shared-pointer bits
with the dead packs and the peer-score packs folded in) advances as its instruction and writes
only the instruction's destinations. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof

open PTX PTX.Proof Assumptions
private theorem frame_set {op : Op} {t : TState} {d : Nat} {v : Value}
    (hpc : nextPc op t.pc = t.pc + 1) (hd : d ∈ writesRegs op) :
    LocalFrame op t (PTX.next (setReg t d v)) := by
  refine ⟨.inl hpc.symm, rfl, rfl, rfl, ?_⟩
  intro r hr
  exact Function.update_of_ne (by intro h; subst h; exact hr hd) _ _

private theorem frame_next {op : Op} {t : TState}
    (hpc : nextPc op t.pc = t.pc + 1) : LocalFrame op t (PTX.next t) :=
  ⟨.inl hpc.symm, rfl, rfl, rfl, fun _ _ => rfl⟩

private def peerDst : PeerPack → Nat
  | .extend d _ | .upper d _ | .merge d _ _ _ => d

private theorem peer_run {t u : TState} {p : PeerPack} (h : p.run t = some u) :
    ∃ v, u = PTX.next (setReg t (peerDst p) v) := by
  cases p
  case extend d s =>
    simp only [PeerPack.run, bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, _, h⟩ := h
    split_ifs at h
    exact ⟨_, (Option.some.inj h).symm⟩
  case upper d s =>
    simp only [PeerPack.run, bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, -, h⟩ := h
    cases v <;> try contradiction
    case pair w z =>
      change (if z = peerPackZero ∧ scoreHalf w then _ else none) = _ at h
      split_ifs at h
      exact ⟨_, (Option.some.inj h).symm⟩
  case merge d lo hi order =>
    simp only [PeerPack.run, bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, -, h⟩ := h
    cases v <;> try contradiction
    case pair vl zl =>
      obtain ⟨v, -, h⟩ := Option.bind_eq_some_iff.mp h
      cases v <;> try contradiction
      case pair zh vh =>
        change (if zl = peerPackZero ∧ zh = peerPackZero ∧ scoreHalf vl ∧ scoreHalf vh then
          _ else none) = _ at h
        split_ifs at h
        exact ⟨_, (Option.some.inj h).symm⟩

private theorem peer_frame {t u : TState} {op : Op}
    (h : peerPackRule t op = some (.ok u)) : LocalFrame op t u := by
  unfold peerPackRule at h
  repeat' split at h
  all_goals try contradiction
  all_goals simp only [Option.map_eq_some_iff, Except.ok.injEq] at h
  all_goals obtain ⟨out, hout, rfl⟩ := h
  all_goals obtain ⟨v, rfl⟩ := peer_run hout
  all_goals apply frame_set rfl
  all_goals simp_all [writesRegs, peerDst]

private theorem dead_pack_frame {L : Launch} {g : Nat} {t u : TState} {op : Op}
    (h : deadPackRule L g t op = some (.ok u)) : LocalFrame op t u := by
  unfold deadPackRule at h
  split at h
  · split_ifs at h
    simp only [Option.some.injEq, bind, Except.bind] at h
    repeat' split at h
    all_goals cases h
    all_goals apply frame_set rfl
    all_goals simp [writesRegs]
  · cases h

private theorem int_src_frame {t u : TState} {i : IntInstr} {src : List Opnd}
    (h : LocalFrame (.int { i with srcs := src }) t u) : LocalFrame (.int i) t u :=
  ⟨h.pc, h.sub, h.acc, h.fault, h.regs⟩

private theorem swizzle_frame {t u : TState} {i : IntInstr}
    (h : LocalFrame (.int i) t u) : LocalFrame (.int i) t (keepSwizzleTag t i u) := by
  unfold keepSwizzleTag
  split
  · rename_i _ _ _ _ dst _ _ _ _ hdst _
    split
    · refine ⟨h.pc, h.sub, h.acc, h.fault, ?_⟩
      intro r hr
      have hn : r ≠ dst := by intro he; subst r; apply hr; simp [writesRegs, hdst]
      exact (Function.update_of_ne hn _ _).trans (h.regs r hr)
    · exact h
  · exact h

private theorem shared_bits_frame {L : Launch} {g : Nat} {t u : TState} {op : Op}
    (h : sharedBits.localRule L g t op = some (.ok u)) : LocalFrame op t u := by
  simp only [sharedBits] at h
  split at h
  · split at h
    · next i =>
      split at h
      · injection h with hu
        cases hr : execInt L g t { i with srcs := i.srcs.map (sharedPtrBits t) } with
        | error f => rw [hr] at hu; cases hu
        | ok w =>
          rw [hr] at hu
          have hs : keepSwizzleTag t i w = u := Except.ok.inj hu
          rw [← hs]
          exact swizzle_frame (int_src_frame (execInt_frame hr))
      · exact int_src_frame (execInt_frame (Option.some.inj h))
    · cases h
  · cases hd : deadPackRule L g t op with
    | none => exact peer_frame (by simpa only [hd, Option.orElse_none] using h)
    | some out =>
      rw [hd, Option.orElse_some] at h
      exact dead_pack_frame (hd.trans h)

private theorem numeric_set_frame {L : Launch} {g : Nat} {t u : TState} {op : Op}
    (h : mulBf16x2.localRule L g t op = some (.ok u) ∨
      cvtBf16x2.localRule L g t op = some (.ok u) ∨
      cvtUe8m0.localRule L g t op = some (.ok u) ∨ lg2Exact.localRule L g t op = some (.ok u)) :
    LocalFrame op t u := by
  rcases h with h | h | h | h
  all_goals simp only [mulBf16x2, cvtBf16x2, cvtUe8m0, lg2Exact] at h
  all_goals repeat' split at h
  all_goals cases h
  all_goals apply frame_set rfl
  all_goals simp_all [writesRegs]

private theorem parameter_frame {L : Launch} {g : Nat} {t u : TState} {op : Op}
    (h : paramPointers.localRule L g t op = some (.ok u)) : LocalFrame op t u := by
  simp only [paramPointers] at h
  repeat' split at h
  all_goals cases h
  all_goals first | exact frame_next rfl | (apply frame_set rfl; simp [writesRegs])

/-- Every local rule used by the frozen code advances as its instruction and preserves its frame. -/
theorem rulesFrame : RulesFrame Assumptions.all := by
  intro a ha L g t op u h
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact idealReal_frame h
  · exact approxExact_frame h
  · exact numeric_set_frame (.inl h)
  · exact numeric_set_frame (.inr (.inl h))
  · exact numeric_set_frame (.inr (.inr (.inl h)))
  · exact numeric_set_frame (.inr (.inr (.inr h)))
  · cases h
  · exact parameter_frame h
  · cases h
  · exact shared_bits_frame h
  · cases h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The kernel's facts for control-machine steps

No assumption of the kernel reads a branch (`bra_rule`) or selects the implicit wait of a Tensor
Memory load (`noLdWait`). The tactic `ctl_adv c by ev` steps a scalar event at code lemma
`c` that continues at
the next instruction (`ev` proves the firing from `hf`), leaving the segment after it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

variable {L : Launch} {g : Nat}

/-- No assumption of the kernel selects the implicit wait of a Tensor Memory load. -/
theorem noLdWait (pc : Nat) : Assumptions.all.any (·.tcLdWait pc) = false := rfl

/-- An exact local continuation with its entry and exit register facts. -/
@[expose]
def Seg (K : Kernel) (A : List Assumption) (L : Launch) (g n s : Nat)
    (F : List (Nat × Value)) (b : Nat) (G : List (Nat × Value)) : Prop :=
  ∀ t, At t s F → ∃ u, V5.Core.run K A L g n t = some u ∧ At u b G

namespace Seg

variable {K : Kernel} {A : List Assumption} {L : Launch} {g m n s q b : Nat}
    {F H G : List (Nat × Value)}

theorem refl (s : Nat) (F : List (Nat × Value)) : Seg K A L g 0 s F s F :=
  fun t ht => ⟨t, rfl, ht⟩

theorem comp (h : Seg K A L g m s F q H) (h' : Seg K A L g n q H b G) :
    Seg K A L g (m + n) s F b G := by
  intro t ht
  obtain ⟨u, hu, hU⟩ := h t ht
  obtain ⟨v, hv, hV⟩ := h' u hU
  exact ⟨v, V5.Core.run_comp hu hv, hV⟩

theorem weaken_end {G' : List (Nat × Value)} (h : Seg K A L g n s F b G)
    (hf : ∀ R, Holds R G → Holds R G') : Seg K A L g n s F b G' := by
  intro t ht
  obtain ⟨u, hu, hU⟩ := h t ht
  exact ⟨u, hu, hU.mono (hf _ hU.2.2.2.2)⟩

theorem weaken_start {F' : List (Nat × Value)} (h : Seg K A L g n s F b G)
    (hf : ∀ R, Holds R F' → Holds R F) : Seg K A L g n s F' b G :=
  fun t ht => h t (ht.mono (hf _ ht.2.2.2.2))

end Seg

/-- Evaluate a single decoded local instruction using the native runner. -/
theorem runOneLocal {K : Kernel} {A : List Assumption} {L : Launch} {g pc : Nat}
    {t u : TState} {F : List (Nat × Value)} {op : Op}
    (hc : K.code[pc]? = some ⟨none, op⟩) (hl : op.isLocal = true)
    (h : At t pc F) (he : execLocalA A L g t op = .ok u) : V5.Core.run K A L g 1 t = some u := by
  have hcode : K.code[t.pc]? = some ⟨none, op⟩ := h.1.symm ▸ hc
  have hstep : V5.Core.tauStep K A L g t = some u :=
    V5.Core.tauStep_iff.mpr (V5.Core.out_tau h.2.2.2.1 hcode rfl hl he)
  simp only [V5.Core.run, hstep, Option.bind_some]

/-- A local continuation reaches its next event boundary or reaches undefined behaviour. -/
@[expose]
def SegU (K : Kernel) (A : List Assumption) (L : Launch) (g pc : Nat)
    (F : List (Nat × Value)) (stop : Nat) (G : List (Nat × Value)) : Prop :=
  ∀ t, At t pc F → (∃ u, Relation.ReflTransGen (Tau K A L g) t u ∧ At u stop G) ∨
    V5.Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) t

namespace SegU

variable {K : Kernel} {A : List Assumption} {L : Launch} {g n a b c : Nat}
  {F G H : List (Nat × Value)}

theorem of_run (h : ∀ t, At t a F → ∃ u, V5.Core.run K A L g n t = some u ∧ At u b G) :
    SegU K A L g a F b G := by
  intro t ht
  obtain ⟨u, hrun, hu⟩ := h t ht
  exact .inl ⟨u, V5.Core.run_rtg hrun, hu⟩

theorem of_seg (h : Seg K A L g n a F b G) : SegU K A L g a F b G :=
  of_run h

theorem comp (h : SegU K A L g a F b G) (h' : SegU K A L g b G c H) :
    SegU K A L g a F c H := by
  intro t ht
  rcases h t ht with ⟨u, hrun, hu⟩ | hd
  · rcases h' u hu with ⟨v, hrun', hv⟩ | ⟨v, f, hrun', hf⟩
    · exact .inl ⟨v, hrun.trans hrun', hv⟩
    · exact .inr ⟨v, f, hrun.trans hrun', hf⟩
  · exact .inr hd

end SegU

/-- A checked local path reaches its end under the condition and is dead otherwise. -/
@[expose]
def SegD (K : Kernel) (A : List Assumption) (L : Launch) (g n s : Nat)
    (F : List (Nat × Value)) (b : Nat) (G : List (Nat × Value)) (C : Prop) : Prop :=
  ∀ t, At t s F → (C → ∃ u, V5.Core.run K A L g n t = some u ∧ At u b G) ∧
    (¬ C → V5.Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) t)

namespace SegD

variable {K : Kernel} {A : List Assumption} {L : Launch} {g m n s p b : Nat}
  {F G H : List (Nat × Value)} {C C' : Prop}

theorem of_seg (h : Seg K A L g n s F b G) : SegD K A L g n s F b G True := by
  intro t ht
  refine ⟨fun _ => ?_, fun hn => hn trivial |>.elim⟩
  obtain ⟨u, hr, hu⟩ := h t ht
  exact ⟨u, hr, hu⟩

theorem seg (h : SegD K A L g n s F b G C) (hc : C) : Seg K A L g n s F b G := by
  intro t ht
  obtain ⟨u, hr, hu⟩ := (h t ht).1 hc
  exact ⟨u, hr, hu⟩

theorem comp (h : SegD K A L g m s F p G C) (h' : SegD K A L g n p G b H C') :
    SegD K A L g (m + n) s F b H (C ∧ C') := by
  intro t ht
  refine ⟨fun hc => ?_, fun hn => ?_⟩
  · obtain ⟨u, hr, hu⟩ := (h t ht).1 hc.1
    obtain ⟨v, hr', hv⟩ := (h' u hu).1 hc.2
    exact ⟨v, V5.Core.run_comp hr hr', hv⟩
  · by_cases hc : C
    · obtain ⟨u, hr, hu⟩ := (h t ht).1 hc
      obtain ⟨v, fault, hreach, hstop⟩ := (h' u hu).2 fun hc' => hn ⟨hc, hc'⟩
      exact ⟨v, fault, (V5.Core.run_rtg hr).trans hreach, hstop⟩
    · exact (h t ht).2 hc

theorem weaken_start {F' : List (Nat × Value)} (h : SegD K A L g n s F b G C)
    (hF : ∀ R, Holds R F' → Holds R F) : SegD K A L g n s F' b G C :=
  fun t ht => h t (At.mono ht (hF _ ht.2.2.2.2))

theorem weaken_end {G' : List (Nat × Value)} (h : SegD K A L g n s F b G C)
    (hG : ∀ R, Holds R G → Holds R G') : SegD K A L g n s F b G' C := by
  intro t ht
  refine ⟨fun hc => ?_, (h t ht).2⟩
  obtain ⟨u, hr, hu⟩ := (h t ht).1 hc
  exact ⟨u, hr, At.mono hu (hG _ hu.2.2.2.2)⟩

end SegD

/-- An unguarded branch preserves the facts required at its destination. -/
theorem branchU {L : Launch} {g pc target : Nat} {uni : Bool} {facts : List (Nat × Value)}
    (hc : kernel.code[pc]? = some ⟨none, .bra target uni⟩) :
    SegU kernel Assumptions.all L g pc facts target facts := by
  intro t ht
  refine .inl ⟨{ t with pc := target }, .single ?_, rfl, ht.2⟩
  apply V5.Core.out_tau ht.2.2.2.1 (ht.1 ▸ hc) rfl rfl
  rw [V5.Core.execLocalA_of_noSeg_noRule (asms_segment_free L g t) (bra_rule t)]
  rfl

section

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

private theorem readTemplate_cases {A : List Assumption} {L : Launch} {g : Nat}
    {t : TState} {sp : Space} {w : Nat} {ds : List Nat} {base : Nat} {off : Int} :
    (∃ f, loadTmpl A L g t sp false w ds base off = .ub f) ∨
      ∃ a, loadTmpl A L g t sp false w ds base off = .read a (afterLoad t ds) := by
  unfold loadTmpl
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

/-- A continuing load without extension or `.nc` returns its bytes to `afterLoad`. -/
theorem readFiring {A : List Assumption} {L : Launch} {g : Nat} {t u : TState} {a : MemAccess}
    {pc : Nat} {e : Event} (hk : a.kind = .load) (hnc : a.nc = false)
    (hf : Fires pc (eventTmpl A L g t (.mem a)) e (some u)) (he : a.ext = .same := by rfl) :
    ∃ r bs, e = ⟨pc, .rd r bs⟩ ∧ u = afterLoad t a.regs bs := by
  have hl : ∀ {sp base ds} {m : Tmpl}, (∀ r k, loadTmpl A L g t sp false a.elem.width ds base
      a.addr.off = .read r k → m = .read r k ∨ ∃ r', m = .read r' k) →
      (∀ f, loadTmpl A L g t sp false a.elem.width ds base a.addr.off = .ub f → m = .ub f) →
      Fires pc m e (some u) → ∃ r bs, e = ⟨pc, .rd r bs⟩ ∧ u = afterLoad t ds bs := by
    intro sp base ds m hr hu hf
    rcases readTemplate_cases (A := A) (L := L) (g := g) (t := t) (sp := sp) (w := a.elem.width)
      (ds := ds) (base := base) (off := a.addr.off) with ⟨f, h⟩ | ⟨r, h⟩
    · rw [hu f h] at hf
      exact absurd hf.2 (by simp)
    · rcases hr r _ h with rfl | ⟨r', rfl⟩ <;>
        obtain ⟨bs, -, rfl, hu⟩ := hf <;> exact ⟨_, bs, rfl, Option.some.inj hu⟩
  have hacc : Fires pc (accessTmpl A L g t a) e (some u) → ∃ r bs, e = ⟨pc, .rd r bs⟩ ∧
      u = afterLoad t a.regs bs := by
    intro hf
    rcases accessTmpl_load (A := A) (L := L) (g := g) (t := t) hk with ⟨f, h⟩ | ⟨r, -, -, h⟩ |
      ⟨r, k, hn, -⟩
    · rw [h] at hf
      exact absurd hf.2 (by simp)
    · rw [h, he, afterAccessLoad_same] at hf
      obtain ⟨bs, -, rfl, hu⟩ := hf
      exact ⟨_, bs, rfl, Option.some.inj hu⟩
    · simp [hnc] at hn
  have hnotAtomic : a.rule ≠ some .threadAtomic := by
    rw [MemAccess.rule, hk]
    repeat' split
    all_goals simp_all
  simp only [eventTmpl, memTmpl] at hf
  split at hf
  · -- THREAD-ACCESS at a location the access names directly
    rename_i r sp? ab sp base w hr hloc hbase
    split at hf
    · -- an acquire load into one register: `loadTmpl` with the acquire flag
      rename_i k s ds srcs d hk' hsem hregs
      rw [hregs]
      refine hl (sp := sp) (base := base) (fun r k h => ?_) (fun f h => ?_) hf <;>
        simp only [acquireLoadTmpl, h]
      exact .inr ⟨_, rfl⟩
    · -- a weak load
      rename_i k s ds srcs hk' hsem
      rw [hnc] at hf
      exact hl (sp := sp) (base := base) (fun r k h => .inl h) (fun f h => h) hf
    · -- a release store: no load
      rename_i k s ds srcs v hk' hsem hsrcs
      exact absurd (hk.symm.trans hk') (by simp)
    · -- a weak store: no load
      rename_i k s ds srcs hk' hsem
      exact absurd (hk.symm.trans hk') (by simp)
    · -- no direct location rule for this access: `accessTmpl`
      rename_i k s ds srcs i1 i2 i3 i4
      exact hacc hf
  · -- THREAD-ATOMIC is the rule of an `.rmw` or `.reduce` access only
    rename_i r sp? ab hrule
    exact absurd hrule hnotAtomic
  · -- THREAD-ACCESS without a located space: `accessTmpl`, or no rule at all
    rename_i r sp? ab hnotAtomic hnotDirect
    split at hf
    · exact hacc hf
    · exact absurd hf.2 (by simp)

/-- Finish the local continuation of a deferred site step. -/
theorem siteTail {C : V5.SiteMachine .deferred K A L g} {d : C.D} {t : TState}
    {a b : Nat} {F G : List (Nat × Value)} (ht : At t a F)
    (hseg : SegU K A L g a F b G) (ha : ∀ u, At u b G → C.AtD d u) (hi : C.inv d) :
    ∃ u, Relation.ReflTransGen (Tau K A L g) t u ∧ C.Good (some d) u := by
  rcases hseg t ht with ⟨u, hrun, hu⟩ | ⟨u, f, hrun, hf⟩
  · exact ⟨u, hrun, .inl ⟨ha u hu, hi⟩⟩
  · exact ⟨u, hrun, .inr ⟨f, hf⟩⟩

/-- A scalar event advances into the certified local continuation. -/
theorem advanceSite {C : V5.SiteMachine .deferred K A L g} {d dn : C.D} {op : Op}
    {F G : List (Nat × Value)}
    (hc : K.code[C.pc d]? = some ⟨none, op⟩) (hl : op.isLocal = false)
    (hguard : C.guardOk d none)
    (ha : ∀ {t u e}, C.AtD d t →
      Fires (C.pc d) (eventTmpl A L g t op) e (some u) → u = PTX.next t)
    (hn : ∀ e, C.next d e = some (some dn))
    (hstart : ∀ t, C.AtD d t → At t (C.pc d) F)
    (hfinish : ∀ t, At t (C.pc dn) G → C.AtD dn t) (hi : C.inv dn)
    (hseg : SegU K A L g (C.pc d + 1) F (C.pc dn) G) : C.StepAt d where
  site _ := ⟨_, hc, hl, hguard⟩
  step := by
    intro t e u ins ht _ hcode hf
    obtain rfl := Option.some.inj (hcode.symm.trans hc)
    obtain rfl := ha ht hf
    obtain ⟨s, hrun, hs⟩ := siteTail (At.next (hstart t ht)) hseg hfinish hi
    exact .inl (.inr ⟨dn, s, hn e, hrun, hs⟩)

/-- A destination register absent from the checked live table may be written. -/
macro "fresh_fact" : tactic => `(tactic| (
  apply not_mem_factsFrom
  register_absent))

/-- A scalar event with an empty accumulator advances at the first element. -/
theorem advanceAtZeroSite {C : V5.SiteMachine .deferred K A L g} {d dn : C.D} {op : Op}
    {facts : C.D → List (Nat × Value)}
    (hframe : ∀ d t, C.AtD d t ↔ t.pc = C.pc d ∧ t.sub = C.sub d ∧ t.acc = C.acc d ∧
      t.fault = none ∧ Holds t.regs (facts d))
    (hguard : C.guardOk d none)
    (hc : K.code[C.pc d]? = some ⟨none, op⟩) (hl : op.isLocal = false)
    (ha : ∀ {t u e}, Fires (C.pc d) (eventTmpl A L g t op) e (some u) → u = PTX.next t)
    (hn : ∀ e, C.next d e = some (some dn)) (hs : C.sub d = 0) (hacc : C.acc d = [])
    (hs' : C.sub dn = 0) (hacc' : C.acc dn = []) (hi : C.inv dn)
    (seg : SegU K A L g (C.pc d + 1) (facts d) (C.pc dn) (facts dn)) : C.StepAt d := by
  refine advanceSite hc hl hguard (fun _ hf => ha hf) hn ?_ ?_ hi seg
  · intro t ht
    obtain ⟨hp, hsub, hA, hf, hF⟩ := (hframe d t).mp ht
    exact ⟨hp, hsub.trans hs, hA.trans hacc, hf, hF⟩
  · intro t ht
    exact (hframe dn t).mpr ⟨ht.1, ht.2.1.trans hs'.symm, ht.2.2.1.trans hacc'.symm,
      ht.2.2.2.1, ht.2.2.2.2⟩

/-- A counted named barrier preserves the registers and advances to the next instruction. -/
theorem barSyncNext {t u : TState} {a b : Opnd} {aligned : Bool} {pc : Nat} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (.barSyncN a b aligned)) e (some u)) : u = PTX.next t :=
  V5.Core.fires_async_next (op := .barSyncN a b aligned) trivial hf

/-- A scalar store advances independently of its bytes. -/
theorem scalarStoreSite {C : V5.SiteMachine .deferred K A L g} {d dn : C.D} {a : MemAccess}
    {facts : C.D → List (Nat × Value)}
    (hframe : ∀ d t, C.AtD d t ↔ t.pc = C.pc d ∧ t.sub = C.sub d ∧ t.acc = C.acc d ∧
      t.fault = none ∧ Holds t.regs (facts d))
    (hguard : C.guardOk d none)
    (hc : K.code[C.pc d]? = some ⟨none, .mem a⟩) (hl : (Op.mem a).isLocal = false)
    (hk : a.kind = .store) (hlen : a.srcs.length = 1)
    (hn : ∀ e, C.next d e = some (some dn)) (hs : C.sub d = 0) (ha : C.acc d = [])
    (hs' : C.sub dn = 0) (ha' : C.acc dn = []) (hi : C.inv dn)
    (hseg : SegU K A L g (C.pc d + 1) (facts d) (C.pc dn) (facts dn)) :
    C.StepAt d := by
  apply advanceSite (C := C) hc hl hguard _ hn
    (fun t ht => by
      obtain ⟨hp, hsub, hacc, hf, hR⟩ := (hframe d t).mp ht
      exact ⟨hp, hsub.trans hs, hacc.trans ha, hf, hR⟩)
    (fun t ht => (hframe dn t).mpr ⟨ht.1, ht.2.1.trans hs'.symm, ht.2.2.1.trans ha'.symm,
      ht.2.2.2.1, ht.2.2.2.2⟩) hi hseg
  intro t u e hat hf
  obtain ⟨_, _, rfl, rfl⟩ := V5.Core.fires_st hk hf
  have hsub : t.sub = 0 := ((hframe d t).mp hat).2.1.trans hs
  have hu : afterStore t a.srcs = { t with pc := t.pc + 1, sub := 0 } := by
    simp [afterStore, hsub, hlen]
  rw [hu]
  cases t
  cases hsub
  rfl

/-- A register write preserves the instruction cursor, accumulator, and fault. -/
theorem setRegsPreservesControl : ∀ (t : TState) (ds : List Nat) (vs : List Value),
    (setRegs t ds vs).pc = t.pc ∧ (setRegs t ds vs).sub = t.sub ∧
      (setRegs t ds vs).acc = t.acc ∧ (setRegs t ds vs).fault = t.fault
  | _, [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | _, _ :: _, [] => ⟨rfl, rfl, rfl, rfl⟩
  | t, r :: ds, v :: vs => setRegsPreservesControl (setReg t r v) ds vs

/-- Register facts outside the destinations survive a returning vector load. -/
theorem holds_setRegs_off {t : TState} {ds : List Nat} {vs : List Value}
    {F : List (Nat × Value)} (h : Holds t.regs F) (hr : ∀ p ∈ F, p.1 ∉ ds) :
    Holds (setRegs t ds vs).regs F := by
  induction F with
  | nil => trivial
  | cons p F ih =>
    rcases p with ⟨r, v⟩
    exact ⟨(PTX.EventFrame.setRegs_regs_of_not_mem (hr _ (List.mem_cons_self ..))).trans h.1,
      ih h.2 (fun p hp => hr p (List.mem_cons_of_mem _ hp))⟩

/-- Distinct destinations hold their loaded values together. -/
theorem holds_setRegs_zip : ∀ (t : TState) (ds : List Nat) (vs : List Value), ds.Nodup →
    Holds (setRegs t ds vs).regs (ds.zip vs)
  | _, [], _, _ => trivial
  | _, _ :: _, [], _ => trivial
  | t, d :: ds, v :: vs, hd => by
    obtain ⟨hmem, hds⟩ := List.nodup_cons.mp hd
    exact ⟨(PTX.EventFrame.setRegs_regs_of_not_mem hmem).trans (Function.update_self ..),
      holds_setRegs_zip (setReg t d v) ds vs hds⟩

section
variable {C : V5.SiteMachine .deferred K A L g} {DataAt : C.D → TState → Prop}
  {d : C.D}

/-- Facts required at the first stopping state of a deferred continuation. -/
@[expose]
def AtStopOrDead (u : TState) (P : TState → Prop) : Prop :=
  (∀ t, Relation.ReflTransGen (Tau K A L g) u t → V5.Core.Stops K A L g t → P t) ∨
    V5.Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) u

/-- A continuing event uses the data predicate of its local path. -/
theorem nextDataSite {op : Op}
    (hc : K.code[C.pc d]? = some ⟨none, op⟩)
    (hu : ∀ t e u, Fires (C.pc d) (eventTmpl A L g t op) e (some u) → u = PTX.next t)
    (hrun : C.inv d → ∀ e d' t, C.next d e = some (some d') → C.AtD d t →
      AtStopOrDead (K := K) (A := A) (L := L) (g := g) (PTX.next t) (DataAt d')) :
    V5.SiteMachine.Over.DataStep C DataAt d := by
  intro t e u d' ins hat hi hcode hf hn
  obtain rfl := Option.some.inj (hcode.symm.trans hc)
  obtain rfl := hu t e u hf
  exact hrun hi e d' t hn hat

/-- A one-source store resumes at the next instruction with its sub-step reset. -/
theorem storeDataSite {a : MemAccess}
    (hc : K.code[C.pc d]? = some ⟨none, .mem a⟩) (hk : a.kind = .store)
    (hs : a.srcs.length = 1)
    (hrun : C.inv d → ∀ e d' t, C.next d e = some (some d') → C.AtD d t →
      AtStopOrDead (K := K) (A := A) (L := L) (g := g)
        { t with pc := t.pc + 1, sub := 0 } (DataAt d')) :
    V5.SiteMachine.Over.DataStep C DataAt d := by
  intro t e u d' ins hat hi hcode hf hn
  obtain rfl := Option.some.inj (hcode.symm.trans hc)
  obtain ⟨_, _, _, rfl⟩ := V5.Core.fires_st hk hf
  rw [show afterStore t a.srcs = { t with pc := t.pc + 1, sub := 0 } by simp [afterStore, hs]]
  exact hrun hi e d' t hn hat

/-- A returned load event contributes the final loaded word to a deferred data continuation. -/
theorem loadDataSite {a : MemAccess} {Q : Value → C.D → Prop}
    (hc : K.code[C.pc d]? = some ⟨none, .mem a⟩) (hk : a.kind = .load)
    (hnc : a.nc = false) (he : a.ext = .same)
    (hsub : ∀ {t}, C.AtD d t → t.sub = C.sub d)
    (hmid : C.sub d + 1 < a.regs.length → ∀ x bs d' t,
      C.next d ⟨C.pc d, .rd x bs⟩ = some (some d') → C.AtD d t →
      AtStopOrDead (K := K) (A := A) (L := L) (g := g) (afterLoad t a.regs bs) (DataAt d'))
    (hQ : ¬ C.sub d + 1 < a.regs.length → ∀ x bs d' v,
      C.next d ⟨C.pc d, .rd x bs⟩ = some (some d') → rebuild 3 bs = .ok v → Q v d')
    (hrun : C.inv d → ∀ v d' t, Q v d' → C.AtD d t →
      AtStopOrDead (K := K) (A := A) (L := L) (g := g)
        { setRegs t a.regs (t.acc ++ [v]) with pc := t.pc + 1, sub := 0, acc := [] } (DataAt d')) :
    V5.SiteMachine.Over.DataStep C DataAt d := by
  intro t e u d' ins hat hi hcode hf hn
  obtain rfl := Option.some.inj (hcode.symm.trans hc)
  obtain ⟨x, bs, rfl, rfl⟩ := readFiring hk hnc hf he
  by_cases hm : C.sub d + 1 < a.regs.length
  · exact hmid hm x bs d' t hn hat
  · cases hv : rebuild 3 bs with
    | error f =>
      exact .inr (V5.Core.Machine.dead_of_fault (f := f) (by simp [afterLoad, hv]))
    | ok v =>
      have ht : ¬ t.sub + 1 < a.regs.length := by rw [hsub hat]; exact hm
      rw [show afterLoad t a.regs bs =
        { setRegs t a.regs (t.acc ++ [v]) with pc := t.pc + 1, sub := 0, acc := [] } by
        simp [afterLoad, hv, ht]]
      exact hrun hi v d' t (hQ hm x bs d' v hn hv) hat

/-- At a stopping state the local trace preserves every register fact it already has. -/
theorem stopKeepsRegs {u t : TState} {F : List (Nat × Value)}
    (hs : V5.Core.Stops K A L g u) (hr : u.regs = t.regs) (hF : Holds t.regs F) :
    ∀ v, Relation.ReflTransGen (Tau K A L g) u v → V5.Core.Stops K A L g v →
      Holds v.regs F :=
  V5.SiteMachine.Over.DataStep.of_run .refl hs (hr.symm ▸ hF)

/-- A load's middle element either keeps the register facts at the same instruction or faults. -/
theorem middleDataLoad {a : MemAccess} {t : TState} {bs : List (Option Byte)}
    {F : List (Nat × Value)} (hc : K.code[t.pc]? = some ⟨none, .mem a⟩)
    (hlocal : (Op.mem a).isLocal = false) (hf : t.fault = none)
    (hsub : t.sub + 1 < a.regs.length) (hF : Holds t.regs F) :
    AtStopOrDead (K := K) (A := A) (L := L) (g := g) (afterLoad t a.regs bs)
      (fun t => Holds t.regs F) := by
  cases h : rebuild 3 bs with
  | error f =>
    exact .inr (V5.Core.Machine.dead_of_fault (f := f) (by simp [afterLoad, h]))
  | ok v =>
    rw [show afterLoad t a.regs bs = { t with sub := t.sub + 1, acc := t.acc ++ [v] }
      by simp [afterLoad, h, hsub]]
    exact .inl (stopKeepsRegs ⟨_, V5.Core.out_event hf hc rfl hlocal⟩ rfl hF)

/-- Empty successor tables need no facts from the local continuation. -/
theorem quietDataSite {dF : C.D → List (Nat × Value)}
    (h : ∀ e d', C.next d e = some (some d') → dF d' = []) :
    V5.SiteMachine.Over.DataStep C (fun d t => Holds t.regs (dF d)) d := by
  intro t e u d' ins _ _ _ _ hn
  exact .inl fun v _ _ => by change Holds v.regs (dF d'); rw [h e d' hn]; trivial

end

/-- The data facts of a load with quiet middle elements follow its final decoded value. -/
theorem dataQuietLoadSite {C : V5.SiteMachine .deferred K A L g} {dF : C.D → List (Nat × Value)}
    {d : C.D} {a : MemAccess} {Q : Value → C.D → Prop}
    (hsub : ∀ {t}, C.AtD d t → t.sub = C.sub d)
    (hc : K.code[C.pc d]? = some ⟨none, .mem a⟩) (hk : a.kind = .load)
    (hnc : a.nc = false) (he : a.ext = .same)
    (hmid : C.sub d + 1 < a.regs.length → ∀ e d', C.next d e = some (some d') → dF d' = [])
    (hN : ¬ C.sub d + 1 < a.regs.length → ∀ x bs d',
      C.next d ⟨C.pc d, .rd x bs⟩ = some (some d') → ∃ v, rebuild 3 bs = .ok v ∧ Q v d')
    (hrun : C.inv d → ∀ v d' t, Q v d' → C.AtD d t →
      AtStopOrDead (K := K) (A := A) (L := L) (g := g)
        { setRegs t a.regs (t.acc ++ [v]) with pc := t.pc + 1, sub := 0, acc := [] }
        (fun t => Holds t.regs (dF d'))) :
    V5.SiteMachine.Over.DataStep C (fun d t => Holds t.regs (dF d)) d :=
  loadDataSite (C := C) hc hk hnc he hsub
    (fun hm x bs d' t hn _ => .inl fun v _ _ => by
      rw [hmid hm _ d' hn]
      trivial)
    (fun hm x bs d' v hn hv => by
      obtain ⟨v', hv', h⟩ := hN hm x bs d' hn
      obtain rfl := Except.ok.inj (hv.symm.trans hv')
      exact h) hrun


section

/-- A vector load preserves the data predicate until its last element. -/
theorem dataVectorSite {C : V5.SiteMachine .deferred K A L g} {d : C.D}
    {F : List (Nat × Value)} {dF : C.D → List (Nat × Value)}
    {a : MemAccess} {Q : Value → C.D → Prop}
    (hframe : ∀ {t}, C.AtD d t → t.sub = C.sub d ∧ Holds t.regs F)
    (hc : K.code[C.pc d]? = some ⟨none, .mem a⟩) (hk : a.kind = .load) (hnc : a.nc = false)
    (he : a.ext = .same) (hl : (Op.mem a).isLocal = false)
    (hmid : C.sub d + 1 < a.regs.length → ∀ e d', C.next d e = some (some d') →
      ∀ R, Holds R F → Holds R (dF d'))
    (hN : ¬ C.sub d + 1 < a.regs.length → ∀ x bs d' v,
      C.next d ⟨C.pc d, .rd x bs⟩ = some (some d') → rebuild 3 bs = .ok v → Q v d')
    (hrun : C.inv d → ∀ v d' t, Q v d' → C.AtD d t →
      AtStopOrDead (K := K) (A := A) (L := L) (g := g)
        { setRegs t a.regs (t.acc ++ [v]) with pc := t.pc + 1, sub := 0, acc := [] }
        (fun t => Holds t.regs (dF d'))) :
    V5.SiteMachine.Over.DataStep C (fun d t => Holds t.regs (dF d)) d := by
  refine loadDataSite hc hk hnc he (fun h => (hframe h).1) ?_ hN hrun
  intro hm x bs d' t hn hat
  have hpc := C.atD_pc hat
  exact middleDataLoad (hpc ▸ hc) hl (C.atD_fault hat)
    ((hframe hat).1.symm ▸ hm) (hmid hm _ d' hn _ (hframe hat).2)


end
/-- The registers named by the fact table are exactly its live registers. -/
theorem factsFrom_keys {v : Nat → Value} {rs : List Nat} :
    (factsFrom rs v).map Prod.fst = rs := by
  simp [factsFrom, List.map_map, Function.comp_def]

/-- A live register holds its table value. -/
theorem mem_factsFrom_eq {rs : List Nat} {v : Nat → Value} {r : Nat} {x : Value}
    (hr : r ∈ rs) (hv : v r = x) : (r, x) ∈ factsFrom rs v :=
  hv ▸ List.mem_map_of_mem hr

/-- Name a fact at the start of a path, for a branch on that fact. -/
theorem segmentPick {a b : Nat} {F G : List (Nat × Value)} {r : Nat} {x : Value}
    (hm : (r, x) ∈ F) (h : SegU K A L g a ((r, x) :: F) b G) : SegU K A L g a F b G :=
  fun t ht => h t ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, holds_mem ht.2.2.2.2 hm, ht.2.2.2.2⟩

theorem setRegsState (t : TState) :
    ∀ (ds : List Nat) (vs : List Value),
      (setRegs t ds vs).pc = t.pc ∧ (setRegs t ds vs).sub = t.sub ∧
        (setRegs t ds vs).acc = t.acc ∧ (setRegs t ds vs).fault = t.fault
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | _ :: _, [] => ⟨rfl, rfl, rfl, rfl⟩
  | r :: rs, v :: vs => setRegsState (setReg t r v) rs vs

private theorem factsFromOff {F : List (Nat × Value)} {live ds : List Nat} {v : Nat → Value}
    (h : F = factsFrom live v) (hoff : ∀ r ∈ live, r ∉ ds) : ∀ p ∈ F, p.1 ∉ ds := by
  subst F
  rintro p hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  exact hoff r hr

/-- A plain Tensor Memory load writes its destination registers and continues. -/
theorem tcDiscardLoadSite {C : V5.SiteMachine .deferred K A L g} {d dn : C.D}
    {ds : List Nat} {ta : Nat} {sh : TcShape} {live : List Nat} {val : Nat → Value}
    {facts : C.D → List (Nat × Value)}
    (hframe : ∀ d t, C.AtD d t ↔ t.pc = C.pc d ∧ t.sub = C.sub d ∧ t.acc = C.acc d ∧
      t.fault = none ∧ Holds t.regs (facts d)) (hguard : C.guardOk d none)
    (hc : K.code[C.pc d]? = some ⟨none, .tcLd ds ta sh⟩) (hsh : ∀ s, sh ≠ .packed16 s)
    (hw : A.any (·.tcLdWait (C.pc d)) = false) (hF : facts d = factsFrom live val)
    (hoff : live.all (fun r => !ds.contains r && live.contains r) = true)
    (hn : ∀ a vals, C.next d ⟨C.pc d, .tc (.ld a vals sh)⟩ = some (some dn))
    (hs : C.sub d = 0) (ha : C.acc d = [])
    (hs' : C.sub dn = 0) (ha' : C.acc dn = []) (hi : C.inv dn)
    (hseg : SegU K A L g (C.pc d + 1) (facts d) (C.pc dn) (facts dn)) : C.StepAt d := by
  refine ⟨fun _ => ⟨_, hc, rfl, hguard⟩, ?_⟩
  intro t e u ins hat _ hc' hf
  obtain ⟨hpc, hsub, hacc, hft, hF0⟩ := (hframe d t).mp hat
  have hAt : At t (C.pc d) (facts d) := ⟨hpc, hsub.trans hs, hacc.trans ha, hft, hF0⟩
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  have ht := At.next (hAt)
  obtain ⟨a, vals, _, rfl, rfl⟩ := V5.Core.fires_tcLd hsh hf (hpc ▸ hw)
  have hregs := holds_setRegs_off (ds := ds) (vs := vals) ht.2.2.2.2
    (factsFromOff hF fun r hr => by
      have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hoff r hr)).1
      simpa using h)
  obtain ⟨hp, hsb, hac, hfault⟩ := setRegsState (PTX.next t) ds vals
  obtain ⟨v, hrun, hv⟩ := siteTail (C := C) (d := dn)
    ⟨hp.trans ht.1, hsb.trans ht.2.1, hac.trans ht.2.2.1, hfault.trans ht.2.2.2.1, hregs⟩
    hseg (fun u hu => (hframe dn u).mpr ⟨hu.1, hu.2.1.trans hs'.symm,
      hu.2.2.1.trans ha'.symm,
      hu.2.2.2.1, hu.2.2.2.2⟩) hi
  exact .inl (.inr ⟨dn, v, hn a vals, hrun, hv⟩)

/-- Ignore a load's unused destination and continue through the checked local code. -/
theorem discardLoadSite {C : V5.SiteMachine .deferred K A L g} {d dn : C.D}
    {a : MemAccess} {r : Nat}
    {facts : C.D → List (Nat × Value)}
    (hframe : ∀ d t, C.AtD d t ↔ t.pc = C.pc d ∧ t.sub = C.sub d ∧ t.acc = C.acc d ∧
      t.fault = none ∧ Holds t.regs (facts d))
    (hguard : C.guardOk d none)
    (hc : K.code[C.pc d]? = some ⟨none, .mem a⟩) (hl : (Op.mem a).isLocal = false)
    (hk : a.kind = .load) (hnc : a.nc = false) (he : a.ext = .same) (hr : a.regs = [r])
    (hs : C.sub d = 0) (ha : C.acc d = []) (hs' : C.sub dn = 0) (ha' : C.acc dn = [])
    (hn : ∀ x bs, C.next d ⟨C.pc d, .rd x bs⟩ = some (some dn)) (hi : C.inv dn)
    (hoff : r ∉ (facts d).map Prod.fst)
    (hseg : SegU K A L g (C.pc d + 1) (facts d) (C.pc dn) (facts dn)) : C.StepAt d := by
  refine ⟨fun _ => ⟨_, hc, hl, hguard⟩, ?_⟩
  intro t e u ins hat _ hc' hf
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  obtain ⟨x, bs, rfl, rfl⟩ := readFiring hk hnc hf he
  rw [hr]
  cases hv : rebuild 3 bs with
  | error f =>
    have hbad : (afterLoad t [r] bs).fault = some f := by simp only [afterLoad, hv]
    obtain ⟨v, f, hrun, hout⟩ := V5.Core.Machine.dead_of_fault
      (K := K) (A := A) (L := L) (g := g) hbad
    exact .inl (.inr ⟨dn, v, hn x bs, hrun, .inr ⟨f, hout⟩⟩)
  | ok v =>
    obtain ⟨hp, hsub, hacc, hft, hR⟩ := (hframe d t).mp hat
    have ht : At t (C.pc d) (facts d) := ⟨hp, hsub.trans hs, hacc.trans ha, hft, hR⟩
    rw [V5.Core.afterLoad_ok ht.2.1 ht.2.2.1 hv]
    let post : TState := { setReg t r v with pc := t.pc + 1, sub := 0, acc := [] }
    have hwrite : At post (C.pc d + 1) (facts d) :=
      ⟨congrArg (· + 1) ht.1, rfl, rfl, ht.2.2.2.1,
        holds_update (r := r) ht.2.2.2.2 fun p hp he => hoff (he ▸ List.mem_map_of_mem hp)⟩
    obtain ⟨u, hrun, hu⟩ := siteTail (C := C) (d := dn) hwrite hseg
      (fun u hu => (hframe dn u).mpr ⟨hu.1, hu.2.1.trans hs'.symm, hu.2.2.1.trans ha'.symm,
        hu.2.2.2.1, hu.2.2.2.2⟩) hi
    exact .inl (.inr ⟨dn, u, hn x bs, hrun, hu⟩)

/-- A vector load advances its sub-step until the final element supplies the register values. -/
theorem vectorReadSite {C : V5.SiteMachine .deferred K A L g} {d : C.D}
    {dok : Value → C.D} {dbad : C.D}
    {a : MemAccess} {live : List Nat} {val : Nat → Value}
    {facts : C.D → List (Nat × Value)}
    (hframe : ∀ d t, C.AtD d t ↔ t.pc = C.pc d ∧ t.sub = C.sub d ∧ t.acc = C.acc d ∧
      t.fault = none ∧ Holds t.regs (facts d))
    (hguard : C.guardOk d none)
    (hc : K.code[C.pc d]? = some ⟨none, .mem a⟩) (hl : (Op.mem a).isLocal = false)
    (hk : a.kind = .load) (hnc : a.nc = false) (he : a.ext = .same)
    (hok : ∀ x bs v, rebuild 3 bs = .ok v → C.next d ⟨C.pc d, .rd x bs⟩ = some (some (dok v)))
    (herr : ∀ x bs f, rebuild 3 bs = .error f → C.next d ⟨C.pc d, .rd x bs⟩ = some (some dbad))
    (mid : C.sub d + 1 < a.regs.length → ∀ v, C.pc (dok v) = C.pc d ∧
      C.sub (dok v) = C.sub d + 1 ∧ C.acc (dok v) = C.acc d ++ [v] ∧
      facts (dok v) = facts d ∧ C.inv (dok v))
    (hF : facts d = factsFrom live val) (hoff : ∀ r ∈ live, r ∉ a.regs)
    (last : ¬ C.sub d + 1 < a.regs.length → ∀ v, C.sub (dok v) = 0 ∧ C.acc (dok v) = [] ∧
      C.inv (dok v) ∧ SegU K A L g (C.pc d + 1) (facts d) (C.pc (dok v)) (facts (dok v))) :
    C.StepAt d := by
  refine ⟨fun _ => ⟨_, hc, hl, hguard⟩, ?_⟩
  intro t e u ins hat _ hc' hf
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  obtain ⟨x, bs, rfl, rfl⟩ := readFiring hk hnc hf he
  obtain ⟨hpc, hsub, hacc, hft, hr⟩ := (hframe d t).mp hat
  cases hv : rebuild 3 bs with
  | error f =>
    exact .inl (.inr ⟨dbad, _, herr x bs f hv, .refl,
      .inr ⟨f, by simp [afterLoad, hv, out]⟩⟩)
  | ok v =>
    by_cases hm : C.sub d + 1 < a.regs.length
    · obtain ⟨hp, hs, ha, hF', hi⟩ := mid hm v
      have hm' : t.sub + 1 < a.regs.length := by rw [hsub]; exact hm
      rw [show afterLoad t a.regs bs =
        { t with sub := t.sub + 1, acc := t.acc ++ [v] } by simp [afterLoad, hv, hm']]
      exact .inl (.inr ⟨dok v, _, hok x bs v hv, .refl,
        .inl ⟨(hframe (dok v) _).mpr ⟨hpc.trans hp.symm, (congrArg (· + 1) hsub).trans hs.symm,
          (congrArg (· ++ [v]) hacc).trans ha.symm, hft, hF' ▸ hr⟩, hi⟩⟩)
    · obtain ⟨hs, ha, hi, hseg⟩ := last hm v
      have hm' : ¬ t.sub + 1 < a.regs.length := by rw [hsub]; exact hm
      let post : TState := { setRegs t a.regs (t.acc ++ [v]) with
        pc := t.pc + 1, sub := 0, acc := [] }
      rw [show afterLoad t a.regs bs = post by simp [post, afterLoad, hv, hm']]
      have hpost : At post (C.pc d + 1) (facts d) :=
        ⟨congrArg (· + 1) hpc, rfl, rfl,
          (setRegsState t a.regs (t.acc ++ [v])).2.2.2.trans hft,
          holds_setRegs_off hr (factsFromOff hF hoff)⟩
      obtain ⟨u, hrun, hu⟩ := siteTail (C := C) (d := dok v) hpost hseg
        (fun u hu => (hframe (dok v) u).mpr ⟨hu.1, hu.2.1.trans hs.symm, hu.2.2.1.trans ha.symm,
          hu.2.2.2.1, hu.2.2.2.2⟩) hi
      exact .inl (.inr ⟨dok v, u, hok x bs v hv, hrun, hu⟩)

/-- A vector store counts its middle elements and follows the local path after its last. -/
theorem vectorStoreSite {C : V5.SiteMachine .deferred K A L g} {d dn : C.D} {a : MemAccess}
    {facts : C.D → List (Nat × Value)}
    (hframe : ∀ d t, C.AtD d t ↔ t.pc = C.pc d ∧ t.sub = C.sub d ∧ t.acc = C.acc d ∧
      t.fault = none ∧ Holds t.regs (facts d))
    (hguard : C.guardOk d none)
    (hc : K.code[C.pc d]? = some ⟨none, .mem a⟩) (hl : (Op.mem a).isLocal = false)
    (hk : a.kind = .store) (hn : ∀ e, C.next d e = some (some dn)) (hacc : C.acc d = [])
    (mid : C.sub d + 1 < a.srcs.length → C.pc dn = C.pc d ∧ C.sub dn = C.sub d + 1 ∧
      C.acc dn = [] ∧ facts dn = facts d ∧ C.inv dn)
    (last : ¬ C.sub d + 1 < a.srcs.length → C.sub dn = 0 ∧ C.acc dn = [] ∧ C.inv dn ∧
      SegU K A L g (C.pc d + 1) (facts d) (C.pc dn) (facts dn)) : C.StepAt d := by
  refine ⟨fun _ => ⟨_, hc, hl, hguard⟩, ?_⟩
  intro t e u ins hat _ hc' hf
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  obtain ⟨x, bs, rfl, rfl⟩ := V5.Core.fires_st hk hf
  obtain ⟨hpc, hsub, ha, hft, hr⟩ := (hframe d t).mp hat
  by_cases hm : C.sub d + 1 < a.srcs.length
  · have hm' : t.sub + 1 < a.srcs.length := by rw [hsub]; exact hm
    rw [show afterStore t a.srcs = { t with sub := t.sub + 1 } by simp [afterStore, hm']]
    obtain ⟨hp, hs, ha', hF, hi⟩ := mid hm
    exact .inl (.inr ⟨dn, _, hn _, .refl, .inl ⟨(hframe dn _).mpr ⟨hpc.trans hp.symm,
      (congrArg (· + 1) hsub).trans hs.symm, ha.trans (hacc.trans ha'.symm),
      hft, hF ▸ hr⟩, hi⟩⟩)
  · obtain ⟨hs, ha', hi, hseg⟩ := last hm
    have hm' : ¬ t.sub + 1 < a.srcs.length := by rw [hsub]; exact hm
    let post : TState := { t with pc := t.pc + 1, sub := 0 }
    rw [show afterStore t a.srcs = post by simp [post, afterStore, hm']]
    have hp : At post (C.pc d + 1) (facts d) :=
      ⟨congrArg (· + 1) hpc, rfl, ha.trans hacc, hft, hr⟩
    obtain ⟨u, hrun, hu⟩ := siteTail (C := C) (d := dn) hp hseg
      (fun u hu => (hframe dn u).mpr ⟨hu.1, hu.2.1.trans hs.symm, hu.2.2.1.trans ha'.symm,
        hu.2.2.2.1, hu.2.2.2.2⟩) hi
    exact .inl (.inr ⟨dn, u, hn _, hrun, hu⟩)

/-- The vote event sets the destination predicate to the collective result. -/
theorem voteFiring {t u : TState} {pc dv pr : Nat} {neg : Bool} {ty : Option DType}
    {mask : Opnd} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.vote .any neg, ty, [some dv], [.reg pr],
      some mask⟩)) e (some u)) :
    ∃ m p r, e = ⟨pc, .voteMode .any m p r⟩ ∧ u = PTX.next (setReg t dv (.pred r)) := by
  have hw : warpTmpl L g t ⟨.vote .any neg, ty, [some dv], [.reg pr], some mask⟩ =
      voteModeTmpl L g t .any dv pr neg mask := rfl
  simp only [eventTmpl, hw, voteModeTmpl] at hf
  cases hm : readBits L g t 32 mask with
  | error f => simp only [hm, Fires] at hf; cases hf.2
  | ok m =>
    cases hp : readPred L g t (.reg pr) with
    | error f => simp only [hm, hp, Fires] at hf; cases hf.2
    | ok pred =>
      simp only [hm, hp] at hf
      split at hf
      · split at hf
        · obtain ⟨r, he, hu⟩ := hf
          exact ⟨_, _, r, he, Option.some.inj hu⟩
        · cases hf.2
      · cases hf.2

/-- Continue from the vote along the path selected by the collective result. -/
theorem anyVoteSite {C : V5.SiteMachine .deferred K A L g} {d : C.D}
    {dst : Bool → C.D} {ty dv pr neg mask}
    {facts : C.D → List (Nat × Value)}
    (hframe : ∀ d t, C.AtD d t ↔ t.pc = C.pc d ∧ t.sub = C.sub d ∧ t.acc = C.acc d ∧
      t.fault = none ∧ Holds t.regs (facts d)) (hguard : C.guardOk d none)
    (hc : K.code[C.pc d]? = some ⟨none, .warp ⟨.vote .any neg, ty, [some dv], [.reg pr],
      some mask⟩⟩)
    (hoff : dv ∉ (facts d).map Prod.fst)
    (hn : ∀ m p r, C.next d ⟨C.pc d, .voteMode .any m p r⟩ = some (some (dst r)))
    (hs : C.sub d = 0) (ha : C.acc d = []) (hs' : ∀ r, C.sub (dst r) = 0)
    (ha' : ∀ r, C.acc (dst r) = []) (hi : ∀ r, C.inv (dst r))
    (hseg : ∀ r, SegU K A L g (C.pc d + 1) ((dv, .pred r) :: facts d)
      (C.pc (dst r)) (facts (dst r))) : C.StepAt d := by
  refine ⟨fun _ => ⟨_, hc, rfl, hguard⟩, ?_⟩
  intro t e u ins hat _ hc' hf
  obtain ⟨hpc, hsub, hacc, hft, hF0⟩ := (hframe d t).mp hat
  have hAt : At t (C.pc d) (facts d) := ⟨hpc, hsub.trans hs, hacc.trans ha, hft, hF0⟩
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  obtain ⟨m, p, r, rfl, rfl⟩ := voteFiring hf
  have ht := At.set (r := dv) (v := .pred r) (hAt)
    (fun q hq he => hoff (he ▸ List.mem_map_of_mem hq))
  obtain ⟨v, hrun, hv⟩ := siteTail (C := C) (d := dst r) ht (hseg r)
    (fun u hu => (hframe (dst r) u).mpr ⟨hu.1, hu.2.1.trans (hs' r).symm,
      hu.2.2.1.trans (ha' r).symm, hu.2.2.2.1, hu.2.2.2.2⟩) (hi r)
  exact .inl (.inr ⟨dst r, v, hn m p r, hrun, hv⟩)

/-- The Tensor Memory fences and load wait advance without changing registers. -/
theorem tcPlainContinues {op : Op} (hop : op = .tcFenceAfter ∨ op = .tcFenceBefore ∨ op = .tcWaitLd)
    {t u : TState} {pc : Nat} {e : Event}
    (hf : Fires pc (eventTmpl A L g t op) e (some u)) : u = PTX.next t := by
  rcases hop with rfl | rfl | rfl
  · change Fires pc (tcTmpl L g t .tcFenceAfter) e (some u) at hf
    rw [V5.Core.tc_fenceAfter] at hf
    exact Option.some.inj hf.2
  · change Fires pc (tcTmpl L g t .tcFenceBefore) e (some u) at hf
    rw [V5.Core.tc_fenceBefore] at hf
    exact Option.some.inj hf.2
  · change Fires pc (tcTmpl L g t .tcWaitLd) e (some u) at hf
    by_cases hb : L.block % 32 = 0
    · rw [V5.Core.tc_waitLd hb] at hf
      exact Option.some.inj hf.2
    · simp [tcTmpl, ofExec, hb, Fires, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at hf

/-- A wait for Tensor Memory stores advances after the store history is released. -/
theorem tcStoreWaitContinues {t u : TState} {pc : Nat} {e : Event}
    (hf : Fires pc (eventTmpl A L g t .tcWaitSt) e (some u)) : u = PTX.next t :=
  (V5.Domain.fires_tcWaitSt hf).1

/-- A Tensor Memory store at a site without an implicit wait continues to the next instruction. -/
theorem tcStoreContinues {t u : TState} {pc : Nat} {e : Event}
    {ta : Nat} {ss : List Opnd} {sh : TcShape}
    (hw : A.any (·.tcStWaitLd t.pc) = false)
    (hf : Fires pc (eventTmpl A L g t (.tcSt ta ss sh)) e (some u)) : u = PTX.next t := by
  obtain ⟨_, _, _, h⟩ := V5.Core.fires_tcSt hf hw
  exact h

/-- The unmodified registers keep facts from the current and successor control tables. -/
theorem holds_setRegs_frame {t : TState} {ds live live' : List Nat} {vals : List Value}
    {val val' : Nat → Value} (hF : Holds t.regs (factsFrom live val))
    (hother : ∀ r ∈ live', r ∉ ds ∧ r ∈ live ∧ val' r = val r) :
    Holds (setRegs t ds vals).regs (factsFrom live' val') := by
  refine holds_of_pointwise fun r hr => ?_
  obtain ⟨hd, hl, hv⟩ := hother r hr
  rw [PTX.EventFrame.setRegs_regs_of_not_mem hd, hv]
  exact holds_mem hF (mem_factsFrom hl)

/-- A continuing scalar noncoherent load updates the state with its event payload. -/
theorem ncFiring {t u : TState} {a : MemAccess} {pc base w : Nat} {sp : Space} {e : Event}
    (hr : a.rule = some .threadAccess) (hloc : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .load) (hs : a.sem = .weak)
    (hnc : a.nc = true) (hf : Fires pc (eventTmpl A L g t (.mem a)) e (some u)) :
    ∃ x bs, e = ⟨pc, .nc x bs⟩ ∧ u = afterLoad t a.regs bs := by
  simp only [eventTmpl, memTmpl_direct_weakLoad hr hloc hb hk hs, hnc] at hf
  unfold loadTmpl at hf
  simp only [↓reduceIte] at hf
  split at hf
  · cases hf.2
  · split at hf
    · obtain ⟨bs, _, he, hu⟩ := hf
      exact ⟨_, bs, he, Option.some.inj hu⟩
    · cases hf.2

/-- Continue a length load only when its payload decodes to a 32-bit word. -/
@[expose]
noncomputable def ncWordNext {D : Type} (f : BitVec 64 → D) (bs : List (Option Byte)) :
    Option (Option D) :=
  match rebuild 3 bs with
  | .ok (.bits 32 x) => some (some (f x))
  | .ok _ => some none
  | .error _ => none

/-- A strict scalar load records a decoded word, then runs its checked local continuation. -/
theorem strictWordSite {C : V5.SiteMachine .inline K A L g} {d : C.D}
    {dst : BitVec 64 → C.D} {facts : C.D → List (Nat × Value)} {a : MemAccess}
    {r base width : Nat} {sp : Space}
    (hc : K.code[C.pc d]? = some ⟨none, .mem a⟩) (hl : (Op.mem a).isLocal = false)
    (hg : C.guardOk d none)
    (hru : a.rule = some .threadAccess) (hloc : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base width) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = true) (hr : a.regs = [r])
    (hn : ∀ x bs, C.next d ⟨C.pc d, .nc x bs⟩ = ncWordNext dst bs)
    (hfree : ∀ q ∈ facts d, q.1 ≠ r)
    (hin : ∀ t, C.AtD d t → At t (C.pc d) (facts d))
    (hout : ∀ y t, At t (C.pc (dst y)) (facts (dst y)) → C.AtD (dst y) t)
    (hi : ∀ y, C.inv (dst y))
    (hpath : ∀ x, ∃ n, Seg K A L g n (C.pc d + 1)
      ((r, .bits 32 x) :: facts d) (C.pc (dst x)) (facts (dst x))) :
    C.StepAt d where
  site _ := ⟨_, hc, hl, hg⟩
  step := by
    intro t e u ins ht _ hcode hf
    obtain rfl := Option.some.inj (hcode.symm.trans hc)
    obtain ⟨x, bs, rfl, rfl⟩ := ncFiring hru hloc hb hk hsem hnc hf
    rw [hr]
    have hnext := hn x bs
    cases hv : rebuild 3 bs with
    | error fault =>
      exact .inr ⟨hnext.trans (by simp only [ncWordNext, hv]),
        V5.Core.Machine.dead_of_fault (f := fault) (by simp [afterLoad, hv])⟩
    | ok v =>
      cases v with
      | bits n y =>
        by_cases he : n = 32
        · subst n
          have hsrc := hin _ ht
          rw [V5.Core.afterLoad_ok hsrc.2.1 hsrc.2.2.1 hv]
          let state : TState := { setReg t r (.bits 32 y) with
            pc := t.pc + 1, sub := 0, acc := [] }
          have hstate : At state (C.pc d + 1) ((r, .bits 32 y) :: facts d) :=
            ⟨congrArg (· + 1) hsrc.1, rfl, rfl, hsrc.2.2.2.1, Function.update_self ..,
              holds_update hsrc.2.2.2.2 hfree⟩
          obtain ⟨count, hseg⟩ := hpath y
          obtain ⟨u, hrun, hu⟩ := hseg state hstate
          exact .inl (.inr ⟨dst y, u, hnext.trans (by simp only [ncWordNext, hv]),
            V5.Core.run_rtg hrun,
            hout y _ hu, hi y⟩)
        · exact .inl (.inl (hnext.trans (by simp only [ncWordNext, hv]; split <;> simp_all)))
      | _ => exact .inl (.inl (hnext.trans (by simp only [ncWordNext, hv])))

/-- A length load continues with the decoded word and the original register facts. -/
theorem wordLoadSite {C : V5.SiteMachine .deferred K A L g} {d : C.D} {f : BitVec 64 → C.D}
    {a : MemAccess} {r base w : Nat} {sp : Space} {facts : C.D → List (Nat × Value)}
    (hframe : ∀ d t, C.AtD d t ↔ t.pc = C.pc d ∧ t.sub = C.sub d ∧ t.acc = C.acc d ∧
      t.fault = none ∧ Holds t.regs (facts d))
    (hguard : C.guardOk d none)
    (hc : K.code[C.pc d]? = some ⟨none, .mem a⟩) (hl : (Op.mem a).isLocal = false)
    (hru : a.rule = some .threadAccess) (hloc : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = true) (hr : a.regs = [r]) (hs : C.sub d = 0) (ha : C.acc d = [])
    (hn : ∀ x bs, C.next d ⟨C.pc d, .nc x bs⟩ = ncWordNext f bs)
    (hoff : ∀ p ∈ facts d, p.1 ≠ r)
    (hsub : ∀ x, C.sub (f x) = 0) (hacc : ∀ x, C.acc (f x) = [])
    (hinv : ∀ x, C.inv (f x))
    (hpath : ∀ x, SegU K A L g (C.pc d + 1) ((r, .bits 32 x) :: facts d)
      (C.pc (f x)) (facts (f x))) :
    C.StepAt d := by
  refine ⟨fun _ => ⟨_, hc, hl, hguard⟩, ?_⟩
  intro t e u ins hat _ hc' hf
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  obtain ⟨x, bs, rfl, rfl⟩ := ncFiring hru hloc hb hk hsem hnc hf
  rw [hr]
  have hnext := hn x bs
  obtain ⟨hpc, hsub0, hacc0, hft, hF⟩ := (hframe d t).mp hat
  have ht : At t (C.pc d) (facts d) := ⟨hpc, hsub0.trans hs, hacc0.trans ha, hft, hF⟩
  cases hv : rebuild 3 bs with
  | error fault =>
    exact .inr ⟨hnext.trans (by simp only [ncWordNext, hv]),
      V5.Core.Machine.dead_of_fault (f := fault) (by simp [afterLoad, hv])⟩
  | ok v =>
    cases v with
    | bits n y =>
      by_cases h32 : n = 32
      · subst h32
        rw [V5.Core.afterLoad_ok ht.2.1 ht.2.2.1 hv]
        let post : TState := { setReg t r (.bits 32 y) with
          pc := t.pc + 1, sub := 0, acc := [] }
        have hwrite : At post (C.pc d + 1) ((r, .bits 32 y) :: facts d) :=
          ⟨congrArg (· + 1) ht.1, rfl, rfl, ht.2.2.2.1, Function.update_self ..,
            holds_update ht.2.2.2.2 hoff⟩
        obtain ⟨u, hrun, hu⟩ :=
          siteTail (C := C) (d := f y) hwrite (hpath y)
            (fun u hu => (hframe (f y) u).mpr ⟨hu.1, hu.2.1.trans (hsub y).symm,
              hu.2.2.1.trans (hacc y).symm, hu.2.2.2.1, hu.2.2.2.2⟩) (hinv y)
        exact .inl (.inr ⟨f y, u, hnext.trans (by simp only [ncWordNext, hv]), hrun, hu⟩)
      · exact .inl (.inl (hnext.trans (by simp only [ncWordNext, hv]; split <;> simp_all)))
    | _ => exact .inl (.inl (hnext.trans (by simp only [ncWordNext, hv])))

private theorem widenContinuation {A : List Assumption} {P : TState → Prop}
    {site : Nat} {m : Tmpl} (h : EventFrame.CallbackFrame P m) :
    EventFrame.CallbackFrame P (widenMbarScope A site m) := by
  unfold widenMbarScope
  split
  · cases m
    all_goals try exact h
    case arrive _ _ _ _ release scope => cases release <;> cases scope <;> exact h
    case wait _ _ _ acquire scope => cases acquire <;> cases scope <;> exact h
  · exact h

/-- A continuing barrier arrival writes its optional state destination before advancing. -/
theorem mbarArriveContinues {A : List Assumption} {L : Launch} {g pc base : Nat}
    {off : Int} {tx count : Opnd} {cluster release : Bool} {scope : MbarScope}
    {state : Option Nat} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl A L g t
      (.mbarArrive base off tx count cluster release scope state)) e (some u)) :
    u = PTX.next (mbarStateDest t state) := by
  apply EventFrame.callbackFrame_fires (P := (· = PTX.next (mbarStateDest t state))) _ hf
  simp only [eventTmpl]
  apply widenContinuation
  simp only [tmaTmpl]
  repeat' first
    | rfl
    | (apply EventFrame.ofExec_frame)
    | (apply EventFrame.allOk_bind; intro _)
    | split

/-- A continuing poll records its success in the predicate register. -/
theorem pollFiring {t u : TState} {p base : Nat} {off : Int} {par : Opnd}
    {acq : Bool} {sc : MbarScope} {pc : Nat} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (.mbarWait p base off par acq sc)) e (some u)) :
    ∃ m q ok scope, e = ⟨pc, .wait m q ok acq scope⟩ ∧
      u = PTX.next (setReg t p (.pred ok)) := by
  cases hm : PTX.mbarLoc L g t base off with
  | error f =>
    simp only [eventTmpl, tmaTmpl, hm, bind, Except.bind, ofExec,
      widenMbarScope, ite_self, Fires] at hf
    cases hf.2
  | ok m =>
    cases hq : readBits L g t 32 par with
    | error f =>
      simp only [eventTmpl, tmaTmpl, hm, hq, bind, Except.bind, ofExec,
        widenMbarScope, ite_self, Fires] at hf
      cases hf.2
    | ok q =>
      obtain ⟨scope, h⟩ := V5.Domain.eventTmpl_mbarWait_next (A := A) (acq := acq)
        (sc := sc) (p := p) hm hq
      rw [h] at hf
      obtain ⟨ok, he, hu⟩ := V5.Domain.fires_wait_next hf
      exact ⟨m, q.toNat % 2, ok, scope, he, hu⟩

/-- A wait that updates a predicate register continues along its outcome's local path. -/
theorem waitSite {C : V5.SiteMachine .deferred K A L g} {d : C.D} {dst : Bool → C.D}
    {r base off par acq sc} {facts : C.D → List (Nat × Value)}
    (hc : K.code[C.pc d]? = some ⟨none, .mbarWait r base off par acq sc⟩)
    (hguard : C.guardOk d none) (hoff : r ∉ (facts d).map Prod.fst)
    (hn : ∀ m q ok s, C.next d ⟨C.pc d, .wait m q ok acq s⟩ = some (some (dst ok)))
    (hstart : ∀ t, C.AtD d t → At t (C.pc d) (facts d))
    (hend : ∀ ok t, At t (C.pc (dst ok)) (facts (dst ok)) → C.AtD (dst ok) t)
    (hi : ∀ ok, C.inv (dst ok))
    (hseg : ∀ ok, SegU K A L g (C.pc d + 1) ((r, .pred ok) :: facts d)
      (C.pc (dst ok)) (facts (dst ok))) : C.StepAt d := by
  refine ⟨fun _ => ⟨_, hc, rfl, hguard⟩, ?_⟩
  intro t e u ins hat _ hcode hf
  obtain rfl := Option.some.inj (hcode.symm.trans hc)
  obtain ⟨m, q, ok, s, rfl, rfl⟩ := pollFiring hf
  have ht := At.set (r := r) (v := .pred ok) (hstart t hat)
    (fun q hq he => hoff (he ▸ List.mem_map_of_mem hq))
  obtain ⟨u, hrun, hu⟩ := siteTail ht (hseg ok) (hend ok) (hi ok)
  exact .inl (.inr ⟨dst ok, u, hn m q ok s, hrun, hu⟩)

/-- A tensor-map store's successful firing advances to the next instruction. -/
theorem tensorStoreContinues {t u : TState} {map : Opnd} {cs : List Opnd} {src : Nat}
    {off : Int} {policy : Option Opnd} {mode : TensorMode} {reduce : Option AtomOp}
    {pc : Nat} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (.cpTensorStore map cs src off policy mode reduce)) e
      (some u)) : u = PTX.next t := by
  cases hs : tensorStoreSpec L g t map cs src off policy mode reduce with
  | error f =>
    simp only [eventTmpl, tensorStoreTmpl, hs, bind, Except.bind, ofExec, Fires] at hf
    cases hf.2
  | ok desc =>
    simp only [eventTmpl, tensorStoreTmpl, hs, bind, Except.bind, pure, Except.pure, ofExec,
      Fires] at hf
    exact Option.some.inj hf.2

/-- A successful bulk commit advances to the next instruction. -/
theorem bulkCommitContinues {t u : TState} {pc : Nat} {e : Event}
    (hf : Fires pc (eventTmpl A L g t .bulkCommit) e (some u)) : u = PTX.next t := by
  rw [V5.Core.bulkCommit_tmpl] at hf
  exact Option.some.inj hf.2

theorem electFiring {t u : TState} {pc : Nat} {e : Event} {ty : Option DType}
    {r p : Nat} {mask : Opnd}
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.elect, ty, [some r, some p], [], some mask⟩))
      e (some u)) :
    ∃ mk inst ld, e = ⟨pc, .elect mk inst ld⟩ ∧
      u = PTX.next (setReg (setReg t r (.bits 32 (BitVec.ofNat 64 ld))) p
        (.pred (PTX.laneOf L g == ld))) := by
  have hrule :
      WarpInstr.rule ⟨.elect, ty, [some r, some p], [], some mask⟩ = some .threadElect := rfl
  simp only [eventTmpl, warpTmpl, hrule, electTmpl] at hf
  cases hmask : readBits L g t 32 mask with
  | error f =>
    simp only [hmask] at hf
    cases hf.2
  | ok bits =>
    simp only [hmask] at hf
    by_cases hmem : electMember bits.toNat (PTX.laneOf L g)
    · simp only [hmem, ↓reduceIte] at hf
      obtain ⟨inst, ld, he, hu⟩ := hf
      exact ⟨bits.toNat, inst, ld, he, Option.some.inj hu⟩
    · simp only [hmem, ↓reduceIte] at hf
      cases hf.2

/-- A successful index shuffle produces a word and a validity predicate. -/
theorem shuffleFiring {t u : TState} {pc : Nat} {e : Event} {mode : ShflMode}
    {ty : Option DType} {r p : Nat} {a b c mask : Opnd}
    (hf : Fires pc (eventTmpl A L g t
      (.warp ⟨.shfl mode, ty, [some r, some p], [a, b, c], some mask⟩)) e (some u)) :
    ∃ av bv cv recv ok, e = ⟨pc, .shfl mode av bv cv recv ok⟩ ∧
      u = PTX.next (setReg (setReg t r recv) p (.pred ok)) := by
  simp only [eventTmpl] at hf
  rcases warpTmpl_shfl (L := L) (g := g) (t := t) (mode := mode) (ty := ty)
    (d := r) (ps := [some p]) (a := a) (b := b) (c := c) (mask := mask) with hs | he
  · rw [hs] at hf
    unfold shflTmpl at hf
    split at hf
    · split_ifs at hf
      · obtain ⟨recv, ok, he, hu⟩ := hf
        exact ⟨_, _, _, recv, ok, he, Option.some.inj hu⟩
      all_goals cases hf.2
    all_goals cases hf.2
  · rw [he] at hf
    cases hf.2

/-- The leader register and its predicate give the facts after an election. -/
theorem leaderElectSite {C : V5.SiteMachine .deferred K A L g} {d : C.D}
    {dst : Nat → C.D} {ty : Option DType}
    {r p : Nat} {mask : Opnd}
    {facts : C.D → List (Nat × Value)}
    (hframe : ∀ d t, C.AtD d t ↔ t.pc = C.pc d ∧ t.sub = C.sub d ∧ t.acc = C.acc d ∧
      t.fault = none ∧ Holds t.regs (facts d)) (hguard : C.guardOk d none)
    (hc : K.code[C.pc d]? = some ⟨none, .warp ⟨.elect, ty, [some r, some p], [], some mask⟩⟩)
    (hr : r ∉ (facts d).map Prod.fst) (hp : p ∉ (facts d).map Prod.fst) (hrp : r ≠ p)
    (hn : ∀ mk inst ld, C.next d ⟨C.pc d, .elect mk inst ld⟩ = some (some (dst ld)))
    (hs : C.sub d = 0) (ha : C.acc d = []) (hs' : ∀ ld, C.sub (dst ld) = 0)
    (ha' : ∀ ld, C.acc (dst ld) = []) (hi : ∀ ld, C.inv (dst ld))
    (hseg : ∀ ld, SegU K A L g (C.pc d + 1) ((p, .pred (PTX.laneOf L g == ld)) ::
      (r, .bits 32 (BitVec.ofNat 64 ld)) :: facts d) (C.pc (dst ld)) (facts (dst ld))) :
    C.StepAt d := by
  refine ⟨fun _ => ⟨_, hc, rfl, hguard⟩, ?_⟩
  intro t e u ins hat _ hcode hf
  obtain ⟨hpc, hsub, hacc, hft, hF0⟩ := (hframe d t).mp hat
  have hAt : At t (C.pc d) (facts d) := ⟨hpc, hsub.trans hs, hacc.trans ha, hft, hF0⟩
  obtain rfl := Option.some.inj (hcode.symm.trans hc)
  obtain ⟨mk, inst, ld, rfl, rfl⟩ := electFiring hf
  have hv : At (setReg t r (.bits 32 (BitVec.ofNat 64 ld))) (C.pc d)
      ((r, .bits 32 (BitVec.ofNat 64 ld)) :: facts d) :=
    ⟨hAt.1, hAt.2.1, hAt.2.2.1, hAt.2.2.2.1, Function.update_self ..,
      holds_update hAt.2.2.2.2 (fun q hq he => hr (he ▸ List.mem_map_of_mem hq))⟩
  have ht := At.set (r := p) (v := .pred (PTX.laneOf L g == ld)) hv (fun q hq he => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hrp he
    · exact hp (he ▸ List.mem_map_of_mem hq))
  obtain ⟨u, hrun, hu⟩ := siteTail (C := C) (d := dst ld) ht (hseg ld)
    (fun u ht => (hframe (dst ld) u).mpr ⟨ht.1, ht.2.1.trans (hs' ld).symm,
      ht.2.2.1.trans (ha' ld).symm, ht.2.2.2.1, ht.2.2.2.2⟩) (hi ld)
  exact .inl (.inr ⟨dst ld, u, hn mk inst ld, hrun, hu⟩)

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The commit sites of the code

Every `tcgen05.commit` of the decoded program is at pc 1982, 2105 or 2148 (the MMA lane's commits
to `bar_q_utccp`, `qk_done` and `sv_done`): a static scan evaluated once (`commitSites`), so a
commit event of a consistent execution is at one of them (`commit_pcs`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5 PTX.V5.Domain

variable {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}

set_option maxRecDepth 100000 in
private theorem commitSites :
    OpPcsFast kernel.code (fun op => opEventClass op == .tcCommit) [1982, 2105, 2148] = true := by
  decide +kernel

/-- **The commit sites**: a commit event of a consistent execution is at pc 1982, 2105 or 2148. -/
theorem commit_pcs (hX : Consistent l kernel A m X) {i : EvId} {pc : Nat}
    {sp : TcCommit.Spec} (he : X.get i = some ⟨pc, .tc (.commit sp)⟩) :
    pc ∈ [1982, 2105, 2148] := by
  rcases PTX.V5.Core.get_source hX he with ⟨_, hf⟩ | ⟨_, ins, _, _, hc, hf⟩
  · cases hf
  have hclass : opEventClass ins.op = .tcCommit := by
    have h := fires_eventClass hf
    generalize opEventClass ins.op = c at h ⊢
    cases c <;> first | rfl | cases h
  exact OpPcsFast.mem commitSites hc (by rw [hclass]; rfl)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

section
public section

/-! # The classes of `Unsafe` the decoded code excludes: CLC, matrix, cluster

Static scans of the decoded program, each evaluated once (`decide +kernel`) and delegated to
`Lemmas.V5.Cert.StaticSafe`: no cancellation request (`noClcUnsafe`), no warp matrix instruction
(`noMatrixUnsafe`), no cluster collective (`noClusterFault`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5.Cert

variable {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}

/-! ### Cancellation, matrix and cluster instructions -/

private theorem noClcCode : kernel.code.all (fun ins => !Scan.clcOp ins.op) = true := by
  decide +kernel

/-- No cancellation request is issued. -/
theorem noClcIssue (hX : Consistent l kernel A m X) {i : EvId} {s : Clc.Spec}
    {targets : List Nat} (hi : X.ClcIssue i s targets) : False := by
  obtain ⟨_, he⟩ := hi
  exact noClcIssue_of_scan hX noClcCode he

/-- **ERR-CLC**: no cancellation request, so no cancellation fault. -/
theorem noClcUnsafe (hX : Consistent l kernel A m X) : ¬ ClcUnsafe l X :=
  noClcUnsafe_of_scan hX noClcCode

private theorem noMatrixCode : kernel.code.all (fun ins => !Scan.matrixOp ins.op) = true := by
  decide +kernel

/-- **No event is a warp-level matrix instruction.** -/
theorem noMatrixEvent (hX : Consistent l kernel A m X) {i : EvId} {e : Event}
    (he : X.get i = some e) : isMatrix e = false := by
  obtain ⟨pc, kind⟩ := e
  cases kind <;> try rfl
  exact (noMatrix_of_scan hX noMatrixCode he).elim

/-- **ERR-WARP-MATRIX**: the kernel issues no warp-level matrix instruction. -/
theorem noMatrixUnsafe (hX : Consistent l kernel A m X) : ¬ MatrixUnsafe l A X :=
  not_matrixUnsafe_of_none l fun _ _ h => noMatrixEvent hX h

private theorem noClusterCode : kernel.code.all (fun ins => !Scan.clusterOp ins.op) = true :=
  scanStaticFlags_mem (proj := StaticFlags.noCluster)
    (fun f ⟨_, op⟩ => by cases op <;> rfl) rfl
    (show Exhaustive.staticFlags.noCluster = true by decide +kernel)

theorem noClusterEvent (hX : Consistent l kernel A m X) {i : EvId} {pc : Nat} {op : ClusterOp}
    (he : X.get i = some ⟨pc, .cluster op⟩) : False :=
  noClusterEvent_of_scan hX noClusterCode he

/-- **ERR-CLUSTER-BARRIER**: an exit record cannot fail, and no cluster collective is issued. -/
theorem noClusterFault (hX : Consistent l kernel A m X) : ¬ ClusterFault l X :=
  noClusterFault_of_scan hX noClusterCode

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # The classes of `Unsafe` the decoded code excludes: commits and stores

Every Tensor Core commit is a one-CTA commit of a one-CTA cluster (`noTcCommitUnsafe`), and every
tensor store a plain tile write with no bulk copy at all (`noTensorStoreUnsafe`): static scans of
the decoded program, each evaluated once. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

variable {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}

/-! ### Tensor Core commits -/

set_option maxRecDepth 100000 in
private theorem noPairCommits :
    kernel.code.all (fun ins => match ins.op with
      | .tcCommit .two .. => false
      | _ => true) = true := by
  decide +kernel

private theorem commit_resolves {g pc base : Nat} {t : TState} {group : CtaGroup}
    {off : Int} {mask : Option Opnd} {sp : TcCommit.Spec} {u : Option TState}
    (hg : g < l.threads)
    (hf : Fires pc (eventTmpl A l g t (.tcCommit group base off mask)) ⟨pc, .tc (.commit sp)⟩ u) :
    ∃ b bits, TcCommit.resolve l group (g / l.block) b bits = some sp := by
  have resolved (b : Loc) (bits : BitVec 16)
      (h : Fires pc (ofExec (match TcCommit.resolve l group (g / l.block) b bits with
        | some s => .ok (.tc (.commit s) (next t))
        | _ => .error .badValue)) ⟨pc, .tc (.commit sp)⟩ u) :
      ∃ b bits, TcCommit.resolve l group (g / l.block) b bits = some sp := by
    cases hSpec : TcCommit.resolve l group (g / l.block) b bits with
    | none => simp [hSpec, ofExec, Fires] at h
    | some s =>
      simp only [hSpec, ofExec, Fires] at h
      cases h.1
      exact ⟨b, bits, hSpec⟩
  cases hb : mbarClusterLoc l g t base off with
  | error f => simp [eventTmpl, tcCommitTmpl, hg, hb, bind, Except.bind, ofExec, Fires] at hf
  | ok b =>
    cases mask with
    | none =>
      apply resolved b (BitVec.ofNat 16 (2 ^ l.rankOfCta b.cta))
      cases hSpec : TcCommit.resolve l group (g / l.block) b
          (BitVec.ofNat 16 (2 ^ l.rankOfCta b.cta)) <;>
        simpa only [eventTmpl, tcCommitTmpl, hg, ↓reduceIte, hb, bind, Except.bind,
          hSpec, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] using hf
    | some mk =>
      cases hr : readBits l g t 16 mk with
      | error f =>
        simp [eventTmpl, tcCommitTmpl, hg, hb, hr, bind, Except.bind, ofExec, Fires] at hf
      | ok bits =>
        apply resolved b (BitVec.ofNat 16 bits.toNat)
        cases hSpec : TcCommit.resolve l group (g / l.block) b (BitVec.ofNat 16 bits.toNat) <;>
          simpa only [eventTmpl, tcCommitTmpl, hg, ↓reduceIte, hb, hr, bind, Except.bind,
            hSpec, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] using hf

/-- **ERR-TC-COMMIT**: every commit is a one-CTA commit, and the launch's clusters have one CTA,
so it resolves to an existing group of the issuing CTA. -/
theorem noTcCommitUnsafe {P : Params} (hpre : Pre P l m) (hX : Consistent l kernel A m X) :
    ¬ TcCommitUnsafe l X := by
  rintro ⟨⟨g, i⟩, sp, ⟨site, he⟩, hbad⟩
  have hg := V5.Frame.lt_of_get hX he
  rcases get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, _, hc, hf⟩
  · cases hf
  have hclass : opEventClass ins.op = .tcCommit := by
    have h := fires_eventClass hf
    cases hc : opEventClass ins.op <;> simp_all [EventInClass]
  cases hi : ins.op <;> simp only [hi, opEventClass] at hclass
  all_goals try contradiction
  all_goals try (split at hclass <;> contradiction)
  case tcCommit group base off mask =>
    cases group
    case two =>
      have h := List.all_eq_true.mp noPairCommits ins (List.mem_of_getElem? hc)
      simp [hi] at h
    case one =>
      rw [hi] at hf
      obtain ⟨b, bits, hr⟩ := commit_resolves hg hf
      have hsz (k : Nat) : l.clusterSizeAt k = 1 := by
        simp [Launch.clusterSizeAt, hpre.clusterPlaces, gridPlace, Dim3.prod]
      have hloc (n k c : Nat) : l.locate n k c = (k + c, 0) := by
        rw [Launch.locate_regular (fun k => by
          change l.clusterSizeAt k = l.clusterSize.val
          rw [hsz, hpre.clusterSize]), hpre.clusterSize, Nat.div_one, Nat.mod_one]
      have hstart (k : Nat) : l.clusterStart k = k := by
        induction k with
        | zero => rfl
        | succ k ih => rw [Launch.clusterStart, ih, hsz]
      unfold TcCommit.resolve at hr
      split at hr
      · rename_i hValid
        have hGrid : g / l.block < l.grid := hValid.2.1
        cases hr
        refine hbad ⟨hg, ?_, ?_⟩
        · simp [TcCommit.resolve, hValid]
        · simp [Launch.ctaGroup_one, Launch.peerCta, Launch.clusterOfCta, Launch.rankOfCta,
            Launch.clusterSizeOf, hloc, hstart, hsz, hGrid]
      · cases hr

/-! ### Tensor stores and bulk copies -/

private def plainTileStore : Op → Bool
  | .cpTensorStore _ _ _ _ _ .tile none => true
  | op => !PTX.V5.Cert.Scan.tensorStoreOp op

private theorem plainTileStoreCode :
    kernel.code.all (fun i => plainTileStore i.op) = true := by
  decide +kernel

/-- Every issued tensor store resolves to a valid tile write without a reduction. -/
theorem tensorStoreForm (hX : Consistent l kernel A m X) {i : EvId} {addr : Nat}
    {s : TensorStore.Spec} (hi : X.TensorStoreIssue i addr s) :
    TensorStore.Valid (i.1 / l.block) s ∧ s.rows = none ∧ s.reduce = none := by
  obtain ⟨_, he⟩ := hi
  rcases get_source hX he with ⟨_, hf⟩ | ⟨_, ins, _, _, hCode, hf⟩
  · cases hf
  have hclass : PTX.V5.opEventClass ins.op = .tensorStore := by
    have h := PTX.V5.fires_eventClass hf
    generalize PTX.V5.opEventClass ins.op = c at h ⊢
    cases c <;> first | rfl | cases h
  have hs := List.all_eq_true.mp plainTileStoreCode ins (List.mem_of_getElem? hCode)
  cases hIns : ins.op <;> simp only [hIns, PTX.V5.opEventClass] at hclass
  all_goals try contradiction
  all_goals try (split at hclass <;> contradiction)
  case cpTensorStore map cs r off policy mode reduce =>
    cases mode <;> cases reduce <;>
      simp [hIns, plainTileStore, PTX.V5.Cert.Scan.tensorStoreOp] at hs
    rw [hIns] at hf
    exact fires_cpTensorStore_form hf addr s rfl

private theorem noBulkCode :
    kernel.code.all (fun ins => !PTX.V5.Cert.Scan.bulkOp ins.op) = true := by
  decide +kernel

/-- No bulk copy is issued. -/
theorem noCopy (hX : Consistent l kernel A m X) {i : EvId} {s : AsyncCopy.Spec}
    (hc : X.Copy i s) : False :=
  PTX.V5.Cert.noCopy_of_scan hX noBulkCode hc

/-- **ERR-REDUCTION-NO-RULE**: every tensor store is a plain tile write and no bulk copy is
issued, so no reduction is performed. -/
theorem noTensorStoreUnsafe (hX : Consistent l kernel A m X) : ¬ TensorStoreUnsafe A X := by
  rintro (⟨i, o, red, _, _, ho, hRed, _⟩ | hCopy)
  · obtain ⟨⟨address, hi⟩, _⟩ := hX.store i o ho
    change o.spec.reduce = some red at hRed
    rw [(tensorStoreForm hX hi).2.2] at hRed
    cases hRed
  · exact TensorStore.not_copyReduceNoRule_of_none
      (fun _ _ hc _ => (noCopy hX hc).elim) hCopy

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # The asynchronous accessors of shared memory, from the code

Static scans of the decoded program, each evaluated once (`decide +kernel`): no bulk prefetch is
issued (`noBulkPrefetch`); every tensor store is at a pc of warpgroup 0's code, `[103, 1842)`
(`store_pc`), and every tensor load at a pc of the MMA or TMA warp's code, `[1850, 2332)`
(`load_pc`). With no linear copy (`noCopy`) and no cancellation request (`noClcIssue`), an
asynchronous access of a shared byte is an MMA operand read, a tensor store's source read or a
tensor load's destination write, each of one byte (`async_shared_ref`, from `shared_intent`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5 PTX.V5.Cert PTX.V5.Core PTX.V5.Domain

variable {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}

private theorem noPrefetchCode :
    kernel.code.all (fun ins => !Scan.bulkPrefetchOp ins.op) = true := by
  decide +kernel

/-- No bulk prefetch is issued. -/
theorem noBulkPrefetch (hX : Consistent l kernel A m X) {i : EvId} {a : Acc}
    (h : X.BulkPrefetch i a) : False := by
  obtain ⟨_, he⟩ := h
  exact noBulkPrefetch_of_scan hX noPrefetchCode he

private theorem noTensorPrefetchCode :
    kernel.code.all (fun ins => !Scan.tensorPrefetchOp ins.op) = true := by
  decide +kernel

/-- No tensor prefetch is issued. -/
theorem noTensorPrefetch (hX : Consistent l kernel A m X) {i : EvId} {a : Nat}
    {s : TensorPrefetch.Spec} (h : X.TensorPrefetchIssue i a s) : False :=
  noTensorPrefetch_of_scan hX noTensorPrefetchCode h

/-- Every instruction `p` selects is at a position in `[lo, hi)`. -/
private def InRange (p : Op → Bool) (lo hi : Nat) : Bool :=
  kernel.code.zipIdx.all fun x => !p x.1.op || (decide (lo ≤ x.2) && decide (x.2 < hi))

private theorem inRange_mem {p : Op → Bool} {lo hi : Nat} (h : InRange p lo hi = true) {pc : Nat}
    {ins : Instr} (hc : kernel.code[pc]? = some ins) (hp : p ins.op = true) :
    lo ≤ pc ∧ pc < hi := by
  have hmem : (ins, pc) ∈ kernel.code.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simpa using hc
  have h' := List.all_eq_true.mp h (ins, pc) hmem
  simpa only [hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] using h'

private theorem storeRange : InRange tensorStoreOp 103 1842 = true := by decide +kernel
private theorem loadRange : InRange Scan.tensorOp 1850 2332 = true := by decide +kernel

/-- **A tensor store is warpgroup 0's**: its pc is in `[103, 1842)`. -/
theorem store_pc (hX : Consistent l kernel A m X) {i : EvId} {e : Event} (he : X.get i = some e)
    {a : Nat} {s : TensorStore.Spec} (hk : e.kind = .tensorStore a s) :
    103 ≤ e.pc ∧ e.pc < 1842 := by
  rcases get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, -, hc, hf⟩
  · rw [hk] at hf; cases hf
  · exact inRange_mem storeRange hc (fires_tensorStore_op hf hk)

/-- **A tensor load is the MMA or TMA warp's**: its pc is in `[1850, 2332)`. -/
theorem load_pc (hX : Consistent l kernel A m X) {i : EvId} {e : Event} (he : X.get i = some e)
    {a : Nat} {s : TensorCopy.Spec} (hk : e.kind = .tensorIssue a s) :
    1850 ≤ e.pc ∧ e.pc < 2332 := by
  rcases get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, -, hc, hf⟩
  · rw [hk] at hf; cases hf
  · have h : EventInClass (opEventClass ins.op) (.tensorIssue a s) := hk ▸ fires_eventClass hf
    have hclass : opEventClass ins.op = .tensorIssue := by
      cases hOp : opEventClass ins.op <;> simp_all [EventInClass]
    refine inRange_mem loadRange hc ?_
    cases hOp : ins.op <;> simp only [hOp, opEventClass, Scan.tensorOp] at hclass ⊢
    all_goals first | contradiction | (split at hclass <;> contradiction)

/-- The accessors an asynchronous stage may have at a shared byte: an MMA operand read, a tensor
store's source read or a tensor load's destination write, each of one byte. -/
abbrev AsyncShRef (X : Execution) (i : EvId) (p : AsyncCopy.Part) (a : Acc) : Prop :=
  (∃ isB idx, p = .mmaRead isB idx ∧ a.size = 1 ∧ X.MmaFootprint i isB idx a.loc) ∨
    (∃ x y k s addr, p = .read (.store x y k) ∧ X.TensorStoreIssue i addr s ∧
      TensorStore.readLoc s x y k = some a.loc ∧ a.size = 1) ∨
    (∃ x y k s addr, p = .write (.load x y k) ∧ X.TensorIssue i addr s ∧
      TensorCopy.writeLoc s x y k = some a.loc ∧ a.size = 1)

/-- **The asynchronous accessors of a shared byte**, each a one-byte footprint. -/
theorem async_shared_ref (hX : Consistent l kernel A m X) {i : EvId} {p : AsyncCopy.Part}
    {a : Acc} {w : Bool} (h : X.Intent (.async i p) a w) {b : Loc} (hc : a.Covers b)
    (hs : b.space = .shared) : AsyncShRef X i p a := by
  rcases Execution.shared_intent h hc hs with ⟨e, he, -⟩ | ⟨i', isB, idx, he⟩ |
    ⟨i', x, y, k, he⟩ | ⟨i', x, y, k, he⟩ | ⟨i', c, s, tg, -, hi, -⟩ | ⟨i', q, s, -, hi⟩ |
    ⟨i', -, hi⟩
  · cases he
  · cases he
    obtain ⟨-, hsz, hf⟩ := h
    exact .inl ⟨isB, idx, rfl, hsz, hf⟩
  · cases he
    obtain ⟨-, s, addr, hi, hl, hsz⟩ := h
    exact .inr (.inl ⟨x, y, k, s, addr, rfl, hi, hl, hsz⟩)
  · cases he
    obtain ⟨-, s, addr, hi, hl, hsz⟩ := h
    exact .inr (.inr ⟨x, y, k, s, addr, rfl, hi, hl, hsz⟩)
  · exact (noClcIssue hX hi).elim
  · exact (noCopy hX hi).elim
  · exact (noBulkPrefetch hX hi).elim

/-- **The accessors of an asynchronous byte**, wherever it is: an MMA operand read, a tensor
store's source read, write or old-value read, or a tensor load's source read or destination
write, each of one byte. -/
theorem async_ref (hX : Consistent l kernel A m X) {i : EvId} {p : AsyncCopy.Part} {a : Acc}
    {w : Bool} (h : X.Intent (.async i p) a w) :
    AsyncShRef X i p a ∨
      (∃ x y k s addr, (p = .write (.store x y k) ∨ p = .old (.store x y k)) ∧
        X.TensorStoreIssue i addr s ∧ TensorStore.writeLoc s x y k = some a.loc ∧ a.size = 1) ∨
      (∃ x y k s addr, p = .read (.load x y k) ∧ X.TensorIssue i addr s ∧
        TensorCopy.readLoc s x y k = some a.loc ∧ a.size = 1) := by
  obtain ⟨-, hF⟩ := h
  rcases p with s | s | s | t | _ | _ | _ | _ | ⟨isB, idx⟩ | _ | _
  · rcases s with _ | ⟨x, y, k⟩ | ⟨x, y, k⟩ | c | ⟨x, y, k⟩ | j <;>
      simp only [Execution.AsyncFootprint] at hF
    · rcases hF with ⟨s, hc, -⟩ | hb
      · exact (noCopy hX hc).elim
      · exact (noBulkPrefetch hX hb).elim
    · obtain ⟨s, addr, hi, hl, hz⟩ := hF
      exact .inr (.inr ⟨x, y, k, s, addr, rfl, hi, hl, hz⟩)
    · obtain ⟨s, addr, hi, hl, hz⟩ := hF
      exact .inl (.inr (.inl ⟨x, y, k, s, addr, rfl, hi, hl, hz⟩))
    · obtain ⟨s, addr, hi, -⟩ := hF
      exact (noTensorPrefetch hX hi).elim
  · rcases s with _ | ⟨x, y, k⟩ | ⟨x, y, k⟩ | c | ⟨x, y, k⟩ | j <;>
      simp only [Execution.AsyncFootprint] at hF
    · obtain ⟨s, hc, -⟩ := hF
      exact (noCopy hX hc).elim
    · obtain ⟨s, addr, hi, hl, hz⟩ := hF
      exact .inl (.inr (.inr ⟨x, y, k, s, addr, rfl, hi, hl, hz⟩))
    · obtain ⟨s, addr, hi, hl, hz⟩ := hF
      exact .inr (.inl ⟨x, y, k, s, addr, .inl rfl, hi, hl, hz⟩)
    · obtain ⟨s, tg, hi, -⟩ := hF
      exact (noClcIssue hX hi).elim
    · obtain ⟨s, hc, -⟩ := hF
      exact (noCopy hX hc).elim
  · rcases s with _ | ⟨x, y, k⟩ | ⟨x, y, k⟩ | c | ⟨x, y, k⟩ | j <;>
      simp only [Execution.AsyncFootprint] at hF
    · obtain ⟨s, addr, hi, -, hl, hz⟩ := hF
      exact .inr (.inl ⟨x, y, k, s, addr, .inr rfl, hi, hl, hz⟩)
    · obtain ⟨s, r, hc, -⟩ := hF
      exact (noCopy hX hc).elim
  all_goals simp only [Execution.AsyncFootprint] at hF
  obtain ⟨hsz, hf⟩ := hF
  exact .inl (.inl ⟨isB, idx, rfl, hsz, hf⟩)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section
-- Merged from StaticAsync.lean
/-! # No `cp.async.mbarrier.arrive`

A static scan of the decoded program, evaluated once (`decide +kernel`): no instruction is a
`cp.async.mbarrier.arrive`, so no event of a consistent execution is an asynchronous arrive-on
(`noAsyncArrive`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5.Cert

variable {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}

private theorem noAsyncArriveCode :
    kernel.code.all (fun ins => !Scan.asyncArriveOp ins.op) = true := by
  decide +kernel

/-- No asynchronous arrive-on is issued. -/
theorem noAsyncArrive (hX : Consistent l kernel A m X) {i : EvId} {lc : Loc} {noinc : Bool}
    (h : X.AsyncArrive i lc noinc) : False := by
  obtain ⟨_, he⟩ := h
  exact noAsyncArrive_of_scan hX noAsyncArriveCode he

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from StaticClc.lean
/-! # No cancellation request, as a fact of the trace

The trace form of `noClcIssue` (`Lib/StaticCode.lean`, the static scan `Top/Safe/NoClc.lean`
uses): no event of a consistent execution is a cluster launch control request. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}

/-- **No event is a cancellation request.** -/
theorem no_clcGet (hX : Consistent l kernel A m X) {i : EvId} {pc : Nat} {sp : Clc.Spec}
    {tg : List Nat} : X.get i ≠ some ⟨pc, .clcIssue sp tg⟩ :=
  fun he => noClcIssue hX ⟨pc, he⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from NoBarArrive.lean
/-! # The kernel has no `bar.arrive`

A static check of the code, for the named-barrier tools that need every arrival to be a
`bar.sync` (`Fact kernel.NoBarArrive`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- **No instruction of the kernel is a `bar.arrive`.** -/
theorem kernel_noBarArrive : kernel.NoBarArrive := by
  unfold Kernel.NoBarArrive
  decide +kernel

@[expose]
instance : Fact kernel.NoBarArrive := ⟨kernel_noBarArrive⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from MmaCollector.lean
/-! # No MMA of the code reuses a collector buffer

A static scan: every `tcgen05.mma` of the code has the collector usage `fill` or `discard` for A
and B, so every issue's `Collectors` reuse nothing and `CollectorSafe` holds
(`collectorSafe_of_scan`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5.Cert

noncomputable section

private theorem noReuseCode : kernel.code.all (fun i => noReuseOp i.op) = true := by
  decide +kernel

/-- **No MMA issue reuses a collector buffer.** -/
theorem mmaNoReuse {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) {i : EvId} {dst : Nat} {s : TcMma.OperandSpec}
    {acc : Bool} {mask : List Nat} (hi : X.MmaIssue i dst s acc mask) :
    s.collector.a.reuses = false ∧ s.collector.b.reuses = false :=
  mmaNoReuse_of_scan hX noReuseCode hi

/-- **`CollectorSafe`**: no issue reuses a buffer. -/
theorem collectorSafe_mma {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) : TcMma.CollectorSafe X :=
  collectorSafe_of_scan hX noReuseCode

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # Uniform guards and canonical mbarrier polling loops -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5 PTX.V5.Domain

variable {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}

private theorem noUniformGuards : kernel.code.all (fun ins => !laneCompared ins) = true := by
  decide +kernel

/-- No instruction compares a guard or a branch index between lanes. -/
theorem noWarpDivergent : ¬ WarpDivergent l kernel A X :=
  noWarpDivergent_of_flags noUniformGuards

/-- Every mbarrier poll belongs to a canonical spin. -/
theorem poll_canonical (hX : Consistent l kernel A m X) {i : EvId} {site parity : Nat}
    {b : Loc} {ok acquire : Bool} {scope : MbarScope}
    (he : X.get i = some ⟨site, .wait b parity ok acquire scope⟩) :
    ∃ exit, kernel.CanonicalSpin site exit :=
  PollV5.poll_canonical hX he

/-- A polling event comes from one of the sixteen mbarrier waits. -/
theorem poll_pcs (hX : Consistent l kernel A m X) {i : EvId} {site parity : Nat}
    {b : Loc} {ok acquire : Bool} {scope : MbarScope}
    (he : X.get i = some ⟨site, .wait b parity ok acquire scope⟩) :
    site ∈ [264, 272, 1184, 1931, 1983, 2012, 2107, 2205, 2209, 2234, 2245, 2446, 2534, 2644,
      2677, 2684] :=
  PollV5.poll_pcs hX he

/-- Every poll is a canonical spin. -/
theorem noPollShapeUnsafe (hX : Consistent l kernel A m X) : ¬ PollShapeUnsafe kernel X := by
  rintro ⟨i, pc, b, q, ok, acq, sc, he, hn, _⟩
  exact hn (poll_canonical hX he)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

public section

/-! # Guarded synchronization

The decoded program has no releasing store, no atomic and no thread fence (static scans, evaluated
once), and every poll spins (`poll_canonical`). Synchronization is guarded where no mbarrier
record faults (`guardedOfNoObjectFault`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5.Cert

variable {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}

private theorem noReleaseCode : kernel.code.all (fun ins => !PTX.releaseOp ins.op) = true := by
  decide +kernel

/-- No write releases. -/
theorem noReleasingStore (hX : Consistent l kernel A m X) {i : EvId} {pc : Nat} {a : Acc}
    {bs : List Byte} (he : X.get i = some ⟨pc, .wr a bs⟩) : a.release = false :=
  noReleasingStore_of_scan hX noReleaseCode he

private theorem noAtomicCode : kernel.code.all (fun ins => !atomicOp ins.op) = true := by
  decide +kernel

/-- No event is an atomic. -/
theorem noAtomicEvent (hX : Consistent l kernel A m X) {i : EvId} {pc : Nat} {a : Acc}
    {old : List (Option Byte)} {new : Option (List Byte)}
    (he : X.get i = some ⟨pc, .rmw a old new⟩) : False :=
  noAtomicEvent_of_scan hX noAtomicCode he

private theorem noThreadFenceCode :
    kernel.code.all (fun ins => !threadFenceOp ins.op) = true := by
  decide +kernel

/-- No event is a thread fence. -/
theorem noThreadFence (hX : Consistent l kernel A m X) {i : EvId} {s : FenceSem}
    {scope : MbarScope} : ¬ X.ThreadFence i s scope :=
  noThreadFence_of_scan hX noThreadFenceCode

/-- **Fault-free object histories make synchronization guarded.** -/
theorem guardedOfNoObjectFault (hX : Consistent l kernel A m X)
    (hf : ∀ mb r, r ∈ X.objects mb → r.fault = none) : SyncGuarded l kernel X :=
  guarded_of_scans hX noReleaseCode noAtomicCode noThreadFenceCode
    (fun _ _ _ _ _ _ he => poll_canonical hX he) hf

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # No strong operation

Every memory instruction of the decoded program is weak (a static scan, evaluated once), so no
thread access is strong (`noStrongAccess`). The program has no matrix or atomic instructions that
can emit these accesses. Every tensor store is a plain tile write (`tensorStoreForm`) and
there is no bulk copy (`noCopy`). So no operation is strong at any scope (`not_strongScoped`) and
the strong pairs that `Race` exempts are ordered vacuously (`strongOrdered`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}

section
variable {A : List Assumption} {L : Launch} {g : Nat} {t : TState}


private def weakAccessOp : Op → Bool
  | .mem a => decide (a.sem = .weak)
  | .matrix _ => false
  | _ => true

private def weakAccessTmpl : Tmpl → Prop
  | .read a _ | .write a _ _ => ¬ a.Strong
  | _ => True

private theorem elemAcc_notStrong {r : Exec Loc} {n c j : Nat} {a : Acc}
    (h : (r >>= fun loc => elemAcc loc n c j) = .ok a) : ¬ a.Strong := by
  cases r with
  | error f => cases h
  | ok loc =>
    obtain ⟨ha, hr, hl⟩ := elemAcc_weak (show elemAcc loc n c j = .ok a from h)
    simp [Acc.Strong, ha, hr, hl]

private theorem accessTmpl_weakAccess {a : MemAccess} (hs : a.sem = .weak) :
    weakAccessTmpl (accessTmpl A L g t a) := by
  have ha : ∀ {acc : Acc}, accessAcc L g t a = .ok acc → ¬ acc.Strong := by
    intro acc h
    obtain ⟨ha, hr, hl⟩ := accessAcc_weak h hs
    simp [Acc.Strong, ha, hr, hl]
  unfold accessTmpl bulkInitTmpl
  dsimp only
  repeat' split
  all_goals first | trivial | exact ha ‹_› | simp [weakAccessTmpl, Acc.Strong]

private theorem memTmpl_weakAccess {a : MemAccess} (hs : a.sem = .weak) :
    weakAccessTmpl (memTmpl A L g t a) := by
  have ha := accessTmpl_weakAccess (A := A) (L := L) (g := g) (t := t) hs
  unfold memTmpl
  repeat' first
    | exact ha
    | unfold loadTmpl storeTmpl atomTmpl
    | dsimp only
    | split
  all_goals first
    | trivial
    | exact elemAcc_notStrong ‹_›
    | simp [hs] at *

private theorem fires_weakRead {op : Op} {pc epc : Nat} {a : Acc} {bs : List (Option Byte)}
    {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) ⟨epc, .rd a bs⟩ o)
    (hop : weakAccessOp op = true) : ¬ a.Strong := by
  have hclass := PTX.V5.fires_eventClass hf
  cases op
  case mem ma =>
    obtain ⟨k, hk⟩ := PTX.V5.Domain.fires_read_tmpl hf
    have h := memTmpl_weakAccess (A := A) (L := L) (g := g) (t := t)
      (show ma.sem = .weak by simpa [weakAccessOp] using hop)
    change memTmpl A L g t ma = .read a k at hk
    simpa [hk, weakAccessTmpl] using h
  case matrix => cases hop
  case fence f => cases f <;> cases hclass
  all_goals
    simp only [PTX.V5.opEventClass] at hclass
    repeat' split at hclass
    all_goals cases hclass

private theorem fires_weakWrite {op : Op} {pc epc : Nat} {a : Acc} {bs : List Byte}
    {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) ⟨epc, .wr a bs⟩ o)
    (hop : weakAccessOp op = true) : ¬ a.Strong := by
  have hclass := PTX.V5.fires_eventClass hf
  rcases PTX.V5.Domain.fires_write_tmpl hf with ⟨u, hw⟩ | ⟨u, _, ha⟩
  swap
  · rw [ha]
    simp [Acc.Strong]
  cases op
  case mem ma =>
    have h := memTmpl_weakAccess (A := A) (L := L) (g := g) (t := t)
      (show ma.sem = .weak by simpa [weakAccessOp] using hop)
    change memTmpl A L g t ma = .write a bs u at hw
    simpa [hw, weakAccessTmpl] using h
  case matrix => cases hop
  case fence f => cases f <;> cases hclass
  case tcAlloc =>
    simp only [eventTmpl, tcTmpl, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hw
    repeat' (first | split at hw | simp [ofExec] at hw)
  all_goals
    simp only [PTX.V5.opEventClass] at hclass
    repeat' split at hclass
    all_goals cases hclass

end

private theorem noStrongCode : kernel.code.all (fun ins => weakAccessOp ins.op) = true := by
  decide +kernel

/-- No thread access is strong. -/
theorem noStrongAccess (hX : Consistent l kernel A m X) {i : EvId} {a : Acc} {w : Bool}
    (h : X.Access i a w) : ¬ a.Strong := by
  have hop : ∀ ins ∈ kernel.code, weakAccessOp ins.op = true :=
    List.all_eq_true.mp noStrongCode
  rcases h with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨old, new, ⟨pc, he⟩⟩
  · rcases PTX.V5.Core.get_source hX he with ⟨_, hu⟩ | ⟨_, ins, _, _, hc, hf⟩
    · cases hu
    exact fires_weakRead hf (hop _ (List.mem_of_getElem? hc))
  · rcases PTX.V5.Core.get_source hX he with ⟨_, hu⟩ | ⟨_, ins, _, _, hc, hf⟩
    · cases hu
    exact fires_weakWrite hf (hop _ (List.mem_of_getElem? hc))
  · exact (noAtomicEvent hX he).elim

/-- No operation is strong at any scope. -/
theorem not_strongScoped (hX : Consistent l kernel A m X) (r : AsyncCopy.Ref) (a : Acc)
    (g : Nat) : ¬ StrongScoped l X r a g := by
  intro h
  unfold StrongScoped at h
  split at h
  · obtain ⟨⟨w, hw⟩, hs, -⟩ := h
    exact noStrongAccess hX hw hs
  all_goals first
    | (obtain ⟨⟨addr, s, op, hi, hr⟩, -⟩ := h
       rw [(tensorStoreForm hX hi).2.2] at hr
       cases hr)
    | (obtain ⟨s, -, -, hc, -⟩ := h; exact noCopy hX hc)
    | (obtain ⟨s, -, hc, -⟩ := h; exact noCopy hX hc)
    | exact h

/-- **The strong pairs are ordered**: there are none. -/
theorem strongOrdered (hX : Consistent l kernel A m X) : StrongOrdered l X :=
  fun e _ a _ _ _ _ _ ⟨h1, _⟩ => (not_strongScoped hX e a _ h1).elim

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

end

section

public section

/-! # A covering write has a byte at every place it covers

Every write of the decoded program writes as many bytes as its access is wide (a static scan,
`sizedWrite`); the asynchronous writes are the tensor loads' and stores' single bytes (the program
makes no atomic, no bulk copy and no cancellation request). The form is tml-fa4's
(`Protocol/Operands.lean`'s `wbyte_of_write`), restated on this kernel's program: the second half
of `Step.StoreDone.VisibleReadSources`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5.Cert

variable {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}

private theorem sizedCode :
    kernel.code.all (fun i => Scan.sizedWrite i.op) = true := by
  decide +kernel

/-- **A covering write has a byte at the place.** -/
theorem wbyte_of_write (hX : Consistent l kernel A m X) {w : AsyncCopy.Ref} {a : Acc}
    {bs : List Byte} {lc : Loc} (hw : X.MemWrites w a bs) (hc : a.Covers lc) :
    ∃ v, wbyte a bs lc = some v := by
  have hlen : bs.length = a.size → ∃ v, wbyte a bs lc = some v := fun h => by
    obtain ⟨-, -, h1, h2⟩ := hc
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  apply hlen
  rcases w with ⟨g, k⟩ | ⟨i, part⟩
  · rcases hw with ⟨pc, he⟩ | ⟨old, pc, he⟩
    · exact write_length_of_scan hX sizedCode he
    · exact (noAtomicEvent hX he).elim
  · cases part
    case async.writeStore x y z =>
      obtain ⟨_, _, b, -, -, -, -, hs, rfl, -⟩ := hw
      rw [hs]; rfl
    case async.writeLoad x y z =>
      obtain ⟨_, _, b, -, -, -, -, hs, rfl, -⟩ := hw
      rw [hs]; rfl
    case async.writeCopy =>
      obtain ⟨s, hcp, -⟩ := hw
      exact (noCopy hX hcp).elim
    case async.writeElem j =>
      obtain ⟨s, hcp, -⟩ := hw
      exact (noCopy hX hcp).elim
    case async.writeCta =>
      obtain ⟨s, _, hi, -⟩ := hw
      exact (noClcIssue hX hi).elim
    all_goals exact hw.elim

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The CTA of a lane and register reads

-- domain: consistent
-/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A lane of the launch is in a CTA of the grid. -/
theorem cta_lt (hp : Pre P L m) (hg : g < L.threads) : g / L.block < L.grid := by
  have hb : 0 < L.block := by rw [hp.block]; decide
  exact (Nat.div_lt_iff_lt_mul hb).2 hg

/-- A 64-bit register read of a 64-bit word the facts give. -/
theorem readBits64_reg {t : TState} {r : Nat} {x : BitVec 64}
    (h : t.regs r = some (.bits 64 x)) : readBits L g t 64 (.reg r) = .ok x := by
  have hx : x.toNat % 18446744073709551616 = x.toNat := Nat.mod_eq_of_lt x.isLt
  simp [readBits, readReg, h, bind, Except.bind, pure, Except.pure, truncBits, hx]

/-- A 32-bit register read of a word the facts give. -/
theorem readBits32_reg {t : TState} {r w : Nat} {x : BitVec 64}
    (h : t.regs r = some (.bits w x)) : readBits L g t 32 (.reg r) = .ok (truncBits 32 x) := by
  simp [readBits, readReg, h, bind, Except.bind, pure, Except.pure]

/-- A cache-policy register holding a 64-bit word is a defined policy. -/
theorem pol_ok {t : TState} {r : Nat} {x : BitVec 64} (h : t.regs r = some (.bits 64 x)) :
    cachePolicyRead L g t (some (.reg r)) = .ok () := by
  simp only [cachePolicyRead, readBits64_reg (L := L) (g := g) h, bind, Except.bind, pure,
    Except.pure]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! ## The four published tensor maps are valid under `Pre` -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Geometry
open PTX TensorDescriptor

/-- The Q map's outer byte strides. -/
theorem mapQ_valid_of_pre {P : Params} {L : Launch} {mem0 : Mem0} (h : Pre P L mem0) :
    Valid (mapQ P.qBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.qClass) := by
  apply mapQ_valid
  · exact h.qAlign
  · exact ⟨by decide, by have := h.strideRange; omega⟩
  · exact ⟨by decide, by have := h.strideRange; omega⟩
  · refine ⟨?_, ?_⟩
    · omega
    · have := h.strideRange
      omega
  · exact ⟨h.sqPos, h.sqRange⟩
  · exact ⟨h.bPos, h.bRange⟩

/-- The O map's outer byte strides. -/
theorem mapO_valid_of_pre {P : Params} {L : Launch} {mem0 : Mem0} (h : Pre P L mem0) :
    Valid (mapO P.outBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.oClass) := by
  apply mapO_valid
  · exact h.outAlign
  · exact ⟨by decide, by have := h.strideRange; omega⟩
  · exact ⟨by decide, by have := h.strideRange; omega⟩
  · refine ⟨?_, ?_⟩
    · omega
    · have := h.strideRange
      omega
  · exact ⟨h.sqPos, h.sqRange⟩
  · exact ⟨h.bPos, h.bRange⟩

/-- The main KV map is valid: its row count is positive and below `2^31`. -/
theorem mapKv_valid_of_pre {P : Params} {L : Launch} {mem0 : Mem0} (h : Pre P L mem0) :
    Valid (mapKv P.kvBase P.numBlocks P.blockStride P.kvClass) := by
  apply mapKv_valid
  · exact h.kvAlign
  · refine ⟨?_, by have := h.rowsRange; omega⟩
    have hb : 0 < P.blockStride / 528 := by
      have := h.pagePos
      have := h.pageFits
      omega
    exact Nat.mul_pos h.numBlocksPos hb

/-- The extra KV map is valid when the extra cache is on. -/
theorem mapExtraKv_valid_of_pre {P : Params} {L : Launch} {mem0 : Mem0} (h : Pre P L mem0)
    (hextra : P.extra_topk ≠ 0) :
    Valid (mapExtraKv P.extraKvBase P.extraNumBlocks P.extraBlockStride P.extraKvClass) := by
  obtain ⟨hfirst, hblocks, -, hlast⟩ := h.extraPos (Nat.pos_of_ne_zero hextra)
  apply mapExtraKv_valid
  · exact h.extraKvAlign
  · refine ⟨?_, by have := h.extraRowsRange; omega⟩
    have hb : 0 < P.extraBlockStride / 528 := by omega
    exact Nat.mul_pos hblocks hb

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Geometry

end

section

public section

/-! # The CTA indices of the kernel's grid

The launch is the kernel's `(s_q, b, 1)` grid of single-CTA clusters (`Pre.clusterSize`,
`Pre.clusterPlaces`), so CTA `c` has block index `(c % s_q, c / s_q % b, 0)` (`ctaidOf_eq`, the
old tree's `Interface/LaunchTest.lean` proof) and every thread's `%ctaid.x` and `%ctaid.y` are below
`s_q` and `b`: the CTA-side premises of the index warp's invariant and sources. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0}

theorem ctaidOf_eq (hpre : Pre P L mem0) (c : Nat) :
    L.ctaidOf c = ⟨c % P.s_q, c / P.s_q % P.b, 0⟩ := by
  have hsz : L.clusterSize.val = 1 := hpre.clusterSize
  have hloc : ∀ (n k cc : Nat), L.locate n k cc = (k + cc, 0) := by
    intro n k cc
    rw [Launch.locate_regular (fun k => by rw [hpre.clusterPlaces, hsz]; rfl), hsz,
      Nat.div_one, Nat.mod_one]
  have hco : L.clusterOfCta c = c := by
    simp only [Launch.clusterOfCta, hloc, Nat.zero_add]
  have hrk : L.rankOfCta c = 0 := by
    simp only [Launch.rankOfCta, hloc]
  have hplace : L.clusterPlaces c = ⟨⟨c % P.s_q, c / P.s_q % P.b, 0⟩, ⟨1, 1, 1⟩,
      ⟨c % P.s_q, c / P.s_q % P.b, 0⟩, ⟨P.s_q, P.b, 1⟩⟩ := by
    rw [hpre.clusterPlaces]
    rfl
  simp only [Launch.ctaidOf, Launch.placeOf, hco, hplace, Launch.clusterCtaidOf, hrk,
    Dim3.coord]
  simp only [Nat.mod_one, Nat.div_one, Nat.zero_add, Nat.add_zero]

/-- **Every thread's CTA is a query row of the batch.** -/
theorem ctaid_lt (hpre : Pre P L mem0) (g : Nat) : ctaidX L g < P.s_q ∧ ctaidY L g < P.b := by
  have h1 := hpre.sqPos; have h2 := hpre.bPos; have h3 := hpre.sqLt; have h4 := hpre.bLt
  simp only [ctaidX, ctaidY, ctaidOf_eq hpre]
  constructor
  · rw [Nat.mod_eq_of_lt (by have := Nat.mod_lt (ctaOf L g) h1; omega)]; exact Nat.mod_lt _ h1
  · rw [Nat.mod_eq_of_lt (by have := Nat.mod_lt (ctaOf L g / P.s_q) h2; omega)]
    exact Nat.mod_lt _ h2

/-- **A launched thread's CTA is its query row of its batch**:
`ctaOf = %ctaid.y * s_q + %ctaid.x`. -/
theorem ctaOf_row (hpre : Pre P L mem0) {g : Nat} (hg : g < L.threads) :
    ctaOf L g = ctaidY L g * P.s_q + ctaidX L g := by
  have h1 := hpre.sqPos; have h2 := hpre.bPos; have h3 := hpre.sqLt; have h4 := hpre.bLt
  have hblk : 0 < L.block := by rw [hpre.block]; decide
  have hc : ctaOf L g < P.s_q * P.b := by
    rw [← hpre.grid]
    exact (Nat.div_lt_iff_lt_mul hblk).mpr hg
  have hb : ctaOf L g / P.s_q < P.b := (Nat.div_lt_iff_lt_mul h1).mpr (by rwa [Nat.mul_comm])
  have hx : ctaOf L g % P.s_q % 2 ^ 32 = ctaOf L g % P.s_q :=
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ h1) (by omega))
  have hy : ctaOf L g / P.s_q % P.b % 2 ^ 32 = ctaOf L g / P.s_q := by
    rw [Nat.mod_eq_of_lt hb]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [ctaidX, ctaidY, ctaidOf_eq hpre]
  rw [hx, hy]
  exact (Nat.div_add_mod' _ _).symm

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section
-- Merged from W0Sum.lean
/-! # The carried sum is the sum of the weights

The statistics a lane carries (`w0Carry`: the maximum `m` and the partial row sum `l`) keep the
invariant `l * 2 ^ m = Σ weights` of the columns the lane saw: a block rescales the old sum by
`2 ^ (m - m')` and adds its probabilities `2 ^ (sc s - m')`, whatever the new maximum `m'` is. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

/-- The weight of a score: `2 ^ (sc s)`, zero for a dropped column. -/
@[expose]
def w0Wt (sc : ℝ) (s : EReal) : ℝ := if s = ⊥ then 0 else (2 : ℝ) ^ (sc * s.toReal)

/-- The weights of the 32 columns of a block. -/
@[expose]
def w0BlockWt (sc : ℝ) (seg : List Event) : ℝ :=
  ∑ i ∈ Finset.range 32, w0Wt sc (w0Score (w0Words seg) i)

/-- The weights of the columns of finished blocks. -/
@[expose]
def w0SumWt (sc : ℝ) (bs : List (List Event)) : ℝ := (bs.map (w0BlockWt sc)).sum

theorem w0Prob_mul (sc m : ℝ) (s : EReal) : w0Prob sc m s * (2 : ℝ) ^ m = w0Wt sc s := by
  unfold w0Prob w0Wt
  split_ifs
  · simp
  · rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring

theorem w0Next_wt (sc : ℝ) (ml : ℝ × ℝ) (w : W0Words) :
    (w0Next sc ml w).2 * (2 : ℝ) ^ (w0Next sc ml w).1 =
      ml.2 * (2 : ℝ) ^ ml.1 + ∑ i ∈ Finset.range 32, w0Wt sc (w0Score w i) := by
  unfold w0Next
  simp only
  rw [add_mul, mul_assoc, ← Real.rpow_add (by norm_num), Finset.sum_mul]
  have h : ml.1 - w0Max sc ml.1 w + w0Max sc ml.1 w = ml.1 := by ring
  rw [h]
  congr 1
  exact Finset.sum_congr rfl fun i _ => w0Prob_mul _ _ _

/-- **The carried-sum invariant**: `l * 2 ^ m` is the sum of the weights of the finished blocks. -/
theorem w0Carry_sum (sc : ℝ) (bs : List (List Event)) :
    (w0Carry sc bs).2 * (2 : ℝ) ^ (w0Carry sc bs).1 = w0SumWt sc bs := by
  induction bs using List.reverseRecOn with
  | nil => simp [w0Carry, w0SumWt]
  | append_singleton bs seg ih =>
    rw [w0Carry_snoc, w0Next_wt, ih]
    simp [w0SumWt, w0BlockWt]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from W0Bot.lean
/-! # No true maximum, no weight

A lane whose true maximum (`w0MxCarry`) is still `-inf` after some blocks has kept no column in
any of them: the maximum takes the larger of every block's own maximum, and a block's own maximum
is `-inf` only if every one of its scores is. So the weights of those blocks are all zero. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

theorem w0Loc_bot {sc : ℝ} (hsc : 0 < sc) {w : W0Words} (h : w0Loc sc w = ⊥) :
    ∀ i < 32, w0Score w i = ⊥ := by
  intro i hi
  have hs : (Finset.range 32).sup (w0Score w) = ⊥ := by
    unfold w0Loc at h
    generalize (Finset.range 32).sup (w0Score w) = S at h
    induction S using EReal.rec with
    | bot => rfl
    | top => rw [EReal.coe_mul_top_of_pos hsc] at h; exact absurd h (by simp)
    | coe x => rw [← EReal.coe_mul] at h; exact absurd h (EReal.coe_ne_bot _)
  have hle : w0Score w i ≤ (Finset.range 32).sup (w0Score w) :=
    Finset.le_sup (f := w0Score w) (Finset.mem_range.mpr hi)
  rw [hs] at hle
  exact le_bot_iff.mp hle

theorem w0MxCarry_bot {sc : ℝ} (hsc : 0 < sc) (bs : List (List Event))
    (h : w0MxCarry sc bs = ⊥) : w0SumWt sc bs = 0 := by
  induction bs using List.reverseRecOn with
  | nil => simp [w0SumWt]
  | append_singleton bs seg ih =>
    rw [w0MxCarry_snoc, max_eq_bot] at h
    have h0 := ih h.1
    have h1 := w0Loc_bot hsc (max_eq_bot.mp h.2).1
    have h2 : w0BlockWt sc seg = 0 :=
      Finset.sum_eq_zero fun i hi => by
        simp [w0Wt, h1 i (Finset.mem_range.mp hi)]
    simp [w0SumWt, h2] at h0 ⊢
    exact h0

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from CopyByte.lean
/-! # Every source byte of a query copy has a location

A copy `keyDesc B k` of shape `128x256b` has `4096` source bytes, and each has a shared location
(`copy_byteLoc`): the descriptor is a valid K-major 128-byte-swizzled one. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
open PTX

/-- **Source byte `idx < 4096` of copy `k` has a location in CTA `cta`.** -/
theorem copy_byteLoc {B k cta idx : Nat} (hidx : idx < 4096) :
    ∃ l, TcCopy.byteLoc .s128x256b (keyDesc B k) cta idx = some l := by
  have hlt : idx < TcCpShape.s128x256b.sourceBytes := by
    simp only [TcCpShape.sourceBytes, TcCpShape.rows, TcCpShape.rowBytes]; omega
  unfold TcCopy.byteLoc TcShared.byteAddress
  simp [keyDesc, hlt]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
end

public section
-- Merged from KvMapAt.lean
/-! # The cache map a gather names

`KvMapAt P x y`: the map `y` is the main cache's when the gather's parameter slot is `+ 768`
and the extra cache's (which is on) when it is `+ 896`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX TensorDescriptor

/-- **The cache map of parameter slot `x`**. -/
@[expose]
def KvMapAt (P : Params) (x : Nat) (y : Σ n, Descriptor n) : Prop :=
  (x = 768 ∧ y = ⟨1, mapKv P.kvBase P.numBlocks P.blockStride P.kvClass⟩) ∨
    (x = 896 ∧ P.extra_topk ≠ 0 ∧
      y = ⟨1, mapExtraKv P.extraKvBase P.extraNumBlocks P.extraBlockStride P.extraKvClass⟩)

theorem KvMapAt.kvMap {P : Params} {x : Nat} {y : Σ n, Descriptor n} (h : KvMapAt P x y) :
    KvMap P y := by
  rcases h with ⟨-, h⟩ | ⟨-, h1, h2⟩
  · exact .inl h
  · exact .inr ⟨h1, h2⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from ParamName.lean
/-! # The names of the two kernel parameters

The code names a parameter by its mangled symbol (`mov.b64 %rd2, <kernel>_param_0`); the Spec
names it `param i`. The two are the same string; the check reads `kernel.name` and compares the
two symbols character by character, once here. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- The symbol of parameter 0 is `param "0"`. -/
theorem param0_lit : param "0" =
      "_ZN5sm1006decode6sparse6head6439flash_fwd_splitkv_mla_fp8_sparse_kernelINS2_14Ke\
      rnelTemplateIXtlNS2_6ConfigEL9ModelType0ELS6_0ELb0EEEEENS7_9TmaParamsIN4cute5tupl\
      eIJiiiiEEENS9_9TiledCopyINS9_9Copy_AtomIJNS9_11Copy_TraitsINS9_13SM90_TMA_LOADEJN\
      S9_1CILi65536EEENS9_12AuxTmaParamsINSA_IJNS9_11ScaledBasisINSG_ILi1EEEJLi1EEEENSJ\
      _ISK_JLi0EEEENSJ_ISK_JLi2EEEENSJ_ISK_JLi3EEEEEEERKNS9_6LayoutINSA_IJNSG_ILi64EEES\
      R_SK_SK_EEESP_EERKNS9_7SwizzleILi3ELi4ELi3EEEEEEEEN7cutlass10bfloat16_tEEEENSQ_IN\
      SA_IJSK_NSA_IJNSA_IJNSA_IJSR_SR_EEENSG_ILi8EEEEEEEEEEEENSA_IJNSG_ILi0EEENSA_IJNSA\
      _IJNSA_IJSR_SK_EEENSG_ILi4096EEEEEEEEEEEEEENSA_IJSR_NSG_ILi512EEEEEEEESB_NSC_INSD\
      _IJNSE_INS9_14SM90_TMA_STOREEJSH_S10_EEES13_EEENSQ_INSA_IJSK_NSA_IJNSA_IJS15_SK_E\
      EEEEEEEENSA_IJS1A_NSA_IJNSA_IJS1B_S1A_EEEEEEEEEEES15_EEEEEEv22SparseAttnDecodePar\
      amsT0__param_0"
    := by decide +kernel

/-- The symbol of parameter 1 is `param "1"`. -/
theorem param1_lit : param "1" =
      "_ZN5sm1006decode6sparse6head6439flash_fwd_splitkv_mla_fp8_sparse_kernelINS2_14Ke\
      rnelTemplateIXtlNS2_6ConfigEL9ModelType0ELS6_0ELb0EEEEENS7_9TmaParamsIN4cute5tupl\
      eIJiiiiEEENS9_9TiledCopyINS9_9Copy_AtomIJNS9_11Copy_TraitsINS9_13SM90_TMA_LOADEJN\
      S9_1CILi65536EEENS9_12AuxTmaParamsINSA_IJNS9_11ScaledBasisINSG_ILi1EEEJLi1EEEENSJ\
      _ISK_JLi0EEEENSJ_ISK_JLi2EEEENSJ_ISK_JLi3EEEEEEERKNS9_6LayoutINSA_IJNSG_ILi64EEES\
      R_SK_SK_EEESP_EERKNS9_7SwizzleILi3ELi4ELi3EEEEEEEEN7cutlass10bfloat16_tEEEENSQ_IN\
      SA_IJSK_NSA_IJNSA_IJNSA_IJSR_SR_EEENSG_ILi8EEEEEEEEEEEENSA_IJNSG_ILi0EEENSA_IJNSA\
      _IJNSA_IJSR_SK_EEENSG_ILi4096EEEEEEEEEEEEEENSA_IJSR_NSG_ILi512EEEEEEEESB_NSC_INSD\
      _IJNSE_INS9_14SM90_TMA_STOREEJSH_S10_EEES13_EEENSQ_INSA_IJSK_NSA_IJNSA_IJS15_SK_E\
      EEEEEEEENSA_IJS1A_NSA_IJNSA_IJS1B_S1A_EEEEEEEEEEES15_EEEEEEv22SparseAttnDecodePar\
      amsT0__param_1"
    := by decide +kernel

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

end

section

section

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Result

open PTX

noncomputable section

/-- The two observed bytes of a BF16 element decode to its real payload. -/
theorem bf16MmaElement_of_bytes {op : TcMma.Operand} {bytes : List (Option Byte)}
    {row k : Nat} {x : ℝ}
    (h : (bytes.drop (2 * (row * 16 + k))).take 2 = (Value.float .bf16 x).toBytes.map some) :
    Assumption.idealMmaElement (.f16 .bf16 .f32) op bytes row k = .ok x := by
  have hb : TcMma.elementBytes (.f16 .bf16 .f32) bytes row k =
      (Value.float .bf16 x).toBytes.map some := by
    rw [← h]
    simp [TcMma.elementBytes, TcMma.Kind.k, TcMma.Kind.width, Nat.mul_comm]
  let v := Value.float .bf16 x
  have hlist : v.toBytes.map some = [some (v, 0), some (v, 1)] := rfl
  have hr : rebuild 1 (v.toBytes.map some) = .ok v := by
    rw [hlist]
    simp only [rebuild]
    have hok : v.bytes = ([some (v, 0), some (v, 1)] : List (Option Byte)).length ∧
        [some (v, 0), some (v, 1)] = v.toBytes.map some := ⟨rfl, hlist.symm⟩
    rw [ite_eq_left hok]
    rfl
  unfold Assumption.idealMmaElement
  dsimp only
  rw [hb, hr]
  change valFloat .bf16 v = .ok x
  exact valFloat_float

private theorem bf16Mma_dot {d : TcMma.Descriptor} (hk : d.kind = (.f16 .bf16 .f32))
    (hna : d.negateA = false) (hnb : d.negateB = false) {a b : List (Option Byte)}
    {row col : Nat} {x y : Nat → ℝ} :
    ∀ n, (∀ j < n, Assumption.idealMmaElement (.f16 .bf16 .f32) .a a row j = .ok (x j)) →
      (∀ j < n, Assumption.idealMmaElement (.f16 .bf16 .f32) .b b col j = .ok (y j)) →
      Assumption.idealMmaDot d a b row col n = .ok (∑ j ∈ Finset.range n, x j * y j)
  | 0, _, _ => by simp [Assumption.idealMmaDot]; rfl
  | n + 1, ha, hb => by
    have ht := bf16Mma_dot hk hna hnb n (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))
    simp only [Assumption.idealMmaDot, ht, hk, ha n (by omega), hb n (by omega), hna, hnb,
      Finset.sum_range_succ]
    rfl

/-- A BF16 issue evaluates to its sixteen products and optional old accumulator. The A row
is the compiled layout's datapath row, which may differ from the logical output row. -/
theorem bf16Mma_sum {d : TcMma.Descriptor} (hk : d.kind = (.f16 .bf16 .f32))
    (hv : TcMma.Valid d) (hna : d.negateA = false) (hnb : d.negateB = false)
    {a b : List (Option Byte)} (hla : a.length = TcMma.Operand.bytes .a d)
    (hlb : b.length = TcMma.Operand.bytes .b d) {row col : Nat} (hrow : row < d.m)
    (hcol : col < d.n) {x y : Nat → ℝ}
    (ha : ∀ k < 16,
      Assumption.idealMmaElement (.f16 .bf16 .f32) .a a (TcMma.operandRow d row col) k = .ok (x k))
    (hb : ∀ k < 16, Assumption.idealMmaElement (.f16 .bf16 .f32) .b b col k = .ok (y k))
    {acc : Bool} {old : Option Value} {prev : ℝ}
    (hprev : Assumption.idealMmaAccumulator .f32 acc old = .ok prev) :
    TcMma.eval Assumptions.all d acc a b old row col =
      .ok (.float .f32 ((∑ k ∈ Finset.range 16, x k * y k) + prev)) := by
  have hd := bf16Mma_dot hk hna hnb 16 ha hb
  have hprofile : Assumptions.idealArith.mmaRule d acc a b old row col =
      some (Assumption.execIdealMma d acc a b old row col) := by
    simp [Assumptions.idealArith, Assumption.idealReal, hk]
  simp only [TcMma.eval, hk, Assumptions.all, List.findSome?, hprofile, Option.getD_some]
  simp only [Assumption.execIdealMma, hk, hv, hrow, hcol, hla, hlb, and_self, TcMma.Kind.k]
  simp [bind, Except.bind, pure, Except.pure, hd, hprev]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Result

end

section

public section

/-! # Sparse online softmax in base 2

The kernel visits `n` blocks of `b` slots each; slot `(τ, j)` has an unnormalized weight
`w τ j = 2 ^ (scale · score)` for a valid slot and `0` for an invalid one, and value `v τ j`.
After block `τ` the accumulator holds `Σ w · v` and the row sum `Σ w` against a reference
exponent `c τ` (the thread's `mi`): the first block writes the terms against `c 0`, each later
block rescales by `2 ^ (c τ - c (τ + 1))` and adds its terms against `c (τ + 1)`.

Unlike `Lemmas/Arith/Real/Softmax.lean`, an invalid slot contributes zero rather than a score with
`-inf` weight, so the sums are over a weight function. The reference factors out, the ratio of
the final accumulator and row sum (plus the sink term) is the sparse softmax average, and the
final reference plus the log row sum is the natural log of `Σ w`.
-/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Result

open PTX.Numeric

open Finset

/-- **Sparse max-agnostic accumulation.** -/
theorem sparse_acc {n b : ℕ} {w v : ℕ → ℕ → ℝ} {c S : ℕ → ℝ}
    (h0 : S 0 = ∑ j ∈ range b, w 0 j * 2 ^ (-c 0) * v 0 j)
    (hs : ∀ τ, τ + 1 < n → S (τ + 1) = S τ * 2 ^ (c τ - c (τ + 1)) +
      ∑ j ∈ range b, w (τ + 1) j * 2 ^ (-c (τ + 1)) * v (τ + 1) j) :
    ∀ τ < n, S τ = 2 ^ (-c τ) * ∑ τ' ∈ range (τ + 1), ∑ j ∈ range b,
      w τ' j * v τ' j := by
  intro τ hτ
  induction τ with
  | zero =>
    rw [h0, Finset.sum_range_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  | succ τ ih =>
    rw [hs τ hτ, ih (by omega)]
    have hsplit : (∑ τ' ∈ range (τ + 1 + 1), ∑ j ∈ range b, w τ' j * v τ' j) =
        (∑ τ' ∈ range (τ + 1), ∑ j ∈ range b, w τ' j * v τ' j) +
          ∑ j ∈ range b, w (τ + 1) j * v (τ + 1) j := by
      rw [Finset.sum_range_succ]
    have hβ : (2 : ℝ) ^ (-c τ) * 2 ^ (c τ - c (τ + 1)) = 2 ^ (-c (τ + 1)) := by
      rw [← two_rpow_add]
      congr 1
      ring
    rw [hsplit, mul_add, mul_assoc,
      mul_comm (∑ τ' ∈ range (τ + 1), ∑ j ∈ range b, w τ' j * v τ' j)
        (2 ^ (c τ - c (τ + 1))), ← mul_assoc, hβ]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- The row sum of the sparse accumulator. -/
theorem sparse_sum {n b : ℕ} {w : ℕ → ℕ → ℝ} {c l : ℕ → ℝ}
    (h0 : l 0 = ∑ j ∈ range b, w 0 j * 2 ^ (-c 0))
    (hs : ∀ τ, τ + 1 < n → l (τ + 1) = l τ * 2 ^ (c τ - c (τ + 1)) +
      ∑ j ∈ range b, w (τ + 1) j * 2 ^ (-c (τ + 1))) :
    ∀ τ < n, l τ = 2 ^ (-c τ) * ∑ τ' ∈ range (τ + 1), ∑ j ∈ range b, w τ' j := by
  intro τ hτ
  have h := sparse_acc (n := n) (v := fun _ _ => 1) (S := l) (by simpa using h0)
    (by simpa using hs) τ hτ
  simpa using h

/-- **The sparse ratio does not depend on the references.** -/
theorem sparse_ratio {n b : ℕ} {w v : ℕ → ℕ → ℝ} {c O l : ℕ → ℝ}
    (hO : ∀ τ < n, O τ = 2 ^ (-c τ) * ∑ τ' ∈ range (τ + 1), ∑ j ∈ range b,
      w τ' j * v τ' j)
    (hl : ∀ τ < n, l τ = 2 ^ (-c τ) * ∑ τ' ∈ range (τ + 1), ∑ j ∈ range b, w τ' j)
    {τ : ℕ} (hτ : τ < n) :
    O τ / l τ =
      (∑ τ' ∈ range (τ + 1), ∑ j ∈ range b, w τ' j * v τ' j) /
        ∑ τ' ∈ range (τ + 1), ∑ j ∈ range b, w τ' j := by
  rw [hO τ hτ, hl τ hτ, mul_div_mul_left _ _ (two_rpow_ne_zero (-c τ))]

/-- **The sparse final ratio with the sink term.** -/
theorem sparse_final_sink {_n b : ℕ} {w v : ℕ → ℕ → ℝ} {c O l : ℕ → ℝ} {sinkLog2 : ℝ}
    (hO : ∀ τ < _n, O τ = 2 ^ (-c τ) * ∑ τ' ∈ range (τ + 1), ∑ j ∈ range b,
      w τ' j * v τ' j)
    (hl : ∀ τ < _n, l τ = 2 ^ (-c τ) * ∑ τ' ∈ range (τ + 1), ∑ j ∈ range b, w τ' j)
    {τ : ℕ} (hτ : τ < _n) :
    O τ / (l τ + 2 ^ (sinkLog2 - c τ)) =
      (∑ τ' ∈ range (τ + 1), ∑ j ∈ range b, w τ' j * v τ' j) /
        (∑ τ' ∈ range (τ + 1), ∑ j ∈ range b, w τ' j + 2 ^ sinkLog2) := by
  rw [hO τ hτ, hl τ hτ, two_rpow_sub_eq_mul]
  have hden : 2 ^ (-c τ) * (∑ τ' ∈ range (τ + 1), ∑ j ∈ range b, w τ' j) +
      2 ^ sinkLog2 * 2 ^ (-c τ) =
      2 ^ (-c τ) * (∑ τ' ∈ range (τ + 1), ∑ j ∈ range b, w τ' j + 2 ^ sinkLog2) := by
    ring
  rw [hden, mul_div_mul_left _ _ (two_rpow_ne_zero (-c τ))]

/-- **The natural log of the sparse row sum** from the final reference and row sum. -/
theorem sparse_final_lse {b : ℕ} {w : ℕ → ℕ → ℝ} {c l : ℕ → ℝ} {τ : ℕ}
    (hl : l τ = 2 ^ (-c τ) * ∑ τ' ∈ range (τ + 1), ∑ j ∈ range b, w τ' j)
    (hpos : 0 < ∑ τ' ∈ range (τ + 1), ∑ j ∈ range b, w τ' j) :
    c τ * Real.log 2 + Real.log (l τ) =
      Real.log (∑ τ' ∈ range (τ + 1), ∑ j ∈ range b, w τ' j) := by
  rw [hl, Real.log_mul (two_rpow_ne_zero (-c τ)) hpos.ne', Real.log_rpow two_pos]
  ring

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Result

end

section

public section

/-!
# The blockwise online softmax of one sparse-decode row

This module connects the kernel's per-block update of the softmax accumulators to `attn`
and `lse`, for one `(batch, query, head)` row. Everything is pure real algebra over
`Params`.

The kernel visits `blocks P e` blocks of `B_TOPK = 64` slots (`kernel.cuh:124,132`): the first
`origBlocks P e` blocks read the main cache, the rest the extra cache, and an extra block's slot
positions are rebased on the main block count (`kernel.cuh:563`). `Run` records the kernel's
first-block write and its per-block rescale-and-add of the O accumulator and the row sum
(`kernel.cuh:195-270`). The reference exponents `c` are the kernel's `mi`; they are arbitrary
reals here (the kernel's are nondecreasing, but nothing below uses that).

The results are:

* `Run.acc`, `Run.sum`: after block `τ` the accumulators hold the weights of the blocks `≤ τ`
  against `c τ` (`PTX.Numeric.sparse_acc`, `PTX.Numeric.sparse_sum`).
* `sum_blockWeight_eq_rowSum`, `sum_blockWeight_mul_value_eq_numerator`: the double sums over
  blocks and slots flatten to `rowSum` and `numerator`, covering both caches and their
  padded slots.
* `Run.final_sink`, `Run.final_noSink`: the final accumulator over the row sum and the sink term
  is `attn`. The sink term is `2 ^ (sinkLog2 P h - c) = sinkWeight P h · 2 ^ (-c)`; without
  a sink the kernel's `attn_sink` is `-inf` and the term is `0`, which no real `2 ^ x` equals, so
  that case is stated separately.
* `Run.final_log`: `c (n - 1) · ln 2 + ln (l (n - 1))` is the natural log of the row sum.
* `Run.final_lse`: the epilogue scales the base-2 log by its compiled binary32 factor.
* `Run.final_empty`: a zero row sum gives a zero accumulator and `attn = 0`.

## The block arithmetic mirror

`Data/Indices.lean` and `Spec.lean` cannot be imported together: both declare
`PTX.Kernels.FlashMlaSparseDecodeH64.slotValid` (the spec's `slotValid P e q extra j` and the
kernel model's `slotValid len extraLen b lane i idx`), and Lean has no way to import one of the
two. The section "Block arithmetic" below therefore restates the block-budget functions and
lemmas of `Data/Indices.lean` verbatim (with its docstrings) in this namespace. Once one of the
two `slotValid`s is renamed, this section should be deleted and its uses replaced by the
`Indices.*` names. The rest of the file uses only `Spec` and these mirrors.
-/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Result

open Finset
open PTX.Numeric

noncomputable section

/-! ## Block arithmetic (mirror of `Data/Indices.lean`) -/

/-- `B_TOPK` (`config.h:48`): the number of sparse indices one block covers.
(Mirror of `Data/Indices.topkBlock`.) -/
@[expose]
def topkBlock : Nat := 64

/-- `ku::ceil(a, b) = (a + b - 1) / b * b` (`kerutils/common/common.h:36-39`). Mirror of
`Data/Indices.ceilToMultiple`. -/
@[expose]
def ceilToMultiple (n d : Nat) : Nat := (n + d - 1) / d * d

/-- `orig_topk_padded = max(ku::ceil(topk_length, B_TOPK), B_TOPK)` (`kernel.cuh:122`). Mirror of
`Data/Indices.origPadded`. -/
@[expose]
def origPadded (len : Nat) : Nat := max (ceilToMultiple len topkBlock) topkBlock

/-- `orig_topk_padded / B_TOPK` (`kernel.cuh:142`). Mirror of
`Data/Indices.numOrigBlocks`. -/
@[expose]
def numOrigBlocks (len : Nat) : Nat := origPadded len / topkBlock

/-- `total_topk_padded / B_TOPK` (`kernel.cuh:124,132`). Mirror of
`Data/Indices.totalBlocks`. -/
@[expose]
def totalBlocks (len extraLen : Nat) : Nat :=
  (origPadded len + ceilToMultiple extraLen topkBlock) / topkBlock

/-- `block_idx >= num_orig_kv_blocks` (`kv_cache_utils.cuh:12-27`, `kernel.cuh:555,563`).
Mirror of `Data/Indices.isExtraBlock`. -/
@[expose]
def isExtraBlock (b len : Nat) : Bool := decide (numOrigBlocks len ≤ b)

theorem le_ceilToMultiple {n d : Nat} (hd : 0 < d) : n ≤ ceilToMultiple n d := by
  have h := Nat.div_add_mod' (n + d - 1) d
  have hr := Nat.mod_lt (n + d - 1) hd
  unfold ceilToMultiple
  omega

theorem ceilToMultiple_mod (n d : Nat) : ceilToMultiple n d % d = 0 := by
  unfold ceilToMultiple
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left d _)

theorem origPadded_mod (len : Nat) : origPadded len % topkBlock = 0 := by
  unfold origPadded
  rcases Nat.le_total (ceilToMultiple len topkBlock) topkBlock with h | h
  · rw [Nat.max_eq_right h, Nat.mod_self]
  · rw [Nat.max_eq_left h, ceilToMultiple_mod]

theorem numOrigBlocks_mul (len : Nat) : numOrigBlocks len * topkBlock = origPadded len := by
  unfold numOrigBlocks
  exact Nat.div_mul_cancel (Nat.dvd_iff_mod_eq_zero.mpr (origPadded_mod len))

theorem origPadded_pos (len : Nat) : 0 < origPadded len := by
  unfold origPadded
  exact lt_of_lt_of_le (by decide : (0 : Nat) < topkBlock) (Nat.le_max_right _ _)

theorem numOrigBlocks_pos (len : Nat) : 0 < numOrigBlocks len := by
  have h := numOrigBlocks_mul len
  rcases Nat.eq_zero_or_pos (numOrigBlocks len) with h0 | hpos
  · rw [h0, Nat.zero_mul] at h
    have := origPadded_pos len
    omega
  · exact hpos

theorem totalBlocks_eq (len extraLen : Nat) :
    totalBlocks len extraLen =
      numOrigBlocks len + ceilToMultiple extraLen topkBlock / topkBlock := by
  unfold totalBlocks
  rw [← numOrigBlocks_mul len]
  rw [Nat.add_comm (numOrigBlocks len * topkBlock) (ceilToMultiple extraLen topkBlock)]
  rw [Nat.add_mul_div_right _ _ (by decide : 0 < topkBlock)]
  exact Nat.add_comm _ _

theorem numOrigBlocks_le_totalBlocks (len extraLen : Nat) :
    numOrigBlocks len ≤ totalBlocks len extraLen := by
  rw [totalBlocks_eq]
  exact Nat.le_add_right _ _

theorem totalBlocks_pos (len extraLen : Nat) : 0 < totalBlocks len extraLen :=
  lt_of_lt_of_le (numOrigBlocks_pos len) (numOrigBlocks_le_totalBlocks len extraLen)

theorem isExtraBlock_eq_true_iff {len b : Nat} :
    isExtraBlock b len = true ↔ numOrigBlocks len ≤ b :=
  decide_eq_true_iff

/-! ## The row's block enumeration -/

/-- `total_topk_padded / B_TOPK` (`kernel.cuh:124,132`): the number of KV blocks one
`(batch e, query q)` row visits. The kernel's block loops run `for (block_idx = start_block_idx;
block_idx < end_block_idx; ++block_idx)` with `start_block_idx = 0` and `end_block_idx =
total_topk_padded / B_TOPK` in the no-split instance (`kernel.cuh:131-133,195,600,610`), main
cache's blocks first and extra cache's after them. The count uses the row's *runtime* lengths
`P.topkLen e` / `P.extraTopkLen e`, not the declared budgets `P.topk` / `P.extra_topk`. -/
@[expose]
def blocks (P : Params) (e : Nat) : Nat :=
  totalBlocks (P.topkLen e) (P.extraTopkLen e)

/-- The row's main-cache block count, `orig_topk_padded / B_TOPK` (`kernel.cuh:142`). -/
@[expose]
def origBlocks (P : Params) (e : Nat) : Nat :=
  numOrigBlocks (P.topkLen e)

/-- The kernel's block count as the C computes it, `total_topk_padded / B_TOPK`. -/
theorem blocks_eq_kernel (P : Params) (e : Nat) :
    blocks P e = (origPadded (P.topkLen e) +
      ceilToMultiple (P.extraTopkLen e) topkBlock) / topkBlock := rfl

/-- The main-cache and extra-cache block counts add up (`kernel.cuh:124,142`). -/
theorem blocks_eq (P : Params) (e : Nat) :
    blocks P e = origBlocks P e +
      ceilToMultiple (P.extraTopkLen e) topkBlock / topkBlock :=
  totalBlocks_eq (P.topkLen e) (P.extraTopkLen e)

/-- Every row visits at least one main-cache block: `orig_topk_padded ≥ B_TOPK`
(`kernel.cuh:122`). -/
theorem blocks_pos (P : Params) (e : Nat) : 0 < blocks P e :=
  totalBlocks_pos (P.topkLen e) (P.extraTopkLen e)

theorem origBlocks_le_blocks (P : Params) (e : Nat) : origBlocks P e ≤ blocks P e :=
  numOrigBlocks_le_totalBlocks (P.topkLen e) (P.extraTopkLen e)

/-- Whether block `τ` reads the extra cache (`IS_EXTRA_BLOCK`, `kernel.cuh:555,563`). -/
@[expose]
def blockExtra (P : Params) (e τ : Nat) : Bool :=
  isExtraBlock τ (P.topkLen e)

/-- Position of slot `j` of block `τ` in its own cache's index array: `block_idx*B_TOPK + j`,
rebased on the main-cache block count for an extra block (`kernel.cuh:563`). -/
@[expose]
def blockSlot (P : Params) (e τ j : Nat) : Nat :=
  if blockExtra P e τ then (τ - origBlocks P e) * topkBlock + j
  else τ * topkBlock + j

theorem blockExtra_false {P : Params} {e τ : Nat} (h : τ < origBlocks P e) :
    blockExtra P e τ = false := by
  have h' : τ < numOrigBlocks (P.topkLen e) := h
  unfold blockExtra isExtraBlock
  exact decide_eq_false_iff_not.mpr (not_le.mpr h')

theorem blockExtra_true {P : Params} {e τ : Nat} (h : origBlocks P e ≤ τ) :
    blockExtra P e τ = true := by
  have h' : numOrigBlocks (P.topkLen e) ≤ τ := h
  unfold blockExtra isExtraBlock
  exact decide_eq_true_iff.mpr h'

theorem blockSlot_false {P : Params} {e τ j : Nat} (h : blockExtra P e τ = false) :
    blockSlot P e τ j = τ * topkBlock + j := by
  simp [blockSlot, h]

theorem blockSlot_true {P : Params} {e τ j : Nat} (h : blockExtra P e τ = true) :
    blockSlot P e τ j = (τ - origBlocks P e) * topkBlock + j := by
  simp [blockSlot, h]

/-! ## The weight and value of a block slot -/

/-- The unnormalized weight of slot `j` of block `τ`: `weight` at the block's cache tag and
position. An invalid slot has weight `0`. -/
@[expose]
def blockWeight (P : Params) (e q h : Nat) (τ j : Nat) : ℝ :=
  weight P e q h (blockExtra P e τ) (blockSlot P e τ j)

/-- The value of channel `d` of slot `j` of block `τ`. -/
@[expose]
def blockValue (P : Params) (e q : Nat) (τ j d : Nat) : ℝ :=
  slotValue P e q (blockExtra P e τ) (blockSlot P e τ j) d

/-- A slot `slotValid` accepts lies below its cache's runtime length. -/
theorem slotValid_lt_len {P : Params} {e q : Nat} {extra : Bool} {σ : Nat}
    (h : slotValid P e q extra σ) :
    σ < (if extra then P.extraTopkLen e else P.topkLen e) := by
  unfold slotValid at h
  exact h.1

/-- A main-cache weight past the runtime length is zero. -/
theorem weight_false_eq_zero_of_ge {P : Params} {e q h σ : Nat} (hσ : P.topkLen e ≤ σ) :
    weight P e q h false σ = 0 := by
  have hns : ¬ slotValid P e q false σ := by
    intro hs
    have hlt := slotValid_lt_len hs
    simp only [Bool.false_eq_true, ite_false] at hlt
    omega
  simp only [weight, ite_eq_right hns]

/-- An extra-cache weight past the runtime length is zero. -/
theorem weight_true_eq_zero_of_ge {P : Params} {e q h σ : Nat} (hσ : P.extraTopkLen e ≤ σ) :
    weight P e q h true σ = 0 := by
  have hns : ¬ slotValid P e q true σ := by
    intro hs
    have hlt := slotValid_lt_len hs
    simp only [ite_true] at hlt
    omega
  simp only [weight, ite_eq_right hns]

/-- A weight is nonnegative: a valid slot's weight is a positive power of two. -/
theorem weight_nonneg (P : Params) (e q h : Nat) (extra : Bool) (j : Nat) :
    0 ≤ weight P e q h extra j := by
  unfold weight
  split
  · exact (two_rpow_pos (P.scale * score P e q h extra j)).le
  · exact le_refl 0

/-! ## Flattening the block sums -/

/-- A sum over `n` blocks of `b` consecutive slots is the sum over `b * n` slots. -/
theorem sum_blocks_range {M : Type*} [AddCommMonoid M] (b n : Nat) (f : Nat → M) :
    (∑ blk ∈ range n, ∑ c ∈ range b, f (blk * b + c)) = ∑ k ∈ range (b * n), f k := by
  rw [show (∑ blk ∈ range n, ∑ c ∈ range b, f (blk * b + c)) =
      ∑ blk ∈ range n, ∑ c ∈ range b, f (b * blk + c) from
    Finset.sum_congr rfl fun blk _ => Finset.sum_congr rfl fun c _ => by
      rw [Nat.mul_comm blk b]]
  exact (sum_range_blocks f b n).symm

/-- A sum over `range N` is the sum over `range L` when the terms above `L` vanish. -/
theorem sum_range_eq_of_ge {M : Type*} [AddCommMonoid M] (f : Nat → M) {L N : Nat}
    (hLN : L ≤ N) (h : ∀ σ, L ≤ σ → f σ = 0) :
    (∑ σ ∈ range N, f σ) = ∑ σ ∈ range L, f σ := by
  refine (Finset.sum_subset (Finset.range_subset_range.mpr hLN) ?_).symm
  intro x _ hx
  have hx' : ¬ x < L := by simpa using hx
  exact h x (by omega)

/-- The main-cache blocks cover the padded main slots `orig_topk_padded`. -/
theorem sum_origBlocks {M : Type*} [AddCommMonoid M] (P : Params) (e : Nat) (f : Nat → M) :
    (∑ τ ∈ range (origBlocks P e), ∑ j ∈ range topkBlock,
        f (τ * topkBlock + j)) =
      ∑ σ ∈ range (origPadded (P.topkLen e)), f σ := by
  rw [sum_blocks_range]
  have hp : topkBlock * origBlocks P e = origPadded (P.topkLen e) := by
    rw [Nat.mul_comm]
    exact numOrigBlocks_mul (P.topkLen e)
  rw [hp]

/-- The extra-cache blocks cover `ceil(extra_topk_length, B_TOPK)` slots. -/
theorem sum_extraBlocks {M : Type*} [AddCommMonoid M] (P : Params) (e : Nat) (f : Nat → M) :
    (∑ τ ∈ range (blocks P e - origBlocks P e), ∑ j ∈ range topkBlock,
        f (τ * topkBlock + j)) =
      ∑ σ ∈ range (ceilToMultiple (P.extraTopkLen e) topkBlock), f σ := by
  rw [sum_blocks_range]
  have hc : blocks P e - origBlocks P e =
      ceilToMultiple (P.extraTopkLen e) topkBlock / topkBlock := by
    rw [blocks_eq, Nat.add_sub_cancel_left]
  have hp : topkBlock *
      (ceilToMultiple (P.extraTopkLen e) topkBlock / topkBlock) =
      ceilToMultiple (P.extraTopkLen e) topkBlock := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel (Nat.dvd_iff_mod_eq_zero.mpr
      (ceilToMultiple_mod (P.extraTopkLen e) topkBlock))
  rw [hc, hp]

/-- The main-padded slot sum is the declared main-cache sum: the weights above the runtime
length are zero. -/
theorem sum_mainBlocks_range {M : Type*} [AddCommMonoid M] (P : Params) (e : Nat)
    (f : Nat → M) (htopk : P.topkLen e ≤ P.topk) (hf : ∀ σ, P.topkLen e ≤ σ → f σ = 0) :
    (∑ τ ∈ range (origBlocks P e), ∑ j ∈ range topkBlock,
        f (τ * topkBlock + j)) = ∑ σ ∈ range P.topk, f σ := by
  refine (sum_origBlocks P e f).trans ?_
  have hpad : P.topkLen e ≤ origPadded (P.topkLen e) :=
    le_trans (le_ceilToMultiple (by decide)) (Nat.le_max_left _ _)
  exact (sum_range_eq_of_ge f hpad hf).trans (sum_range_eq_of_ge f htopk hf).symm

/-- The extra-padded slot sum is the declared extra-cache sum. -/
theorem sum_extraBlocks_range {M : Type*} [AddCommMonoid M] (P : Params) (e : Nat)
    (f : Nat → M) (hextra : P.extraTopkLen e ≤ P.extra_topk)
    (hf : ∀ σ, P.extraTopkLen e ≤ σ → f σ = 0) :
    (∑ τ ∈ range (blocks P e - origBlocks P e), ∑ j ∈ range topkBlock,
        f (τ * topkBlock + j)) = ∑ σ ∈ range P.extra_topk, f σ := by
  refine (sum_extraBlocks P e f).trans ?_
  exact (sum_range_eq_of_ge f (le_ceilToMultiple (by decide)) hf).trans
    (sum_range_eq_of_ge f hextra hf).symm

/-- In the first `origBlocks P e` blocks the block tag is `false` and the slot position is
`τ * B_TOPK + j`. -/
theorem sum_mainBlocks_block {M : Type*} [AddCommMonoid M] (P : Params) (e : Nat)
    (f : Bool → Nat → M) :
    (∑ τ ∈ range (origBlocks P e), ∑ j ∈ range topkBlock,
        f (blockExtra P e τ) (blockSlot P e τ j)) =
      ∑ τ ∈ range (origBlocks P e), ∑ j ∈ range topkBlock,
        f false (τ * topkBlock + j) := by
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [Finset.mem_range] at hτ
  have hb := blockExtra_false (P := P) (e := e) hτ
  simp only [hb, blockSlot_false hb]

/-- In the blocks after the main ones the block tag is `true` and the slot position is
`(τ - origBlocks) * B_TOPK + j`. -/
theorem sum_extraBlocks_block {M : Type*} [AddCommMonoid M] (P : Params) (e : Nat)
    (f : Bool → Nat → M) :
    (∑ τ ∈ range (blocks P e - origBlocks P e), ∑ j ∈ range topkBlock,
        f (blockExtra P e (origBlocks P e + τ)) (blockSlot P e (origBlocks P e + τ) j)) =
      ∑ τ ∈ range (blocks P e - origBlocks P e), ∑ j ∈ range topkBlock,
        f true (τ * topkBlock + j) := by
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j _ => ?_
  have hb : blockExtra P e (origBlocks P e + τ) = true := blockExtra_true (Nat.le_add_right _ _)
  simp only [hb, blockSlot_true hb, Nat.add_sub_cancel_left]

/-- **Flattening the block sums.** A sum over the row's blocks, of a per-slot function of the
block's cache tag and position, is the sum over the two caches' index arrays, provided the
function vanishes past each cache's runtime length. -/
theorem sum_blocks_eq {M : Type*} [AddCommMonoid M] (P : Params) (e : Nat)
    (htopk : P.topkLen e ≤ P.topk) (hextra : P.extraTopkLen e ≤ P.extra_topk)
    (f : Bool → Nat → M) (hf : ∀ σ, P.topkLen e ≤ σ → f false σ = 0)
    (he : ∀ σ, P.extraTopkLen e ≤ σ → f true σ = 0) :
    (∑ τ ∈ range (blocks P e), ∑ j ∈ range topkBlock,
        f (blockExtra P e τ) (blockSlot P e τ j)) =
      (∑ σ ∈ range P.topk, f false σ) + ∑ σ ∈ range P.extra_topk, f true σ := by
  have hm : origBlocks P e ≤ blocks P e := origBlocks_le_blocks P e
  rw [(Nat.add_sub_cancel' hm).symm, Finset.sum_range_add]
  change (∑ τ ∈ range (origBlocks P e), ∑ j ∈ range topkBlock,
        f (blockExtra P e τ) (blockSlot P e τ j)) +
      (∑ τ ∈ range (blocks P e - origBlocks P e), ∑ j ∈ range topkBlock,
        f (blockExtra P e (origBlocks P e + τ)) (blockSlot P e (origBlocks P e + τ) j)) =
    (∑ σ ∈ range P.topk, f false σ) + ∑ σ ∈ range P.extra_topk, f true σ
  rw [sum_mainBlocks_block, sum_mainBlocks_range P e (f false) htopk hf,
    sum_extraBlocks_block, sum_extraBlocks_range P e (f true) hextra he]

/-- **The block weights flatten to the row sum.** -/
theorem sum_blockWeight_eq_rowSum (P : Params) (e q h : Nat)
    (htopk : P.topkLen e ≤ P.topk) (hextra : P.extraTopkLen e ≤ P.extra_topk) :
    (∑ τ ∈ range (blocks P e), ∑ j ∈ range topkBlock, blockWeight P e q h τ j) =
      rowSum P e q h := by
  have h := sum_blocks_eq P e htopk hextra (fun extra σ => weight P e q h extra σ)
    (fun σ hσ => weight_false_eq_zero_of_ge hσ)
    (fun σ hσ => weight_true_eq_zero_of_ge hσ)
  simpa [blockWeight, rowSum] using h

/-- **The block weights and values flatten to the numerator.** -/
theorem sum_blockWeight_mul_value_eq_numerator (P : Params) (e q h d : Nat)
    (htopk : P.topkLen e ≤ P.topk) (hextra : P.extraTopkLen e ≤ P.extra_topk) :
    (∑ τ ∈ range (blocks P e), ∑ j ∈ range topkBlock,
        blockWeight P e q h τ j * blockValue P e q τ j d) = numerator P e q h d := by
  have h := sum_blocks_eq P e htopk hextra
    (fun extra σ => weight P e q h extra σ * slotValue P e q extra σ d)
    (fun σ hσ => by rw [weight_false_eq_zero_of_ge hσ, zero_mul])
    (fun σ hσ => by rw [weight_true_eq_zero_of_ge hσ, zero_mul])
  simpa [blockWeight, blockValue, numerator] using h

/-! ## The sink reference -/

/-- The base-2 sink exponent uses the binary32 multiplier compiled from `kernel.cuh:183`.
An absent sink contributes zero weight through `Run.final_noSink`. -/
@[expose]
def sinkLog2 (P : Params) (h : Nat) : ℝ :=
  match P.sink h with
  | some s => s * sinkLog2Factor
  | none => 0

theorem sinkLog2_some {P : Params} {h : Nat} {s : ℝ} (hs : P.sink h = some s) :
    sinkLog2 P h = s * sinkLog2Factor := by
  unfold sinkLog2
  rw [hs]

theorem sinkWeight_some {P : Params} {h : Nat} {s : ℝ} (hs : P.sink h = some s) :
    sinkWeight P h = (2 : ℝ) ^ (s * sinkLog2Factor) := by
  simp [sinkWeight, hs]

/-- Raising two to the compiled sink exponent gives the sink weight. -/
theorem two_rpow_sinkLog2 {P : Params} {h : Nat} {s : ℝ} (hs : P.sink h = some s) :
    (2 : ℝ) ^ sinkLog2 P h = sinkWeight P h := by
  rw [sinkLog2_some hs, sinkWeight_some hs]

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Result

end

end

section

public section

/-! # The lane's block weights are the reference's

The cache tag and the slot position of a block (`w0BlockExtra`, `w0BlockSlot`, in the lane's
terms) are the reference's (`Result.blockExtra`, `Result.blockSlot`). A column whose score and
mask word read as the reference's has the reference's weight (`w0Wt_eq_weight`), and the sum of a
list of blocks' weights is the sum over the block indices (`w0SumWt_eq`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

theorem w0OrigBlocks_eq (P : Params) (e : Nat) :
    w0OrigBlocks P e = Result.numOrigBlocks (P.topkLen e) := by
  unfold w0OrigBlocks Result.numOrigBlocks Result.origPadded Result.ceilToMultiple
    Result.topkBlock
  omega

theorem w0BlockExtra_eq (P : Params) (e t : Nat) :
    w0BlockExtra P e t = Result.blockExtra P e t := by
  unfold w0BlockExtra Result.blockExtra Result.isExtraBlock
  rw [w0OrigBlocks_eq]

theorem w0BlockSlot_eq (P : Params) (e t j : Nat) :
    w0BlockSlot P e t j = Result.blockSlot P e t j := by
  unfold w0BlockSlot Result.blockSlot
  rw [w0BlockExtra_eq]
  cases hc : Result.blockExtra P e t
  · simp [Result.topkBlock]
  · have ho : w0OrigBlocks P e = Result.origBlocks P e := w0OrigBlocks_eq P e
    simp [ho, Result.topkBlock]

/-- **A column that reads as the reference has the reference's weight.** -/
theorem w0Wt_eq_weight {sc : ℝ} {w : W0Words} {i : Nat} {P : Params} {e q h : Nat} {x : Bool}
    {j : Nat} (hsc : sc = P.scale)
    (hs : w0Bit w.mw i = true → w0F (w.hi.getD i (.pred false)) + w0PeerF w i =
      score P e q h x j)
    (hm : w0Bit w.mw i = true ↔ slotValid P e q x j) :
    w0Wt sc (w0Score w i) = weight P e q h x j := by
  unfold w0Wt w0Score weight
  by_cases hb : w0Bit w.mw i = true
  · have hv := hm.mp hb
    simp only [hb, ↓reduceIte, hv, EReal.coe_ne_bot, EReal.toReal_coe, hs hb, hsc]
  · have hv : ¬ slotValid P e q x j := fun h => hb (hm.mpr h)
    simp [hb, hv]

theorem w0SumWt_eq (sc : ℝ) (bs : List (List Event)) (g : Nat → ℝ)
    (hg : ∀ t seg, bs[t]? = some seg → w0BlockWt sc seg = g t) :
    w0SumWt sc bs = ∑ t ∈ Finset.range bs.length, g t := by
  induction bs using List.reverseRecOn with
  | nil => simp [w0SumWt]
  | append_singleton bs seg ih =>
    have h1 := ih (fun t s h => hg t s (by
      rw [List.getElem?_append_left (by
        have := (List.getElem?_eq_some_iff.mp h).1; exact this)]; exact h))
    have h2 := hg bs.length seg (by simp)
    simp only [w0SumWt, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, List.length_append, List.length_singleton,
      Finset.sum_range_succ] at h1 ⊢
    rw [h1, h2]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The registers a role finds at its entry

The startup's ABI prefix (pcs 0–8) leaves the thread's place in the launch in registers that no
instruction writes again: the two parameter objects' generic addresses (`%rd1`, `%rd2`),
`%ctaid.x`, `%ctaid.y`, `%tid.x` and the words the code derives from `%tid.x` (`>> 7`, `& 127`,
`>> 5`, `& 31`). Warpgroup 1's dispatch sets the election masks of the MMA and TMA warps
(pcs 1850–1852, 2162–2164). `entryVal L g r` is the value of register `r` in this table (the word
`0` elsewhere). A fragment whose first state names only these registers takes its facts as
`factsFrom (Regs.liveBefore pc) (entryVal L g)`. The preceding fragment supplies the same terms. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- A 32-bit word in a register. -/
abbrev w32 (x : BitVec 64) : Value := .bits 32 x

/-- The thread index as a word. -/
abbrev tw (L : Launch) (g : Nat) : BitVec 64 := BitVec.ofNat 64 (tidOf L g)

/-- The dynamic shared base as a word, as `mov.b32` of the workspace symbol reads it. -/
abbrev sbw (L : Launch) : BitVec 64 := truncBits 32 (BitVec.ofNat 64 (L.sharedBase + 0))

/-- A 32-bit and a 64-bit field of `param_0`, as the explicit launch's `ld.param` reads them
(`Lib/ParamObj.lean`). -/
abbrev pw (x : Nat) : BitVec 64 := BitVec.ofNat 64 (leNat x 0 4)
abbrev pw8 (x : Nat) : BitVec 64 := BitVec.ofNat 64 (leNat x 0 8)

/-- `%ctaid.y` as a word: the batch row. -/
abbrev r2W (L : Launch) (g : Nat) : BitVec 64 := BitVec.ofNat 64 (ctaidY L g)

/-- **The entry registers**: the launch reads of the ABI prefix and the election masks of
warpgroup 1's dispatch. -/
@[expose]
def entryVals (L : Launch) (g : Nat) : List (Nat × Value) :=
  [(Regs.param1Base, .ptr 64 false (.param (param "1")) 0), (Regs.param0Base, .ptr 64 false
        (.param (param "0")) 0),
   (459, w32 (BitVec.ofNat 64 (ctaidX L g))), (460, w32 (r2W L g)),
   (461, w32 (tw L g)), (519, w32 (BitVec.ofNat 64 (tidOf L g / 128))),
   (463, w32 (andi (tw L g) 127)), (464, w32 (shru (tw L g) 5)), (466, w32 (andi (tw L g) 31)),
   (792, w32 (i32 0)), (793, w32 (i32 0)), (794, w32 (i32 (-1))),
   (661, w32 (i32 0)), (662, w32 (i32 0)), (663, w32 (i32 (-1)))]

/-- The value of an entry register. -/
@[expose]
def entryVal (L : Launch) (g : Nat) (r : Nat) : Value :=
  ((entryVals L g).lookup r).getD (b32 0)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The geometry of the key tile a QK MMA reads and the dequantizer writes

B byte `32 col + 2 t + z` of QK MMA `k` (column `col < 128`, element `t < 16`, byte `z < 2`) is
the swizzled linear byte of token `col % 64`, feature `128 (k / 4) + 64 (col / 64) + 16 (k % 4) +
t` of the tile at `B` (`qk_b_loc`, the layout of the query copy's source). The swizzled byte of
token `y`, feature chunk `c` and byte `w` of a 16-byte chunk of feature block `s` is the byte `w` of
the chunk `dqChunk (8 (y % 16) + c) (y / 16) s` of the dequantizer's lane `8 (y % 16) + c`
(`dq_swz`, `qk_b_addr`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.QueryTile
open PTX MmaFoot

/-- **The location of a QK MMA's B byte.** -/
theorem qk_b_loc {s : TcMma.OperandSpec} (hD : s.descriptor = qkD) {B k col t z : Nat}
    (hs : s.b = keyDesc B k) (hc : col < 128) (ht : t < 16) (hz : z < 2) :
    s.byteLoc .b (32 * col + 2 * t + z) =
      some ⟨.shared, s.lowCta, TensorSwizzle.offset .b128 0
        (linear B (col % 64) (feature k col t) z)⟩ := by
  have hv := qkD_valid
  unfold TcMma.OperandSpec.byteLoc
  simp only [hD, qkD, TcMma.Operand.extent, TcMma.Operand.major, CtaGroup.size, hs,
    TcMma.Kind.k, TcMma.Kind.width] at hv ⊢
  have h1 : (32 * col + 2 * t + z) / 32 = col := by omega
  simp [hv, h1, TcShared.byteAddress, TcShared.linear, TcShared.Swizzle.sectors, keyDesc,
    linear, feature, qkDelta, TcShared.Swizzle.offset]
  refine ⟨hc, ?_⟩
  have h2 : (32 * col + 2 * t + z) % 2 ≤ 1 := by omega
  simp only [h2, hc, ↓reduceIte, Option.bind_some]
  congr 3
  omega

/-- **The swizzled byte of a dequantizer chunk** (a tile at `Bt`, a multiple of 1024). -/
theorem dq_swz {Bt y s c w : Nat} (hB : Bt % 1024 = 0) (hc : c < 8)
    (hw : w < 16) :
    TensorSwizzle.offset .b128 0 (Bt + 128 * y + 8192 * s + 16 * c + w) =
      Bt + MemRow.dqChunk (8 * (y % 16) + c) (y / 16) s + w := by
  have h1 : (Bt + 128 * y + 8192 * s + 16 * c + w) / 128 % 8 = y % 8 := by omega
  have h2 : (Bt + 128 * y + 8192 * s + 16 * c + w) / 16 % 8 = c := by omega
  have h3 : (Bt + 128 * y + 8192 * s + 16 * c + w) / 128 = Bt / 128 + y + 64 * s := by omega
  have h4 : (Bt + 128 * y + 8192 * s + 16 * c + w) % 16 = w := by omega
  have hch : (TensorSwizzle.chunk .b128 0 ((Bt + 128 * y + 8192 * s + 16 * c + w) / 128)
      (BitVec.ofNat 3 ((Bt + 128 * y + 8192 * s + 16 * c + w) / 16))).toNat = c ^^^ y % 8 := by
    simp only [TensorSwizzle.chunk, TensorSwizzle.mask, TensorSwizzle.sectors, BitVec.toNat_xor,
      BitVec.toNat_ofNat, Nat.zero_div, Nat.zero_add]
    rw [show (2 : Nat) ^ 3 = 8 from rfl, h2, h1, Nat.mod_mod]
  have hi8 : (8 * (y % 16) + c) / 8 % 8 = y % 8 := by omega
  have hi64 : (8 * (y % 16) + c) / 64 % 2 = y % 16 / 8 := by omega
  have hi1 : (8 * (y % 16) + c) % 8 = c := by omega
  have hxor : (y % 8 ^^^ c) = c ^^^ y % 8 := Nat.xor_comm _ _
  unfold TensorSwizzle.offset
  rw [hch, h3, h4]
  simp only [MemRow.dqChunk, MemRow.dqCol, hi8, hi64, hi1, hxor]
  omega

/-- **A QK MMA's B byte is a byte of a dequantizer chunk**: the byte `2 e + z` of the chunk
`(r, s)` of lane `8 (col % 16) + c`, with `r = (col % 64) / 16`, `s = F / 64`, `c = F % 64 / 8`,
`e = F % 8`, `F` the feature. -/
theorem qk_b_addr {Bt k col t z : Nat} (hB : Bt % 1024 = 0) (hz : z < 2) :
    TensorSwizzle.offset .b128 0 (linear Bt (col % 64) (feature k col t) z) =
      Bt + MemRow.dqChunk (8 * (col % 64 % 16) + feature k col t % 64 / 8) (col % 64 / 16)
        (feature k col t / 64) + (2 * (feature k col t % 8) + z) := by
  have h := dq_swz (Bt := Bt) (y := col % 64) (s := feature k col t / 64)
    (c := feature k col t % 64 / 8) (w := 2 * (feature k col t % 8) + z) hB
    (by omega) (by omega)
  rw [← h]
  congr 1
  simp only [linear, feature]
  omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.QueryTile

end

section

public section

/-! # The local steps no assumption names, and the parameter-pointer steps

Moved from the old tree's `Proof/Thread/Wg1Idle.lean` (by way of the abandoned `flashmla-proof2`
branch): the steps the assumption list leaves to Core (address instructions, and integer
instructions outside the audited parameter-pointer, shared-pointer and peer-score sites) and the
steps of the kernel's parameter-pointer reading (`Assumptions.paramPointers`): the elected lane's
descriptor additions and prefetches. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-! ### Local steps no assumption names, and the parameter-pointer steps -/

/-- The local rules of the assumptions on an address instruction are all empty. -/
theorem localRule_none_addr (t : TState) (ai : AddrInstr) :
    ∀ a ∈ asms, a.localRule L g t (.addr ai) = none := by
  intro a ha
  simp only [asms, Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [Assumptions.paramPointers]
  · rfl
  · simp [Assumptions.sharedBits, Assumptions.deadPackRule]
  · rfl

/-- A local step whose rule the assumption list selects is that rule's outcome. -/
theorem run_paramRule {t t' : TState} {pc : Nat} {op : Op} {F : List (Nat × Value)}
    (hc : kernel.code[pc]? = some ⟨none, op⟩) (h : At t pc F) (hl : op.isLocal = true)
    (hfind : asms.findSome? (fun a => a.localRule L g t op) = some (pure t')) :
    V5.Core.run kernel asms L g 1 t = some t' := by
  refine runOneLocal hc hl h ?_
  rw [execLocalA_noSegment (asms_segment_free L g t)]
  unfold execLocalRule
  rw [hfind]
  rfl

/-- `cvta.param.u64` of the `param_1` object's address: the thread's generic pointer to it. -/
theorem run_cvtaParam {t : TState} {pc d a : Nat} {F : List (Nat × Value)}
    (hc : kernel.code[pc]? = some ⟨none, .addr (.cvta false .param 64 d (.reg a))⟩)
    (h : At t pc F) (hr : t.regs a = some (.ptr 64 false (.param (param "1")) 0)) :
    V5.Core.run kernel asms L g 1 t =
      some (PTX.next (setReg t d (.ptr 64 true (.param (param "1")) 0))) := by
  refine runOneLocal hc rfl h ?_
  rw [execLocalA_noSegment (asms_segment_free L g t),
    execLocalRule_of_none (localRule_none_addr t _)]
  simp only [execLocal_cvta (c := .cvta false .param 64 d (.reg a)) (by rfl), execCvta,
    readValue, readReg, hr, bind, Except.bind, pure, Except.pure]
  simp

/-- A descriptor-offset addition is independent of the vector cursor and accumulator. -/
theorem paramAdd_exec {t : TState} {pc d a : Nat} {k : Int}
    (hpc : t.pc = pc) (hcon : paramAdds.contains pc = true)
    (hr : t.regs a = some (.ptr 64 true (.param (param "1")) 0))
    (hp : L.paramObjects (param "1") = some (mapParam, P.param1Base)) (hk : 0 ≤ k) :
    execLocalA asms L g t (.int ⟨.add, .int .s 64, false, [some d], [.reg a, .imm k]⟩) =
      .ok (PTX.next (setReg t d (.bits 64 (BitVec.ofNat 64 (P.param1Base + k.toNat))))) := by
  rw [execLocalA_noSegment (asms_segment_free L g t)]
  unfold execLocalRule
  simp only [asms, Assumptions.all, List.findSome?_cons, Assumptions.idealArith,
    Assumptions.approx, Assumptions.mulBf16x2, Assumptions.cvtBf16x2, Assumptions.cvtUe8m0,
    Assumptions.lg2Exact, Assumptions.ncReadOnly, Assumption.idealReal, Assumption.approxExact,
    Assumption.ncReadOnly, Assumption.FloatForm.ofOp, Assumption.ApproxForm.ofOp,
    Assumptions.storeDrain, Assumptions.paramPointers, hpc, hcon, readReg, hr,
    Assumptions.offsetOf, pure, Except.pure]
  repeat' split
  all_goals first | omega | simp_all

/-- A descriptor-offset addition on the `param_1` object's generic address, by the kernel's
parameter-pointer reading: the register receives the numeric address of the descriptor. -/
theorem run_paramAdd {t : TState} {pc d a : Nat} {k : Int} {F : List (Nat × Value)}
    (hc : kernel.code[pc]? = some ⟨none, .int ⟨.add, .int .s 64, false, [some d],
      [.reg a, .imm k]⟩⟩)
    (h : At t pc F) (hcon : paramAdds.contains pc = true)
    (hr : t.regs a = some (.ptr 64 true (.param (param "1")) 0))
    (hp : L.paramObjects (param "1") = some (mapParam, P.param1Base)) (hk : 0 ≤ k) :
    V5.Core.run kernel asms L g 1 t =
      some (PTX.next (setReg t d (.bits 64 (BitVec.ofNat 64 (P.param1Base + k.toNat))))) :=
  runOneLocal hc rfl h (paramAdd_exec h.1 hcon hr hp hk)

/-- A descriptor-offset addition whose offset is a register holding a 64-bit word `x`. -/
theorem paramAddReg_exec {t : TState} {pc d a r : Nat} {x : BitVec 64}
    (hpc : t.pc = pc) (hcon : paramAdds.contains pc = true)
    (hr : t.regs a = some (.ptr 64 true (.param (param "1")) 0))
    (hx : t.regs r = some (.bits 64 x))
    (hp : L.paramObjects (param "1") = some (mapParam, P.param1Base)) :
    execLocalA asms L g t (.int ⟨.add, .int .s 64, false, [some d], [.reg a, .reg r]⟩) =
      .ok (PTX.next (setReg t d (.bits 64 (BitVec.ofNat 64 (P.param1Base + x.toNat))))) := by
  rw [execLocalA_noSegment (asms_segment_free L g t)]
  unfold execLocalRule
  simp only [asms, Assumptions.all, List.findSome?_cons, Assumptions.idealArith,
    Assumptions.approx, Assumptions.mulBf16x2, Assumptions.cvtBf16x2, Assumptions.cvtUe8m0,
    Assumptions.lg2Exact, Assumptions.ncReadOnly, Assumption.idealReal, Assumption.approxExact,
    Assumption.ncReadOnly, Assumption.FloatForm.ofOp, Assumption.ApproxForm.ofOp,
    Assumptions.storeDrain, Assumptions.paramPointers, hpc, hcon, readReg, hr, hx,
    Assumptions.offsetOf, pure, Except.pure]
  repeat' split
  all_goals first | omega | simp_all

/-- `run_paramAdd` with the offset in a register. -/
theorem run_paramAddReg {t : TState} {pc d a r : Nat} {x : BitVec 64} {F : List (Nat × Value)}
    (hc : kernel.code[pc]? = some ⟨none, .int ⟨.add, .int .s 64, false, [some d],
      [.reg a, .reg r]⟩⟩)
    (h : At t pc F) (hcon : paramAdds.contains pc = true)
    (hr : t.regs a = some (.ptr 64 true (.param (param "1")) 0))
    (hx : t.regs r = some (.bits 64 x))
    (hp : L.paramObjects (param "1") = some (mapParam, P.param1Base)) :
    V5.Core.run kernel asms L g 1 t =
      some (PTX.next (setReg t d (.bits 64 (BitVec.ofNat 64 (P.param1Base + x.toNat))))) :=
  runOneLocal hc rfl h (paramAddReg_exec h.1 hcon hr hx hp)

/-- A `prefetch.tensormap` of a published descriptor of the `param_1` object, by the kernel's
parameter-pointer reading: the prefetch has no effect on the thread's state. -/
theorem run_prefetchMap {t : TState} {pc a : Nat} {x : BitVec 64} {F : List (Nat × Value)}
    (hc : kernel.code[pc]? = some ⟨none, .prefetchTensorMap true 64 (.reg a)⟩)
    (h : At t pc F) (hpub : prefetchTensorMapSites.contains pc = true)
    (hdisj : paramAdds.contains pc = false)
    (hr : t.regs a = some (.bits 64 x))
    (hm : (L.tensorMaps x.toNat).isSome = true) :
    V5.Core.run kernel asms L g 1 t = some (PTX.next t) := by
  have hpc : t.pc = pc := h.1
  refine run_paramRule hc h rfl ?_
  simp only [asms, Assumptions.all, List.findSome?_cons, Assumptions.idealArith,
    Assumptions.approx, Assumptions.mulBf16x2, Assumptions.cvtBf16x2, Assumptions.cvtUe8m0,
    Assumptions.lg2Exact, Assumptions.ncReadOnly, Assumption.idealReal, Assumption.approxExact,
    Assumption.ncReadOnly, Assumption.FloatForm.ofOp, Assumption.ApproxForm.ofOp,
    Assumptions.storeDrain, Assumptions.paramPointers, hpc, hpub, hdisj, readValue, readReg, hr, hm,
    bind, Except.bind, pure, Except.pure]
  repeat' split
  all_goals first | omega | simp_all

/-- A register not among a list's keys, after adding one key. -/
theorem not_mem_facts_cons {F : List (Nat × Value)} {r s : Nat} {v : Value}
    (h1 : s ≠ r) (h2 : ∀ p ∈ F, p.1 ≠ r) : ∀ p ∈ (s, v) :: F, p.1 ≠ r := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h1
  · exact h2 p hp

/-- The parameter-pointer reading names no rule outside its descriptor sites. -/
theorem paramPointers_localRule_none {L : Launch} {g : Nat} {t : TState} {op : Op}
    (h1 : t.pc ∉ paramAdds) (h2 : t.pc ∉ prefetchTensorMapSites) :
    Assumptions.paramPointers.localRule L g t op = none := by
  simp [Assumptions.paramPointers, h1, h2]

/-- No assumption of the kernel's list has a local rule for one of the role's integer
instructions. -/
theorem asms_localRule_int {L : Launch} {g : Nat} {t : TState} {i : IntInstr}
    (h1 : t.pc ∉ paramAdds) (h2 : t.pc ∉ prefetchTensorMapSites)
    (h3 : t.pc ∉ Assumptions.sharedBitsSites)
    (hp : Assumptions.peerPackRule t (.int i) = none) :
    ∀ a ∈ asms, a.localRule L g t (.int i) = none := by
  intro a ha
  simp only [asms, Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Assumption.idealReal_localRule_none (fun f hf => by
      simp [Assumption.FloatForm.ofOp] at hf)
  · exact Assumption.approxExact_localRule_none (fun f hf => by
      simp [Assumption.ApproxForm.ofOp] at hf)
  · simp only [Assumptions.mulBf16x2]
  · simp only [Assumptions.cvtBf16x2]
  · simp only [Assumptions.cvtUe8m0]
  · simp only [Assumptions.lg2Exact]
  · rfl
  · exact paramPointers_localRule_none h1 h2
  · rfl
  · simp [Assumptions.sharedBits, Assumptions.deadPackRule, h3, hp]
  · rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # `ld.param` of `param_0` through its pointer register, as one segment step

Every role reads the scalar parameters through the pointer register `%rd2` (register 2991,
`.ptr 64 false (.param "…_param_0") 0`). In `seg_ldParam0`, Core's parameter load gives
the destination register the field's little-endian number (`leNat x 0 n`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The register facts of a concrete state. -/
theorem atHolds {t : TState} {pc : Nat} {F : List (Nat × Value)} (h : At t pc F) :
    Holds t.regs F := by
  obtain ⟨-, -, -, -, hF⟩ := h
  exact hF

/-- The `ld.param` access of a by-value parameter object through a 64-bit pointer register. -/
@[expose]
def paramLoad (ty : DType) (off r d : Nat) : MemAccess :=
  { kind := .load, space := some .param, sem := .weak, elem := ty, vec := 1, ext := .same,
    addr := { base := .reg r 64, off := (off : Int) }, dsts := [some d] }

/-- No assumption of the kernel's list has a local rule for an `ld.param` outside the
parameter-pointer sites. -/
theorem asms_localRule_ldParam {t : TState} {a : MemAccess} (h1 : t.pc ∉ paramAdds)
    (h2 : t.pc ∉ prefetchTensorMapSites) : ∀ b ∈ asms, b.localRule L g t (.mem a) = none := by
  intro b hb
  simp only [asms, Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Assumption.idealReal_localRule_none (fun f hf => by
      simp [Assumption.FloatForm.ofOp] at hf)
  · exact Assumption.approxExact_localRule_none (fun f hf => by
      simp [Assumption.ApproxForm.ofOp] at hf)
  · simp only [Assumptions.mulBf16x2]
  · simp only [Assumptions.cvtBf16x2]
  · simp only [Assumptions.cvtUe8m0]
  · simp only [Assumptions.lg2Exact]
  · rfl
  · simp [Assumptions.paramPointers, h1, h2]
  · rfl
  · simp [Assumptions.sharedBits, Assumptions.deadPackRule]
  · rfl

/-- `ld.param` of one element of a by-value parameter object named by a register. -/
theorem ldParamReg_exec {w off r d : Nat} {t : TState} {p : String} {ty : DType}
    {decl : ParamObjectDecl} {base : Nat}
    (hrp : t.regs r = some (.ptr 64 false (.param p) 0))
    (hobj : L.paramObjects p = some (decl, base))
    (hsz : off + w / 8 ≤ decl.bytes)
    (halign : 0 < w / 8 ∧ off % (w / 8) = 0 ∧ decl.alignment % (w / 8) = 0)
    (hsup : V5.Core.ParamSupplied L p off (w / 8))
    (hL : ∀ b ∈ asms, b.localRule L g t (.mem (paramLoad ty off r d)) = none)
    (hw : ty.width = w) (hr : (paramLoad ty off r d).rule = some .threadMove) :
    execLocalA asms L g t (.mem (paramLoad ty off r d)) =
      .ok (PTX.next (setReg t d (paramElem w w (V5.Core.paramNat L p off (w / 8))))) := by
  rw [V5.Core.execLocalA_of_noSeg_noRule noSegments.segFreeAt hL]
  exact V5.Core.execLocal_ldParamReg (rw := 64) (ds := [d]) (.inl ⟨rfl, rfl⟩) hw hrp hobj
    (by simpa using hsz) (by simpa using halign) (by simpa using hsup) hr

/-- The bytes of a field read as its little-endian number. -/
theorem paramNat_leNat {p : String} {off x : Nat} :
    ∀ n k, (∀ j < n, L.paramBytes p (off + (k + j)) = some (leByte x (k + j))) →
      V5.Core.paramNat L p (off + k) n = leNat x k n
  | 0, _, _ => rfl
  | n + 1, k, h => by
    have h0 := h 0 (Nat.succ_pos n)
    simp only [Nat.add_zero] at h0
    have ih := paramNat_leNat n (k + 1) fun j hj => by
      have := h (j + 1) (by omega)
      rwa [show k + (j + 1) = k + 1 + j by omega] at this
    simp only [V5.Core.paramNat, leNat, h0, Option.getD_some]
    rw [show off + k + 1 = off + (k + 1) by omega, ih]

/-- **An `ld.param` of a field of `param_0` through register 2991, as one step**: the register
`d` holds the field's number. -/
theorem seg_ldParam0 (hp : Pre P L m) {pc w off d x : Nat} {ty : DType}
    {F : List (Nat × Value)}
    (hc : kernel.code[pc]? = some ⟨none, .mem (paramLoad ty off 2991 d)⟩)
    (hf : (off, x, w / 8) ∈ p0fields P L)
    (hrp : (Regs.param0Base, .ptr 64 false (.param (param "0")) 0) ∈ F)
    (hd : ∀ q ∈ F, q.1 ≠ d) (hsz : off + w / 8 ≤ 304)
    (hal : 0 < w / 8 ∧ off % (w / 8) = 0 ∧ 8 % (w / 8) = 0) (hw128 : w ≠ 128)
    (h1 : pc ∉ paramAdds) (h2 : pc ∉ prefetchTensorMapSites)
    (hw : ty.width = w) (hr : (paramLoad ty off 2991 d).rule = some .threadMove) :
    Seg kernel asms L g 1 pc F (pc + 1)
      ((d, .bits w (BitVec.ofNat 64 (leNat x 0 (w / 8)))) :: F) := by
  intro t ht
  have hb := p0fields_ok hp _ hf
  have hsup : V5.Core.ParamSupplied L (param "0") off (w / 8) := fun k hk => ⟨_, hb k hk⟩
  have hn : V5.Core.paramNat L (param "0") (off + 0) (w / 8) = leNat x 0 (w / 8) :=
    paramNat_leNat _ 0 fun j hj => by simpa using hb j hj
  have hL : ∀ b ∈ asms, b.localRule L g t (.mem (paramLoad ty off 2991 d)) = none :=
    asms_localRule_ldParam (by rw [ht.1]; exact h1) (by rw [ht.1]; exact h2)
  have hex := ldParamReg_exec (holds_mem (atHolds ht) hrp) hp.param0Object hsz hal hsup hL hw hr
  refine ⟨_, runOneLocal hc rfl ht hex, ?_⟩
  rw [Nat.add_zero] at hn
  rw [paramElem_of_ne hw128, hn]
  exact At.set ht hd

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # A scalar `ld.param` through the parameter pointer, as one step

The roles read their scalar parameters with `ld.param.b32` or `ld.param.b64` from `[%rd2+off]`,
where `%rd2` (register 2991) holds the parameter pointer of `param_0`. The field
`(off, x, n)` of `p0fields` loads as `.bits (8 * n) (BitVec.ofNat 64 (leNat x 0 n))`,
the term `pw x` (`n = 4`) or `pw8 x` (`n = 8`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The bytes of a field of `p0fields` read as the field's value, from any byte of it. -/
theorem p0_bitsFrom (hp : Pre P L m) {off x n : Nat} (hf : (off, x, n) ∈ p0fields P L) :
    ∀ j k, k + j ≤ n → paramObjectBits L (param "0") (off + k) j = .ok (leNat x k j)
  | 0, _, _ => rfl
  | j + 1, k, hk => by
    have hb := p0fields_ok hp _ hf k (by simp only; omega)
    have hr := p0_bitsFrom hp hf j (k + 1) (by omega)
    simp only at hb
    rw [show off + (k + 1) = off + k + 1 by omega] at hr
    simp only [paramObjectBits, hb, hr, leNat, bind, Except.bind, pure, Except.pure]

/-- The shape of a scalar `ld.param` of `param_0` through register 2991. -/
abbrev ldpIns (ty : DType) (off : Int) (d : Nat) : Instr :=
  { guard := none,
    op := Op.mem
      { kind := MemKind.load, space := some StateSpace.param, sem := Sem.weak, scope := none,
        elem := ty, vec := 1, ext := MemExt.same, nc := false, noftz := false,
        hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
        addr := { base := AddrBase.reg 2991 64, off := off }, dsts := [some d], srcs := [],
        mmio := false } }

/-- **A scalar `ld.param` of a field of `param_0`, as one step**: from facts holding the
parameter pointer and not register `d`, the thread steps to the next pc with `d` holding the
field's value. -/
theorem seg_ldp (hp : Pre P L m) {pc d off x n : Nat} {ty : DType} {F : List (Nat × Value)}
    (hc : kernel.code[pc]? = some (ldpIns ty off d))
    (hty : (ty = .int .b 32 ∧ n = 4) ∨ (ty = .int .b 64 ∧ n = 8)) (hal : off % n = 0)
    (hoff : off + n ≤ 304)
    (hf : (off, x, n) ∈ p0fields P L)
    (h2991 : (Regs.param0Base, .ptr 64 false (.param (param "0")) 0) ∈ F) (hd : ∀ q ∈ F, q.1 ≠ d) :
    Seg kernel Assumptions.all L g 1 pc F (pc + 1)
      ((d, .bits (8 * n) (BitVec.ofNat 64 (leNat x 0 n))) :: F) := by
  intro t h
  have hr0 : t.regs 2991 = some (.ptr 64 false (.param (param "0")) 0) :=
    holds_mem (atHolds h) h2991
  have hbits := p0_bitsFrom hp hf n 0 (by omega)
  simp only [Nat.add_zero] at hbits
  refine ⟨_, runOneLocal hc rfl h ?_, At.set h hd⟩
  rw [execLocalA_noSegment (asms_segment_free L g t)]
  rw [execLocalRule_of_none (fun a ha => ?_)]
  · rcases hty with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [execLocal_mem rfl]
      simp [execMove, MemAccess.regs, paramObjectOf, readReg, hr0, hp.param0Object, scalarsParam,
        loadParamObject, hbits, bind, Except.bind, pure, Except.pure, hal, paramElem,
        Functor.map, Except.map, hoff, DType.width, ParamObjectDecl.bytes]
    · rw [execLocal_mem rfl]
      simp [execMove, MemAccess.regs, paramObjectOf, readReg, hr0, hp.param0Object, scalarsParam,
        loadParamObject, hbits, bind, Except.bind, pure, Except.pure, hal, paramElem,
        Functor.map, Except.map, hoff, DType.width, ParamObjectDecl.bytes]
  · simp only [asms, Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Assumptions.paramPointers, Assumptions.sharedBits, Assumptions.deadPackRule,
        h.1] <;> rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The assumptions' constraints on the extensions of the progress layer

The kernel's assumptions do not satisfy `Assumption.WfStep`: the store drain (`storeDrain`) fails
when an exit is appended to a thread whose output stores still read their source, and the
read-only `ld.global.nc` constraint (`ncReadOnly`) reads `Execution.initial`, which `Execution.le`
does not fix. They satisfy `Assumption.WfQuiet` (`wfQuiet_all`): the numeric and site rules
constrain no execution, the commit order survives in-order extensions, the read-only constraint
survives extensions without a new read and with the initial bytes, and the drain survives
extensions without a new exit. An exit keeps all of them when its thread's selected stores have
finished reading (`wf_snoc_exit`), the premise of `Descent.released_stepsQ`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The stores whose source reads must finish before their thread exits. -/
abbrev drainSel : Nat → Bool := Assumptions.storeDrain.storeReadsBeforeExit

/-- **The assumptions' constraints survive every quiet extension that performs its commit
arrive-ons in order.** -/
theorem wfQuiet_all : Assumption.WfQuiet (fun _ => true) L kernel mem0 Assumptions.all := by
  intro X Y hX hle hord hq a ha
  have hold := hX.asm a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact hold
  · exact PTX.V5.Descent.ncReadOnly_wf_quiet hold hq
  · exact TensorStore.ReadsDrainedBeforeExit.quietExt hold hle hq
  · exact PTX.V5.Descent.commitOrderAt_wf_ext (sel := fun _ => true)
      (fun _ _ => rfl) hX hold hle hord

/-- **Appending an event that is no `ld.global.nc` read keeps the constraints** when, if it is an
exit, the thread's selected stores have finished reading their source. -/
theorem wf_snoc (hX : Consistent L kernel Assumptions.all mem0 X) {g : Nat} {e : Event}
    {r : Nat → Option AsyncCopy.Ref} (hnc : ∀ a bs, e.kind ≠ .nc a bs)
    (hd : e.kind = .exit → TensorStore.Drained drainSel X g) :
    ∀ a ∈ Assumptions.all, a.wf L mem0 (X.snoc g e r) := by
  intro a ha
  have hold := hX.asm a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact hold
    | exact hold.snoc fun hk i hi hs => hd hk i hi hs
    | exact Assumption.commitPerformedAt_extend (fun _ _ => rfl) hold hX.tcCommit le_snoc
        (Execution.notifiedInOrder_of_eq (sel := fun _ => true) rfl)
    | (intro f pc' acc bs he hs
       rw [snoc_get] at he
       split_ifs at he
       · cases he
         exact (hnc acc bs rfl).elim
       · exact hold f pc' acc bs he hs)

/-- **Appending an exit keeps the constraints** when the thread's selected stores have finished
reading their source. -/
theorem wf_snoc_exit (hX : Consistent L kernel Assumptions.all mem0 X) {g pc : Nat}
    {r : Nat → Option AsyncCopy.Ref} (hd : TensorStore.Drained drainSel X g) :
    ∀ a ∈ Assumptions.all, a.wf L mem0 (X.snoc g ⟨pc, .exit⟩ r) :=
  wf_snoc hX (fun _ _ h => by cases h) fun _ => hd

/-- **Appending a weak read keeps the constraints**: the read-only constraint is about the
`ld.global.nc` reads, and the others do not look at reads. -/
theorem wf_snoc_read (hX : Consistent L kernel Assumptions.all mem0 X) {g pc : Nat} {a : Acc}
    {bs : List (Option Byte)} {r : Nat → Option AsyncCopy.Ref} :
    ∀ q ∈ Assumptions.all, q.wf L mem0 (X.snoc g ⟨pc, .rd a bs⟩ r) :=
  wf_snoc hX (fun _ _ h => by cases h) fun h => by cases h

/-- **Appending an `ld.global.nc` read of the launch content keeps the constraints.** -/
theorem wf_snoc_nc (hX : Consistent L kernel Assumptions.all mem0 X) {g pc : Nat} {a : Acc} :
    ∀ q ∈ Assumptions.all,
      q.wf L mem0 (X.snoc g ⟨pc, .nc a (X.launchBytes mem0 a)⟩ (fun _ => none)) := by
  intro q hq
  have hold := hX.asm q hq
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact hold
    | exact hold.snoc fun hk => by cases hk
    | exact Assumption.commitPerformedAt_extend (fun _ _ => rfl) hold hX.tcCommit le_snoc
        (Execution.notifiedInOrder_of_eq (sel := fun _ => true) rfl)
    | (intro f pc' acc bs he hs
       rw [snoc_get] at he
       split_ifs at he
       · obtain ⟨rfl, rfl⟩ := Kind.nc.inj (congrArg Event.kind (Option.some.inj he))
         refine ⟨by simp [Execution.launchBytes], fun k hk c hc => ?_⟩
         simp [Execution.launchBytes, List.getElem?_range hk, hc]
         rfl
       · exact hold f pc' acc bs he hs)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

section

public section

/-! # The LSE word a row's lane computes is the reference's

The epilogue word `w0LseV` of the sum `s = l + l'` of the two lanes' carried sums and the carried
maximum `m`: when the row sum `R = s 2 ^ m` is zero the word is `+inf`, and otherwise the word
is the number `lseLog2Factor * log2 R` that the Spec's `lse` is. A lane with no true maximum
(`r = -inf`) has an empty row. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

/-- **The row's LSE word** (`w0LseV`): `+inf` bits for a zero row sum, else the Spec's number. -/
theorem w0LseV_row {r : EReal} {l lP m R : ℝ} (hl : 0 ≤ l) (hlP : 0 ≤ lP)
    (hs : (l + lP) * (2 : ℝ) ^ m = R) (hbot : r = ⊥ → R = 0) :
    (R = 0 ∧ w0LseV (w0ESum r l + w0ESum r lP) (w0EMax r m) =
        .bits 32 (BitVec.ofNat 64 2139095040)) ∨
      (R ≠ 0 ∧ w0LseV (w0ESum r l + w0ESum r lP) (w0EMax r m) =
        .float .f32 (lseLog2Factor * (Real.log R / Real.log 2))) := by
  by_cases hr : r = ⊥
  · left
    refine ⟨hbot hr, ?_⟩
    simp [w0LseV, w0ESum, w0EMax, hr]
  · have hE : ∀ x, w0ESum r x = x := fun x => by simp [w0ESum, hr]
    have hM : w0EMax r m = (m : EReal) := by simp [w0EMax, hr]
    rw [hE, hE, hM]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ m := Real.rpow_pos_of_pos (by norm_num) m
    by_cases hR : R = 0
    · left
      refine ⟨hR, ?_⟩
      have : l + lP = 0 := by
        rw [hR] at hs
        rcases mul_eq_zero.mp hs with h | h
        · exact h
        · exact absurd h h2.ne'
      simp [w0LseV, this]
    · right
      refine ⟨hR, ?_⟩
      have hpos : 0 < l + lP := by
        rcases (add_nonneg hl hlP).lt_or_eq with h | h
        · exact h
        · exfalso; apply hR; rw [← hs, ← h]; simp
      have hne : ¬ (l + lP = 0 ∨ (m : EReal) = ⊥) := by
        rintro (h | h)
        · exact hpos.ne' h
        · exact EReal.coe_ne_bot _ h
      simp only [w0LseV, hne, ↓reduceIte, EReal.toReal_coe]
      congr 1
      have hlog : Real.log R = Real.log (l + lP) + m * Real.log 2 := by
        rw [← hs, Real.log_mul hpos.ne' h2.ne', Real.log_rpow (by norm_num)]
      rw [hlog, add_div, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
      ring

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The output a row's lane stores is the reference's

The accumulator word `O` of a column, with `O 2 ^ m = N` (the numerator of the column), times the
factor `w0Fac (l + l') sk m` of the sums `l`, `l'` of the lane and its partner, with
`(l + l') 2 ^ m = R` the row sum and the sink word `sk` of weight `W`: `0` for a zero row sum,
else `N / (R + W)`, the Spec's `attn` (`w0Fac_attn`). A lane with no true maximum has an empty
row. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

/-- **The factor of the output** gives the reference's quotient. -/
theorem w0Fac_attn {r sk : EReal} {l lP m R N O W : ℝ} (hl : 0 ≤ l) (hlP : 0 ≤ lP)
    (hs : (l + lP) * (2 : ℝ) ^ m = R) (hbot : r = ⊥ → R = 0) (hO : O * (2 : ℝ) ^ m = N)
    (hsk : (sk = ⊥ ∧ W = 0) ∨ ∃ x : ℝ, sk = (x : EReal) ∧ W = (2 : ℝ) ^ x) :
    O * w0Fac (w0ESum r l + w0ESum r lP) sk m = if R = 0 then 0 else N / (R + W) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ m := Real.rpow_pos_of_pos (by norm_num) m
  have hz : ∀ s : ℝ, s = 0 → O * w0Fac s sk m = 0 := fun s hs0 => by simp [w0Fac, hs0]
  by_cases hr : r = ⊥
  · have hR := hbot hr
    simp only [hR, ↓reduceIte]
    exact hz _ (by simp [w0ESum, hr])
  have hE : ∀ x, w0ESum r x = x := fun x => by simp [w0ESum, hr]
  rw [hE, hE]
  by_cases hR : R = 0
  · simp only [hR, ↓reduceIte]
    refine hz _ ?_
    rw [hR] at hs
    rcases mul_eq_zero.mp hs with h | h
    · exact h
    · exact absurd h h2.ne'
  simp only [hR, ↓reduceIte]
  have hs0 : l + lP ≠ 0 := fun h => hR (by rw [← hs, h, zero_mul])
  have hsk2 : w0Sk2 sk m * (2 : ℝ) ^ m = W := by
    rcases hsk with ⟨h, rfl⟩ | ⟨x, h, rfl⟩
    · simp [w0Sk2, h]
    · subst h
      simp only [w0Sk2, EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe]
      rw [← Real.rpow_add (by norm_num)]
      simp
  have hpos : 0 ≤ w0Sk2 sk m := by
    unfold w0Sk2
    split_ifs
    · exact le_rfl
    · exact (Real.rpow_pos_of_pos (by norm_num) _).le
  have hden : (l + lP) + w0Sk2 sk m ≠ 0 := by
    have : 0 < l + lP := lt_of_le_of_ne (add_nonneg hl hlP) (Ne.symm hs0)
    exact (add_pos_of_pos_of_nonneg this hpos).ne'
  have hR' : R + W ≠ 0 := by
    rw [← hs, ← hsk2, ← add_mul]
    exact mul_ne_zero hden h2.ne'
  unfold w0Fac
  simp only [hs0, ↓reduceIte]
  rw [← hs, ← hsk2, ← add_mul] at *
  field_simp
  rw [← hO]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end

section

public section

/-! # The idle code's first event, and the walk to it

Warpgroup 1's idle code (pcs 2587–2605) is entered by the head's dispatch and by the lanes of the
MMA and TMA warps that lose their election. Its local prefix (pcs 2587–2595: the batch size's
load and test, the two length pointers' loads and tests) leads, depending on the launch, to its
first event (`idleFirst`): the return for a CTA beyond the batch, else the first length load the
set pointers ask for, else named barrier 12. `idleVal` is the register table there (the
pointers, the row's addresses in them, the barrier's id and count, else the entry table).

`IdleWalk.walk`: from pc 2587 with the batch row and the parameter pointer (`idleWk0`), local
steps reach the idle code's first event with its table. A role handing a lane to the idle code
composes its walk to pc 2587 with this one. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

/-- A length load retains its address and the operands of the remaining idle walk. -/
@[expose]
def IdleSite.regs : IdleSite → List Nat
  | .ldA => [460, Regs.reg_load_42_addr_lhs, Regs.reg_load_41_addr0]
  | .ldB => [Regs.reg_load_42_addr0]
  | .bar => [Regs.reg_bar_14_src0, Regs.reg_bar_14_src1]
  | .ret => []

section
variable (P : Params) (L : Launch) (g : Nat)

/-- After the top-k length's test: the extra length's load, or the barrier. -/
@[expose]
def idleAfterA : IdleSite :=
  if eqz64 (pw8 (P.extraTopkLenBase.getD 0)) then .bar else .ldB

/-- **The idle code's first event.** -/
@[expose]
def idleFirst : IdleSite :=
  if scmp .ge .s (r2W L g) (pw P.b) then .ret
  else if eqz64 (pw8 (P.topkLenBase.getD 0)) then idleAfterA P else .ldA

/-- The idle code's registers beyond the entry table. -/
@[expose]
def idleVals : List (Nat × Value) :=
  [(920, w32 (pw P.b)), (3015, .bits 64 (pw8 (P.topkLenBase.getD 0))),
   (3016, .bits 64 (pw8 (P.extraTopkLenBase.getD 0))),
   (3106, .bits 64 (add64 (pw8 (P.topkLenBase.getD 0)) (mulWide .u (r2W L g) 4))),
   (3108, .bits 64 (add64 (pw8 (P.extraTopkLenBase.getD 0)) (mulWide .u (r2W L g) 4))),
   (923, w32 (i32 12)), (924, w32 (i32 384))]

/-- **The idle code's register table.** -/
@[expose]
def idleVal (r : Nat) : Value := ((idleVals P L g).lookup r).getD (entryVal L g r)

/-- The facts at an event of the idle code. -/
abbrev idleEnd (s : IdleSite) : List (Nat × Value) :=
  factsFrom s.regs (idleVal P L g)

/-- The facts at pc 2587: the batch row and the parameter pointer. -/
abbrev idleWk0 : List (Nat × Value) :=
  [(460, w32 (r2W L g)), (Regs.param0Base, .ptr 64 false (.param (param "0")) 0)]

/-- The facts after the two pointer loads (pc 2592). -/
abbrev idleWk2 : List (Nat × Value) :=
  (3016, .bits 64 (pw8 (P.extraTopkLenBase.getD 0))) ::
    (3015, .bits 64 (pw8 (P.topkLenBase.getD 0))) :: idleWk0 L g

end

namespace IdleWalk

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The batch size's load (pc 2587). -/
theorem walk_b (hp : Pre P L m) :
    Seg kernel Assumptions.all L g 1 2587 (idleWk0 L g) 2588
      ((920, w32 (pw P.b)) :: idleWk0 L g) :=
  seg_ldp hp (PTX.V5.Cert.codeTable_at Paths5.path_entry_branch_ok (i := 0) rfl)
    (.inl ⟨rfl, rfl⟩) (by decide) (by decide)
    (by simp [p0fields]) (by simp) (by simp)

/-- The decoded batch test lands at return or preserves the two entry registers. -/
private theorem walk_batch :
    let past := scmp .ge .s (r2W L g) (pw P.b)
    Seg kernel Assumptions.all L g 2 2588 ((920, w32 (pw P.b)) :: idleWk0 L g)
      (if past then 3611 else 2590) (if past then [] else idleWk0 L g) := by
  dsimp only
  intro t ht
  obtain ⟨v, hr, hpc, hs, ha, hf, hframe⟩ := Wg1V5.idleBatchEntry
    (row := r2W L g) (batch := pw P.b) ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1
    (holds_mem ht.2.2.2.2 (by simp [idleWk0]))
    (holds_mem ht.2.2.2.2 (List.mem_cons_self ..))
  refine ⟨v, hr, hpc, hs, ha, hf, ?_⟩
  by_cases h : scmp .ge .s (r2W L g) (pw P.b) = true
  · simp [h]
  · simp only [h]
    obtain ⟨_, hrow, hptr, _⟩ := ht.2.2.2.2
    exact ⟨(hframe 460 (by decide)).trans hrow, (hframe 2991 (by decide)).trans hptr, trivial⟩

private abbrev idleMainPointerFacts (P : Params) (L : Launch) (g : Nat) :=
  (3015, .bits 64 (pw8 (P.topkLenBase.getD 0))) :: idleWk0 L g

/-- Past the batch test, with the two pointer loads (pcs 2588–2591). -/
theorem walk_ptrs (hp : Pre P L m) (hb : ¬ scmp .ge .s (r2W L g) (pw P.b) = true) :
    Seg kernel Assumptions.all L g 4 2588 ((920, w32 (pw P.b)) :: idleWk0 L g) 2592
      (idleWk2 P L g) := by
  have htest : Seg kernel Assumptions.all L g 2 2588 ((920, w32 (pw P.b)) :: idleWk0 L g)
      2590 (idleWk0 L g) := by
    simpa only [hb, Bool.false_eq_true, ↓reduceIte] using (walk_batch (P := P) (L := L) (g := g))
  have hmain : Seg kernel Assumptions.all L g 1 2590
      (idleWk0 L g) 2591 (idleMainPointerFacts P L g) :=
    seg_ldp hp (PTX.V5.Cert.codeTable_at Paths5.path_entry_306_ok (i := 0) rfl)
      (.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by simp [p0fields]) (by simp) (by simp)
  have hextra : Seg kernel Assumptions.all L g 1 2591 (idleMainPointerFacts P L g) 2592
      (idleWk2 P L g) :=
    seg_ldp hp (PTX.V5.Cert.codeTable_at Paths5.path_entry_306_ok (i := 1) rfl)
      (.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by simp [p0fields]) (by simp) (by simp)
  exact htest.comp (hmain.comp hextra)

private theorem walk_lengths :
    let topkPtr := pw8 (P.topkLenBase.getD 0)
    let s := if eqz64 topkPtr then idleAfterA P else .ldA
    Seg kernel Assumptions.all L g (if eqz64 topkPtr then 6 else 4) 2592 (idleWk2 P L g)
      s.pc (idleEnd P L g s) := by
  dsimp only
  intro t ht
  let topkPtr := pw8 (P.topkLenBase.getD 0)
  let extraPtr := pw8 (P.extraTopkLenBase.getD 0)
  let s := if eqz64 topkPtr then idleAfterA P else .ldA
  obtain ⟨hB, hA, hy, -⟩ := ht.2.2.2.2
  obtain ⟨u, hr, hAt⟩ := Wg1V5.idleLengthEntry (L := L) (g := g) (row := r2W L g)
    (topkPtr := topkPtr) (extraPtr := extraPtr) ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 hy hA hB
  change u.pc = s.pc ∧ u.sub = 0 ∧ u.acc = [] ∧ u.fault = none ∧
    Wg1V5.idleRegisters topkPtr extraPtr (r2W L g) s u at hAt
  obtain ⟨hpc, hs, ha, hf, hregs⟩ := hAt
  refine ⟨u, hr, ?_⟩
  change At u s.pc (idleEnd P L g s)
  generalize hsite : s = site at hpc hregs ⊢
  cases site with
  | ldA => exact ⟨hpc, hs, ha, hf, hregs.1, hregs.2.1, hregs.2.2, trivial⟩
  | ldB => exact ⟨hpc, hs, ha, hf, hregs, trivial⟩
  | bar => exact ⟨hpc, hs, ha, hf, hregs.1, hregs.2, trivial⟩
  | ret => exact ⟨hpc, hs, ha, hf, trivial⟩

theorem walk_ret (hp : Pre P L m) (hb : scmp .ge .s (r2W L g) (pw P.b) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 2587 (idleWk0 L g) 3611 (idleEnd P L g .ret) := by
  refine ⟨3, (walk_b hp).comp (n := 2) ?_⟩
  simpa only [hb, ↓reduceIte, idleEnd, IdleSite.regs, factsFrom, List.map_nil] using
    (walk_batch (P := P) (L := L) (g := g))

theorem walk_A (hp : Pre P L m) (hb : ¬ scmp .ge .s (r2W L g) (pw P.b) = true)
    (hA : ¬ eqz64 (pw8 (P.topkLenBase.getD 0)) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 2587 (idleWk0 L g) 2596 (idleEnd P L g .ldA) := by
  refine ⟨9, ((walk_b hp).comp (walk_ptrs hp hb)).comp (n := 4) ?_⟩
  simpa only [hA, Bool.false_eq_true, ↓reduceIte, IdleSite.pc] using
    (walk_lengths (P := P) (L := L) (g := g))

theorem walk_B (hp : Pre P L m) (hb : ¬ scmp .ge .s (r2W L g) (pw P.b) = true)
    (hA : eqz64 (pw8 (P.topkLenBase.getD 0)) = true)
    (hB : ¬ eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 2587 (idleWk0 L g) 2601 (idleEnd P L g .ldB) := by
  refine ⟨11, ((walk_b hp).comp (walk_ptrs hp hb)).comp (n := 6) ?_⟩
  simpa only [idleAfterA, hA, hB, Bool.false_eq_true, ↓reduceIte, IdleSite.pc] using
    (walk_lengths (P := P) (L := L) (g := g))

theorem walk_bar (hp : Pre P L m) (hb : ¬ scmp .ge .s (r2W L g) (pw P.b) = true)
    (hA : eqz64 (pw8 (P.topkLenBase.getD 0)) = true)
    (hB : eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 2587 (idleWk0 L g) 2604 (idleEnd P L g .bar) := by
  refine ⟨11, ((walk_b hp).comp (walk_ptrs hp hb)).comp (n := 6) ?_⟩
  simpa only [idleAfterA, hA, hB, ↓reduceIte, IdleSite.pc] using
    (walk_lengths (P := P) (L := L) (g := g))

/-- **The walk from pc 2587 to the idle code's first event.** -/
theorem walk (hp : Pre P L m) :
    ∃ n, Seg kernel Assumptions.all L g n 2587 (idleWk0 L g) (idleFirst P L g).pc
      (idleEnd P L g (idleFirst P L g)) := by
  unfold idleFirst idleAfterA
  split_ifs with hb hA hB
  · exact walk_ret hp hb
  · exact walk_bar hp hb hA hB
  · exact walk_B hp hb hA hB
  · exact walk_A hp hb hA

end IdleWalk

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The slots of the glued time table

Plain numbers only: the one design every role's local time (`<Role>/Time.lean`) and the glued
table (`Common/Time.lean`) are built on. No role and no state is named here; the roles name these
numbers, and each channel's waiter/producer facts are proved from the inequalities below.

**The stride.** Every role's block `r` of the main loop sits at
`frame r + <role>Off + <site offset>` with `frame r = loopBase + stride * r` and one stride
`stride = 128` for every role. The largest per-block need is the MMA lane's (`mmaPvc + 1 = 115`
places): between its commit to `qk_done` and its wait on `so_ready` lies warpgroup 0's block
from its `qk_done` wait to its `so_ready` arrival (72 places).
Every role pads its block to the stride (`*_span`).

**The origins.** A role's local place `p` is at glued time `<role>Org + p` (`Common/Time.lean`):
warpgroup 0 at `wg0Org = 100`, the MMA lane and the index warp at `mmaOrg = ixOrg = 103`
(`idleBase`), the TMA lane and the dequantizer at `tmaOrg = deqOrg = 132`. The prologues stay
below `loopBase = 140`. The local place of a role's block `r` site is `<role>Blk0 + stride * r +
<site offset>` with `<role>Blk0 = loopBase + <role>Off - <role>Org` (`*_loop`).

**The end.** Named barrier 12 (every warp's last event but the return) is at the one constant
slot `endSlot = loopBase + stride * (2 ^ 26 + 4)` for every role (the idle code of warpgroup 1
too), above every block place for `R < 2 ^ 26` blocks; the return is one later.

## The channels (glued slots; `r` the block; producer place `<` waiter place)

Each row: channel; producer pc: slot; waiter pcs: slots (`frame r = 140 + 128 r`).

* `q_tma`: MMA loads 1906..1927 and arrival 1929; waiter MMA 1931 (the lane itself).
* `q_utccp`: MMA commit 1982: 134; waiters MMA 1983, TMA 2205, dequant 2644: `qUtccpSlot = 135`.
* `last_store_done`: wg0 arrival 200: `lastArr = 105`; TMA 2209: `lastWait = 136`.
* `valid_coord_ready[r%4]`: index 2476/2565: `crArr r = frame r + 12`; wg0 264:
  `crWaitW0 r = frame r + 213`, TMA 2234: `crWaitT r = frame r + 16`.
* `valid_coord_free[r%4]`: wg0 571: `cfArrW0 r = frame r + 248`, TMA 2308:
  `cfArrT r = frame r + 99`; index 2446/2534 in block `r + 4`: `cfWait (r + 4) = frame (r+4) + 6`.
* `raw_ready[r%2]`: TMA 2305: `rrArr r = frame r + 98`; dequant 2677: `rrWait r = frame r + 104`.
* `raw_free[r%2]`: dequant 3599: `rfArr r = frame r + 188`; TMA 2245 in block `r + 2`:
  `rfWait (r + 2) = frame (r+2) + 17`.
* `dequant_ready[r%2]`: dequant 3597: `drArr r = frame r + 187`; MMA 2012:
  `drWait r = frame r + 192`.
* `qk_done[r%2]`: MMA commit 2105: `qkCommit r = frame r + 210`; wg0 272:
  `qkWait r = frame r + 214`.
* `so_ready[r%2]`: wg0 1122: `soArr r = frame r + 286`; MMA 2107: `soWait r = frame r + 296`.
* `sv_done[r%2]`: MMA commit 2148: `svCommit r = frame r + 306`; dequant 2684 in block `r + 2`:
  `svWaitD (r + 2) = frame (r+2) + 105`; wg0 1184 after the last block `R - 1`:
  `svWaitW0 R = frame R + 181`.
* barrier 12: every role (pcs 1835, 2160, 2330, 2585, 2604, 3610) at `endSlot`.

Barriers 9, 10/11 are inside warpgroup 0: the same table for every warp, so the same place.
The free rings' first uses (`raw_free` blocks 0, 1; `valid_coord_free` blocks 0–3; the
dequantizer's `sv_done` blocks 0, 1) pass at once (parity `okPolls + 1`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof

/-- The slot of the commit to `bar_q_utccp`: the time of the MMA lane's wait at pc 1983. -/
@[expose]
def qUtccpSlot : Nat := 135

/-! ### Stride, origins, blocks -/

/-- **The block stride** shared by every role. -/
@[expose]
def stride : Nat := 128
/-- The first block's frame. -/
@[expose]
def loopBase : Nat := 140
/-- Block `r`'s frame. -/
@[expose]
def frame (r : Nat) : Nat := loopBase + stride * r

/-- The glued time of a role's local place `0`. -/
@[expose]
def wg0Org : Nat := 100
@[expose]
def mmaOrg : Nat := 103
@[expose]
def ixOrg : Nat := 103
@[expose]
def tmaOrg : Nat := 132
@[expose]
def deqOrg : Nat := 132

/-- A role's block offset in the frame. -/
@[expose]
def ixOff : Nat := 0
@[expose]
def tmaOff : Nat := 16
@[expose]
def deqOff : Nat := 104
@[expose]
def mmaOff : Nat := 192
@[expose]
def wg0Off : Nat := 212

/-! ### Site offsets in a role's block -/

/-- Index warp: the wait on `valid_coord_free`, the arrival on `valid_coord_ready`; the block's
places `0 .. ixSpan - 1` (the two index pairs' loads of two elements each come first: the first
pair 0–1, the extra cache's first pair 2–3, the next pair 4–5; `Index/Time.lean`). -/
@[expose]
def ixWait : Nat := 6
@[expose]
def ixArr : Nat := 12
@[expose]
def ixSpan : Nat := 13
/-- TMA lane: the waits on `valid_coord_ready`, `raw_free`, the arrivals on `raw_ready`,
`valid_coord_free` (its `Site.idx`). -/
@[expose]
def tmaCw : Nat := 0
@[expose]
def tmaRw : Nat := 1
@[expose]
def tmaRa : Nat := 82
@[expose]
def tmaCf : Nat := 83
/-- Dequantizer: the waits on `raw_ready`, `sv_done`, the arrivals on `dequant_ready`,
`raw_free` (its `Site.idx`). -/
@[expose]
def deqWraw : Nat := 0
@[expose]
def deqWsv : Nat := 1
@[expose]
def deqArrD : Nat := 83
@[expose]
def deqArrF : Nat := 84
/-- MMA lane: the wait on `dequant_ready`, the commit to `qk_done`, the wait on `so_ready` (after
the pad), the commit to `sv_done`. -/
@[expose]
def mmaKv : Nat := 0
@[expose]
def mmaQkc : Nat := 18
@[expose]
def mmaSo : Nat := 104
@[expose]
def mmaPvc : Nat := 114
/-- Warpgroup 0: the waits on `valid_coord_ready`, `qk_done`, the arrivals on
`valid_coord_free`, `so_ready` (from its block's first site, barrier 9 at pc 256). -/
@[expose]
def w0Wv : Nat := 1
@[expose]
def w0Wq : Nat := 2
@[expose]
def w0ArrV : Nat := 36
@[expose]
def w0ArrS : Nat := 74
/-- Warpgroup 0's epilogue after `R` blocks starts at `frame R + w0Epi`; its wait on `sv_done` is
`w0Wsv` later. -/
@[expose]
def w0Epi : Nat := 176
@[expose]
def w0Wsv : Nat := 5
/-- Warpgroup 0's set-up: the arrival on `last_store_done` at local place 5. -/
@[expose]
def w0ArrL : Nat := 5
/-- The TMA lane's wait on `last_store_done` at local place 4. -/
@[expose]
def tmaLastW : Nat := 4

/-- **The slot before the elections of warps 4 and 5**: a lane of either warp without its
election event (pc 1853, 2165) is at its startup, warpgroup 1's head (glued times below
`idleBase = 103`) or its role's first state at the election site (`mmaOrg`, `tmaOrg`). -/
@[expose]
def electSlot : Nat := tmaOrg

/-- The bound on the block count (`2 ^ 26`, `blockCap_eq`). -/
@[expose]
def blockCap : Nat := 67108864

/-- **Barrier 12's slot**, the same for every role. -/
@[expose]
def endSlot : Nat := loopBase + stride * (blockCap + 4)

/-- Warpgroup 0's epilogue frame after `R` blocks. -/
@[expose]
def epi (R : Nat) : Nat := frame R + w0Epi

/-! ### Local block bases (`<role>Org + <role>Blk0 = loopBase + <role>Off`) -/

@[expose]
def ixBlk0 : Nat := loopBase + ixOff - ixOrg
@[expose]
def tmaBlk0 : Nat := loopBase + tmaOff - tmaOrg
@[expose]
def deqBlk0 : Nat := loopBase + deqOff - deqOrg
@[expose]
def mmaBlk0 : Nat := loopBase + mmaOff - mmaOrg
@[expose]
def wg0Blk0 : Nat := loopBase + wg0Off - wg0Org
@[expose]
def wg0EpiBlk0 : Nat := loopBase + w0Epi - wg0Org

/-! ### The channel slots (glued times) -/

/-- `last_store_done`: warpgroup 0's arrival, the TMA lane's wait. -/
@[expose]
def lastArr : Nat := wg0Org + w0ArrL
@[expose]
def lastWait : Nat := tmaOrg + tmaLastW
/-- `valid_coord_ready[r % 4]`. -/
@[expose]
def crArr (r : Nat) : Nat := frame r + ixOff + ixArr
@[expose]
def crWaitW0 (r : Nat) : Nat := frame r + wg0Off + w0Wv
@[expose]
def crWaitT (r : Nat) : Nat := frame r + tmaOff + tmaCw
/-- `valid_coord_free[r % 4]`: block `r`'s arrivals, block `r`'s wait (of block `r - 4`'s). -/
@[expose]
def cfArrW0 (r : Nat) : Nat := frame r + wg0Off + w0ArrV
@[expose]
def cfArrT (r : Nat) : Nat := frame r + tmaOff + tmaCf
@[expose]
def cfWait (r : Nat) : Nat := frame r + ixOff + ixWait
/-- `raw_ready[r % 2]`. -/
@[expose]
def rrArr (r : Nat) : Nat := frame r + tmaOff + tmaRa
@[expose]
def rrWait (r : Nat) : Nat := frame r + deqOff + deqWraw
/-- `raw_free[r % 2]`: block `r`'s arrival, block `r`'s wait (of block `r - 2`'s). -/
@[expose]
def rfArr (r : Nat) : Nat := frame r + deqOff + deqArrF
@[expose]
def rfWait (r : Nat) : Nat := frame r + tmaOff + tmaRw
/-- `dequant_ready[r % 2]`. -/
@[expose]
def drArr (r : Nat) : Nat := frame r + deqOff + deqArrD
@[expose]
def drWait (r : Nat) : Nat := frame r + mmaOff + mmaKv
/-- `qk_done[r % 2]`. -/
@[expose]
def qkCommit (r : Nat) : Nat := frame r + mmaOff + mmaQkc
@[expose]
def qkWait (r : Nat) : Nat := frame r + wg0Off + w0Wq
/-- `so_ready[r % 2]`. -/
@[expose]
def soArr (r : Nat) : Nat := frame r + wg0Off + w0ArrS
@[expose]
def soWait (r : Nat) : Nat := frame r + mmaOff + mmaSo
/-- `sv_done[r % 2]`: block `r`'s commit, the dequantizer's block-`r` wait (of block `r - 2`'s),
warpgroup 0's wait after `R` blocks (of block `R - 1`'s). -/
@[expose]
def svCommit (r : Nat) : Nat := frame r + mmaOff + mmaPvc
@[expose]
def svWaitD (r : Nat) : Nat := frame r + deqOff + deqWsv
@[expose]
def svWaitW0 (R : Nat) : Nat := epi R + w0Wsv

/-! ### The required inequalities: producer place `<` waiter place -/

section
/-- Unfold every slot and close by `omega`. -/
local macro "slot_omega" : tactic => `(tactic| (simp only [
  qUtccpSlot, stride, loopBase, frame, wg0Org, mmaOrg, ixOrg, tmaOrg, deqOrg, ixOff, tmaOff,
  deqOff, mmaOff, wg0Off, ixWait, ixArr, ixSpan, tmaCw, tmaRw, tmaRa, tmaCf, deqWraw, deqWsv,
  deqArrD, deqArrF, mmaKv, mmaQkc, mmaSo, mmaPvc, w0Wv, w0Wq, w0ArrV, w0ArrS, w0Epi, w0Wsv,
  w0ArrL, tmaLastW, electSlot, endSlot, blockCap, epi, lastArr, lastWait, crArr, crWaitW0, crWaitT,
  cfArrW0, cfArrT, cfWait, rrArr, rrWait, rfArr, rfWait, drArr, drWait, qkCommit, qkWait, soArr,
  soWait, svCommit, svWaitD, svWaitW0] at *) <;> omega)

/-- `q_utccp`: the MMA lane's commit (local place 31) is before the slot. -/
theorem qUtccp_lt : mmaOrg + 31 < qUtccpSlot := by slot_omega
/-- `valid_coord_ready`: the index warp's arrival is before both waits of the block. -/
theorem cr_lt_w0 (r : Nat) : crArr r < crWaitW0 r := by slot_omega
theorem cr_lt_t (r : Nat) : crArr r < crWaitT r := by slot_omega
/-- `raw_free`: block `r`'s arrival before the TMA wait of block `r + 2`. -/
theorem rf_lt (r : Nat) : rfArr r < rfWait (r + 2) := by slot_omega
/-- `dequant_ready`. -/
theorem dr_lt (r : Nat) : drArr r < drWait r := by slot_omega
/-- `qk_done`. -/
theorem qk_lt (r : Nat) : qkCommit r < qkWait r := by slot_omega
/-- `sv_done`: block `r`'s commit before the dequantizer's wait of block `r + 2`, and the last
block's before warpgroup 0's wait after the loop. -/
theorem sv_lt_d (r : Nat) : svCommit r < svWaitD (r + 2) := by slot_omega
theorem sv_lt_w0 (R : Nat) (h : 1 ≤ R) : svCommit (R - 1) < svWaitW0 R := by slot_omega

/-- **Before the elections**: the MMA and TMA lanes' first states and warpgroup 1's head (glued
times at most `wg0Org + 3`, one past its last state) are at most `electSlot`, which is before the
`q_utccp` slot and every block's frame, so a lane that has not elected is short of every channel
event of the lag rows (`Common/Export/PreElect.lean`). -/
theorem elect_le : wg0Org + 3 ≤ electSlot ∧ mmaOrg ≤ electSlot ∧ tmaOrg ≤ electSlot := by
  slot_omega
theorem elect_lt_q : electSlot < qUtccpSlot := by slot_omega
theorem elect_lt (r o : Nat) : electSlot < frame r + o := by slot_omega

/-! ### Order inside a role -/

/-- The local block bases are past the prologues. -/
theorem loops : ixBlk0 = 37 ∧ tmaBlk0 = 24 ∧ deqBlk0 = 112 ∧ mmaBlk0 = 229 ∧ wg0Blk0 = 252 ∧
    wg0EpiBlk0 = 216 := by decide
end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

section
public section

/-! # The length words a `.nc` load reads

-- domain: consistent

A `.nc` read of four bytes at a length array's row (`ReadsLaunchWord`) at one of the sites of the
assumption `ncReadOnly` returns the launch content (`rebuild_word`): the row's length word
(`rebuild_topk`, `rebuild_extra`). The array's pointer word is the pointer (`pw8_eq`), and the
row's address its 64-bit sum (`lenAddr_eq`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- The little-endian number of `n` bytes of `x` from byte `k`. -/
theorem leNat_eq (x : Nat) : ∀ n k, leNat x k n = x / 256 ^ k % 256 ^ n
  | 0, k => by simp [leNat, Nat.mod_one]
  | n + 1, k => by
    rw [leNat, leNat_eq x n (k + 1), pow_succ, Nat.pow_succ, ← Nat.div_div_eq_div_mul,
      Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]
    simp [leByte, BitVec.toNat_ofNat]

/-- A pointer word of `param_0`. -/
theorem pw8_eq (x : Nat) (h : x < 2 ^ 64) : pw8 x = BitVec.ofNat 64 x := by
  simp only [pw8, leNat_eq, pow_zero, Nat.div_one]
  congr 1
  exact Nat.mod_eq_of_lt (by simpa using h)

/-- The address of row `e` of a length array at `x`. -/
theorem lenAddr_eq {x e : Nat} (hx : x + 4 * e < 2 ^ 64) (he : e < 2 ^ 32) :
    add64 (BitVec.ofNat 64 x) (mulWide .u (BitVec.ofNat 64 e) 4) =
      BitVec.ofNat 64 (x + 4 * e) := by
  apply BitVec.eq_of_toNat_eq
  simp only [add64, mulWide, r64, r32, truncBits, i32, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt]
  simp
  omega

/-- A `.nc` read of the four bytes at `addr` at one of the read-only sites. -/
@[expose]
def ReadsLaunchWord (e : Event) (addr : Nat) (bs : List (Option Byte)) : Prop :=
  e.kind = .nc {loc := ⟨.global, 0, addr⟩, size := 4} bs ∧ ncLoads.contains e.pc = true

/-- **A read-only word**: the bytes the read records are the launch content. -/
theorem rebuild_word {X : Execution} {i : EvId} {e : Event} {addr n : Nat}
    {bs : List (Option Byte)} (hX : Consistent L kernel Assumptions.all mem0 X)
    (hget : X.get i = some e) (hr : ReadsLaunchWord e addr bs)
    (hmem : ∀ k < 4, mem0 ⟨.global, 0, addr + k⟩ = some (some (word32Byte n k))) :
    rebuild 3 bs = .ok (b32 n) := by
  have hc := hX.asm Assumptions.ncReadOnly (by simp [Assumptions.all])
  rcases e with ⟨pc, kind⟩
  obtain ⟨he, hsite⟩ := hr
  change kind = _ at he
  subst kind
  obtain ⟨hlen, hbytes⟩ := hc i pc _ bs hget hsite
  have heq : bs = (b32 n).toBytes.map some := by
    apply List.ext_getElem?
    intro k
    by_cases hk : k < 4
    · have hv := hbytes k hk _ (hmem k hk)
      simp only [Execution.initialByte, Option.getD_some, Loc.at] at hv
      rw [hv]
      simp [Value.toBytes, b32, word32Byte, List.getElem?_range hk, Value.bytes]
    · have hb : bs.length = 4 := hlen
      rw [List.getElem?_eq_none (by omega)]
      symm
      apply List.getElem?_eq_none
      simpa [Value.toBytes, b32, Value.bytes] using Nat.le_of_not_gt hk
  rw [heq]
  exact V5.Core.rebuild_scalar (show 0 < 4 by decide) rfl

section
variable {X : Execution} {i : EvId} {e : Event} {x row : Nat} {bs : List (Option Byte)}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hX

/-- **The top-k length of a row.** -/
theorem rebuild_topk (hb : row < P.b) (hp : P.topkLenBase = some x) (hget : X.get i = some e)
    (hr : ReadsLaunchWord e (x + 4 * row) bs) : rebuild 3 bs = .ok (b32 (P.topkLen row)) := by
  have hm := hpre.paramTopkLen
  rw [hp] at hm
  obtain ⟨-, -, hmem⟩ := hm
  exact rebuild_word hX hget hr fun k hk => by
    obtain ⟨h, -⟩ := hmem row hb k hk
    simpa [Nat.add_assoc] using h

/-- **The extra top-k length of a row.** -/
theorem rebuild_extra (hb : row < P.b) (hp : P.extraTopkLenBase = some x)
    (hget : X.get i = some e) (hr : ReadsLaunchWord e (x + 4 * row) bs) :
    rebuild 3 bs = .ok (b32 (P.extraTopkLen row)) := by
  have hm := hpre.paramExtraTopkLen
  rw [hp] at hm
  obtain ⟨-, -, hmem⟩ := hm
  exact rebuild_word hX hget hr fun k hk => by
    obtain ⟨h, -⟩ := hmem row hb k hk
    simpa [Nat.add_assoc] using h

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # The bytes of a `.nc` read are inputs

`NcApart P l`: the global byte `l` lies neither in the output tensor nor in the LSE output (the
two buffers the kernel writes). `NcRead P m l` adds that `Pre` allocates it. The launch-word and
index reads of the kernel cover such bytes only: `Pre` places the arrays they read apart from the
two outputs. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- **The byte lies in neither output**: not in the output tensor, not in the LSE output. -/
@[expose]
def NcApart (P : Params) (l : Loc) : Prop :=
  ¬ (l.space = .global ∧ l.cta = 0 ∧ P.outBase ≤ l.addr ∧ l.addr < P.outBase + tensorBytes P) ∧
  ¬ (l.space = .global ∧ l.cta = 0 ∧ P.lseBase ≤ l.addr ∧ l.addr < P.lseBase + lseBytes P)

/-- **What a `.nc` read covers**: allocated bytes of the inputs. -/
structure NcRead (P : Params) (m : Mem0) (l : Loc) : Prop where
  /-- `Pre` allocates the byte. -/
  alloc : m l ≠ none
  /-- It is a global byte. -/
  space : l.space = .global
  /-- It is no byte of the outputs. -/
  apart : NcApart P l

/-- A byte of a range apart from both outputs is no output byte. -/
theorem ncApart_of {P : Params} {lo n a : Nat}
    (ho : Apart n (tensorBytes P) lo P.outBase) (hl : Apart n (lseBytes P) lo P.lseBase)
    (h1 : lo ≤ a) (h2 : a < lo + n) : NcApart P ⟨.global, 0, a⟩ := by
  unfold Apart at ho hl
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp only at h <;> omega

/-- The row `(y s_q + x) topk + j` lies below `b s_q topk`. -/
theorem row_lt {b sq tk x y j : Nat} (hx : x < sq) (hy : y < b) (hj : j < tk) :
    (y * sq + x) * tk + j < b * sq * tk := by
  have h1 : y * sq + x + 1 ≤ b * sq := by
    have : (y + 1) * sq ≤ b * sq := Nat.mul_le_mul_right _ hy
    nlinarith
  have h2 : (y * sq + x + 1) * tk ≤ b * sq * tk := Nat.mul_le_mul_right _ h1
  nlinarith

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # The bytes of a launch-word read are allocated inputs

A `.nc` read of four bytes at row `row` of a length array (or at head `h` of the sink) covers
bytes `Pre` allocates (`paramTopkLen`, `paramExtraTopkLen`, `paramSink`) and places apart from the
two outputs (`topkLenApartO`, `topkLenApartLse` and their extra and sink kin). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

/-- A byte of a four-byte global access at `addr` is `addr + k` for a `k < 4`. -/
theorem word_cover {a : Acc} {addr : Nat} {l : Loc} (hl : a.loc = ⟨.global, 0, addr⟩)
    (hs : a.size = 4) (hc : a.Covers l) : ∃ k < 4, l = ⟨.global, 0, addr + k⟩ := by
  obtain ⟨hsp, hcc, hlo, hhi⟩ := hc
  rw [hl] at hsp hcc hlo
  rw [hs] at hhi
  obtain ⟨sp, c, ad⟩ := l
  simp only at hsp hcc hlo hhi
  subst hsp hcc
  rw [hl] at hhi
  have hlo' : addr ≤ ad := hlo
  have hhi' : ad < addr + 4 := hhi
  exact ⟨ad - addr, by omega, by rw [show addr + (ad - addr) = ad by omega]⟩

/-- **A top-k length read's bytes are allocated.** -/
theorem len_alloc_topk (hp : Pre P L m) {x row : Nat} (hrow : row < P.b)
    (hx : P.topkLenBase = some x) {e : Event} {a : Acc} {bs : List (Option Byte)}
    (hk : e.kind = .nc a bs) (hr : ReadsLaunchWord e (x + 4 * row) bs) (l : Loc)
    (hc : a.Covers l) : NcRead P m l := by
  have hm := hp.paramTopkLen
  rw [hx] at hm
  obtain ⟨-, -, hmem⟩ := hm
  obtain ⟨hrd, -⟩ := hr
  rw [hk] at hrd
  have ha := (Kind.nc.inj hrd).1
  obtain ⟨k, hk4, rfl⟩ := word_cover (congrArg Acc.loc ha) (congrArg Acc.size ha) hc
  obtain ⟨h, -⟩ := hmem row hrow k hk4
  refine ⟨by rw [h]; simp, rfl, ?_⟩
  exact ncApart_of (hp.topkLenApartO x hx) (hp.topkLenApartLse x hx) (by omega) (by omega)

/-- **An extra top-k length read's bytes are allocated.** -/
theorem len_alloc_extra (hp : Pre P L m) {x row : Nat} (hrow : row < P.b)
    (hx : P.extraTopkLenBase = some x) {e : Event} {a : Acc} {bs : List (Option Byte)}
    (hk : e.kind = .nc a bs) (hr : ReadsLaunchWord e (x + 4 * row) bs) (l : Loc)
    (hc : a.Covers l) : NcRead P m l := by
  have hm := hp.paramExtraTopkLen
  rw [hx] at hm
  obtain ⟨-, -, hmem⟩ := hm
  obtain ⟨hrd, -⟩ := hr
  rw [hk] at hrd
  have ha := (Kind.nc.inj hrd).1
  obtain ⟨k, hk4, rfl⟩ := word_cover (congrArg Acc.loc ha) (congrArg Acc.size ha) hc
  obtain ⟨h, -⟩ := hmem row hrow k hk4
  refine ⟨by rw [h]; simp, rfl, ?_⟩
  exact ncApart_of (hp.extraTopkLenApartO x hx) (hp.extraTopkLenApartLse x hx) (by omega) (by omega)

/-- **A sink read's bytes are allocated.** -/
theorem sink_alloc (hp : Pre P L m) {x h : Nat} (hh : h < 64) (hx : P.sinkBase = some x)
    {e : Event} {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .nc a bs)
    (hr : ReadsLaunchWord e (x + 4 * h) bs) (l : Loc) (hc : a.Covers l) : NcRead P m l := by
  have hm := hp.paramSink
  rw [hx] at hm
  obtain ⟨-, -, hmem⟩ := hm
  obtain ⟨hrd, -⟩ := hr
  rw [hk] at hrd
  have ha := (Kind.nc.inj hrd).1
  obtain ⟨k, hk4, rfl⟩ := word_cover (congrArg Acc.loc ha) (congrArg Acc.size ha) hc
  obtain ⟨s, bits, -, -, hb, -⟩ := hmem h hh
  refine ⟨by rw [hb k hk4]; simp, rfl, ?_⟩
  exact ncApart_of (hp.sinkApartO x hx) (hp.sinkApartLse x hx) (by omega) (by omega)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # A length load reads its row's word

-- domain: consistent

A set length pointer is a parameter's address (`len_ptr`). A `.nc` load at one of the read-only
sites whose address register holds the row's address in the length array at `x`
(`x + 4 * ctaidY`, the code's `add64 (pw8 x) (mulWide .u (r2W L g) 4)`) fires the read of the row's
four bytes (`len_read`). With `rebuild_topk`/`rebuild_extra` (`Lib/LaunchReads.lean`), a role's
machine continues there with the launch's length word. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A length pointer whose word is not zero is set. -/
theorem len_ptr {b : Option Nat} (h : eqz64 (pw8 (b.getD 0)) = false) : ∃ x, b = some x := by
  rcases b with _ | x
  · exact absurd h (by decide)
  · exact ⟨x, rfl⟩

/-- **A length load reads its row's word.** -/
theorem len_read (hp : Pre P L m) {x : Nat} (hx : x + 4 * P.b ≤ 2 ^ 64) (hal : x % 4 = 0)
    {t : TState} {e : Event} {o : Option TState} {pc base dst : Nat} (hpc : t.pc = pc)
    (hs : t.sub = 0)
    (hreg : t.regs base = some (.bits 64 (add64 (pw8 x) (mulWide .u (r2W L g) 4))))
    (hnc : ncLoads.contains pc = true)
    (hf : Fires pc (loadTmpl Assumptions.all L g t .global true 32 [dst] base 0) e o) :
    ∃ bs, ReadsLaunchWord e (x + 4 * ctaidY L g) bs := by
  have hrow := (ctaid_lt hp g).2
  have hb := hp.bLt
  have hw : add64 (pw8 x) (mulWide .u (r2W L g) 4) =
      BitVec.ofNat 64 (x + 4 * ctaidY L g) := by
    rw [pw8_eq x (by omega)]
    exact lenAddr_eq (by omega) (by omega)
  rw [hw] at hreg
  have hA : Assumptions.all.any (·.ncLoads t.pc) = true := by
    have hm : pc ∈ ncLoads := by simpa using hnc
    rw [hpc]
    simp [Assumptions.all, Assumptions.ncReadOnly, Assumption.ncReadOnly, hm]
  rw [V5.Core.loadTmpl_global_nc hs hreg (by omega) (by decide) (by omega) hA] at hf
  obtain ⟨bs, -, rfl, -⟩ := hf
  exact ⟨bs, rfl, hnc⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

end

section

section
public section

/-! # The key of a warp and the warp collective instructions -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {L : Launch}

/-- The key of a thread's warp. -/
@[expose]
def warpKey (L : Launch) (g : Nat) : Nat × Nat := (g / L.block, g % L.block / 32)

/-- An election instruction (its mask is a register, so it has no immediate static part). -/
@[expose]
def electOp : Op → Bool
  | .warp w => decide (w.kind = .elect)
  | _ => false

/-- An instruction that is a warp collective of the code: a shuffle or a warp barrier with
immediate operands, or an election (whose static part is the full mask,
`startup_elect`, `mma_atElect`, `tma_atElect`, `Wg0.Ev`). -/
@[expose]
def CollIns (ins : Instr) : Prop := (VProgress.opShape ins.op).isSome = true ∨ electOp ins.op = true

theorem warpKey_eq {g h : Nat} (hs : SameWarp L g h) : warpKey L g = warpKey L h := by
  simp only [warpKey]; rw [hs.1.2.2, hs.2]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # The warp collectives of the code

Every shuffle, election and warp barrier of the decoded program is at one of the pcs of `collPcs`
and has an immediate static part or is an election. (The ballot count is `kernel_noBallot`; the mode
vote at pc 578 is no collective of the count.) -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

/-- An instruction that fires a warp collective of the count. -/
@[expose]
def collOp : Op → Bool
  | .warp w => match w.kind with
    | .shfl _ | .elect | .barWarp | .vote .ballot _ => true
    | _ => false
  | _ => false

/-- The pcs of the code's warp collectives: shuffles (startup 6, 9; warp 6's head 1843; the index
warp's 2464, 2467, 2553, 2556) and elections (startup 16, 31; warpgroup 0's epilogue 1350, 1507,
1664, 1822; the MMA warp's 1853; the TMA warp's 2165). -/
@[expose]
def collPcs : List Nat :=
  [6, 9, 16, 31, 1350, 1507, 1664, 1822, 1843, 1853, 2165, 2464, 2467, 2553, 2556]

/-- Decidable form of `CollIns`. -/
@[expose]
def collInsB (ins : Instr) : Bool := (VProgress.opShape ins.op).isSome || electOp ins.op

/-- The static part of the instruction at a pc: its immediate shuffle operands, or the full-mask
election's. -/
@[expose]
def pcShape (pc : Nat) : V5.Progress.CollShape :=
  ((kernel.code[pc]?).bind fun ins => VProgress.opShape ins.op).getD (.elect 4294967295)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # The warp-collective events of a trace are at the collective pcs

`coll_iff_pc`: an event of a consistent execution that is no undefined behaviour is a warp
collective exactly when its pc is one of `collPcs`. A warp instruction off `collPcs` is the mode
vote at pc 578, which fires no collective of the count; the instructions at `collPcs` are shuffles
and elections, whose templates fire a shuffle, an election or a fault. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5.Progress

noncomputable section

/-- A template of a shuffle, an election or a fault. -/
@[expose]
def CollOrUb : Tmpl → Prop
  | .shfl .. | .elect .. | .ub _ => True
  | _ => False

theorem warpTmpl_collOrUb {L : Launch} {g : Nat} {t : TState} {w : WarpInstr}
    (hk : (∃ m, w.kind = .shfl m) ∨ w.kind = .elect) : CollOrUb (warpTmpl L g t w) := by
  unfold warpTmpl
  split
  · simp only [shflTmpl]
    repeat' first | trivial | split
  · rename_i hk'; rcases hk with ⟨m, h⟩ | h <;> simp_all
  · rename_i hk'; rcases hk with ⟨m, h⟩ | h <;> simp_all
  · rename_i hk'; rcases hk with ⟨m, h⟩ | h <;> simp_all
  · rename_i hk'; rcases hk with ⟨m, h⟩ | h <;> simp_all
  · rename_i hk'; rcases hk with ⟨m, h⟩ | h <;> simp_all
  · simp only [electTmpl]
    repeat' first | trivial | split
  · rename_i hk'; rcases hk with ⟨m, h⟩ | h <;> simp_all
  · trivial

private def collClass : V5.EventClass → Bool
  | .shfl | .elect | .warpBar | .vote => true
  | _ => false

private theorem coll_class {c : V5.EventClass} {e : Event}
    (h : V5.EventInClass c e.kind) (hc : isWarpColl e = true) : collClass c = true := by
  obtain ⟨pc, kind⟩ := e
  cases kind <;> simp only [isWarpColl, Bool.false_eq_true] at hc
  all_goals cases c <;> first | rfl | cases h

/-- A shuffle or an election. -/
@[expose]
def shflOrElect : Op → Bool
  | .warp w => match w.kind with
    | .shfl _ | .elect => true
    | _ => false
  | _ => false

private theorem warp_ck : kernel.code.zipIdx.all (fun x =>
    !collClass (V5.opEventClass x.1.op) || decide (x.2 ∈ collPcs)) = true := by
  decide +kernel

private theorem shfl_ck : kernel.code.zipIdx.all (fun x =>
    !decide (x.2 ∈ collPcs) || shflOrElect x.1.op) = true := by
  decide +kernel

private theorem zip_mem {pc : Nat} {ins : Instr} (h : kernel.code[pc]? = some ins) :
    (ins, pc) ∈ kernel.code.zipIdx := by
  rw [List.mem_iff_getElem?]
  exact ⟨pc, by simp [List.getElem?_zipIdx, h]⟩

variable {L : Launch} {m : Mem0} {X : Execution} {i : EvId} {e : Event}

/-- **A warp-collective event is at a pc of `collPcs`.** -/
theorem coll_event_pc (hX : Consistent L kernel Assumptions.all m X) (he : X.get i = some e)
    (hc : isWarpColl e = true) : e.pc ∈ collPcs := by
  rcases get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, -, hi, hf⟩
  · obtain ⟨pc, k⟩ := e
    simp only at hf
    subst hf
    simp [isWarpColl] at hc
  · by_contra hn
    have h := List.all_eq_true.mp warp_ck _ (zip_mem hi)
    have hclass := coll_class (V5.fires_eventClass hf) hc
    simp [hn, hclass] at h

/-- **An event at a pc of `collPcs` that is no fault is a warp collective.** -/
theorem coll_of_pc (hX : Consistent L kernel Assumptions.all m X) (he : X.get i = some e)
    (hu : ∀ f, e.kind ≠ .ub f) (hp : e.pc ∈ collPcs) : isWarpColl e = true := by
  rcases get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, -, hi, hf⟩
  · exact absurd hf (hu f)
  · have h := List.all_eq_true.mp shfl_ck _ (zip_mem hi)
    simp only [hp, decide_true, Bool.not_true, Bool.false_or] at h
    obtain ⟨w, hw⟩ : ∃ w, ins.op = .warp w := by
      cases hop : ins.op <;> simp_all [shflOrElect]
    rw [hw] at h
    have hk : (∃ m, w.kind = .shfl m) ∨ w.kind = .elect := by
      cases hk : w.kind <;> simp_all [shflOrElect]
    have hT : CollOrUb (eventTmpl Assumptions.all L i.1 t ins.op) := by
      rw [hw]; exact warpTmpl_collOrUb hk
    cases hm : eventTmpl Assumptions.all L i.1 t ins.op <;> rw [hm] at hT hf <;>
      simp only [CollOrUb] at hT <;> simp only [Fires] at hf
    · obtain ⟨_, _, hE, -⟩ := hf; rw [hE]; rfl
    · obtain ⟨_, _, hE, -⟩ := hf; rw [hE]; rfl
    · rename_i f
      obtain ⟨hE, -⟩ := hf
      exact absurd (by rw [hE]) (hu f)

/-- **A warp-collective event is exactly one at a pc of `collPcs`.** -/
theorem coll_iff_pc (hX : Consistent L kernel Assumptions.all m X) (he : X.get i = some e)
    (hu : ∀ f, e.kind ≠ .ub f) : isWarpColl e = true ↔ e.pc ∈ collPcs :=
  ⟨coll_event_pc hX he, coll_of_pc hX he hu⟩

private theorem pcs_ck : collPcs.all (fun pc => match kernel.code[pc]? with
    | some ins => collInsB ins
    | none => false) = true := by
  decide +kernel

private theorem ins_ck : kernel.code.zipIdx.all (fun x =>
    !collInsB x.1 || decide (x.2 ∈ collPcs)) = true := by
  decide +kernel

/-- The instructions at the pcs of `collPcs` are `CollIns`. -/
theorem collPcs_ins {pc : Nat} (h : pc ∈ collPcs) :
    ∃ ins, kernel.code[pc]? = some ins ∧ CollIns ins := by
  have := List.all_eq_true.mp pcs_ck pc h
  cases hc : kernel.code[pc]? with
  | none => simp [hc] at this
  | some ins =>
    rw [hc] at this
    exact ⟨ins, rfl, by simpa [collInsB, CollIns] using this⟩

/-- A `CollIns` instruction is at a pc of `collPcs`. -/
theorem collIns_pc {pc : Nat} {ins : Instr} (h : kernel.code[pc]? = some ins) (hc : CollIns ins) :
    pc ∈ collPcs := by
  have := List.all_eq_true.mp ins_ck _ (zip_mem h)
  have hb : collInsB ins = true := by simpa [collInsB, CollIns] using hc
  simpa [hb] using this

private theorem ret_ck : kernel.code.zipIdx.all (fun x =>
    (match x.1.op with | .ret | .exit => decide (x.2 = 3611) | _ => true)) = true := by
  decide +kernel

/-- **An exit event is at the final `ret`, pc 3611.** -/
theorem exit_event_pc (hX : Consistent L kernel Assumptions.all m X) {pc : Nat}
    (he : X.get i = some ⟨pc, .exit⟩) : pc = 3611 := by
  rcases get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, -, hi, hf⟩
  · simp at hf
  · have h := List.all_eq_true.mp ret_ck _ (zip_mem hi)
    rcases PTX.V5.Domain.fires_exit_op hf rfl with hr | hr <;> simp_all

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # The warp collectives of a warp, in order

`collList w`: the pcs of the collectives warp `w` performs, in the order of its code, up to the
index warp's loops (warp 7 lists its straight-line prefix; its loops are `Index/Coll.lean`'s).
Warps 0 and 1 elect in warpgroup 0's four output chunks; warp 0 also in the startup. The number
of collectives a state at pc `pc` has made is `ncW w pc`, the list's entries below the pc. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof

/-- **The pcs of warp `w`'s warp collectives**, in order. -/
@[expose]
def collList (w : Nat) : List Nat :=
  if w = 0 then [6, 9, 16, 31, 1350, 1507, 1664, 1822]
  else if w = 1 then [6, 9, 1350, 1507, 1664, 1822]
  else if w = 4 then [6, 9, 1843, 1853]
  else if w = 5 then [6, 9, 1843, 2165]
  else if w = 6 ∨ w = 7 then [6, 9, 1843]
  else [6, 9]

/-- The collectives of warp `w` before pc `pc`. -/
@[expose]
def ncW (w pc : Nat) : Nat := ((collList w).filter (· < pc)).length

theorem collList_sorted (w : Nat) : (collList w).Pairwise (· < ·) := by
  unfold collList
  repeat' split
  all_goals decide

/-- **The entry of the list at the count of a pc is the pc exactly when the list has it.** -/
theorem getElem_ncW {l : List Nat} (hs : l.Pairwise (· < ·)) {pc : Nat} :
    l[(l.filter (· < pc)).length]? = some pc ↔ pc ∈ l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hs
    by_cases ha : a < pc
    · simp only [List.filter_cons, decide_eq_true ha, ite_true, List.length_cons,
        List.getElem?_cons_succ]
      rw [ih hs.2]
      constructor
      · exact List.mem_cons_of_mem a
      · intro h
        rcases List.mem_cons.mp h with h | h
        · omega
        · exact h
    · have hnil : t.filter (· < pc) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro c hc
        have := hs.1 c hc
        simp only [decide_eq_true_eq]
        omega
      simp only [List.filter_cons, decide_eq_true_eq, ha, ite_false, hnil, List.length_nil,
        List.getElem?_cons_zero, Option.some.injEq, List.mem_cons]
      constructor
      · exact fun h => .inl h.symm
      · rintro (h | h)
        · exact h.symm
        · have := hs.1 pc h
          omega

theorem getElem_ncW_coll (w pc : Nat) : (collList w)[ncW w pc]? = some pc ↔ pc ∈ collList w :=
  getElem_ncW (collList_sorted w)

theorem ncW_nine (w : Nat) : ncW w 9 = 1 := by
  unfold ncW collList
  repeat' split
  all_goals decide

/-- Warp 0 has made four collectives between the startup's elections and its output chunks. -/
theorem ncW_zero_mid {pc : Nat} (h1 : 31 < pc) (h2 : pc ≤ 1350) : ncW 0 pc = 4 := by
  unfold ncW collList
  simp only [ite_true]
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
  repeat' split
  all_goals simp_all
  all_goals omega

/-- The warps' counts at the barrier after the startup and at their warpgroup's first pc agree. -/
theorem ncW_entry : ∀ w < 12,
    ncW w 97 = ncW w (if w < 4 then 103 else if w < 8 then 1842 else 2606) := by
  decide

theorem ncW_ninetyseven (w : Nat) : ncW w 97 = if w = 0 then 4 else 2 := by
  unfold ncW collList
  repeat' split
  all_goals simp_all (config := {decide := true})

/-- Warpgroup 2's warps' lists are the startup's two shuffles. -/
theorem collList_dq {w : Nat} (h8 : 8 ≤ w) (h12 : w < 12) : collList w = [6, 9] := by
  unfold collList
  repeat' split
  all_goals first | rfl | omega

theorem ncW_dq {w pc : Nat} (h8 : 8 ≤ w) (h12 : w < 12) :
    ncW w pc = (if 6 < pc then 1 else 0) + (if 9 < pc then 1 else 0) := by
  unfold ncW
  rw [collList_dq h8 h12]
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
  repeat' split
  all_goals simp_all

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

end

end
