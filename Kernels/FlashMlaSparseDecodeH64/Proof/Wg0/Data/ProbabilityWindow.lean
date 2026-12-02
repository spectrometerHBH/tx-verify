-- SPDX-License-Identifier: Apache-2.0
module

import Lemmas.V5.Step.OutRun

public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Wg0
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.LocalRules
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.MaskWindow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard1
public import Tactics.KernelRfl
import Mathlib.Tactic.FinCases
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.ControlPath
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control.SuccPc
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.Wg0V5
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.Wg0SinkV5
public import Lemmas.V5.Core.Values
public import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Regs
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard0

section

-- domain: valid-rows
public section

/-! # The low score words of a block are half words

`halfB_lo`: in a valid block (`W0Ok`) each low score word is a `halfB` word (an `f32` or a 32-bit
pattern), so the peer packs (`extE`, `upperE`, `mergeE`) neither fault nor lose the word. A block in
progress agrees with a valid block on the words it read (`W0Early`), so the same holds there. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

theorem halfB_lo {sc : ℝ} {w : W0Words} (hw : W0Ok sc w) {c : Nat} (hc : c < 32) :
    halfB (w.lo.getD c (.pred false)) = true :=
  (halfB_iff _).mpr (hw.lo c hc)

/-- A low word a block in progress read is the valid block's. -/
theorem halfB_lo_early {sc : ℝ} {w w' : W0Words} (hw : W0Ok sc w')
    (h : w.lo = [] ∨ w.lo = w'.lo) {c : Nat} (hc : c < 32) (hne : w.lo ≠ []) :
    halfB (w.lo.getD c (.pred false)) = true := by
  rcases h with h | h
  · exact absurd h hne
  · rw [h]; exact halfB_lo hw hc

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # The reads of one block of warpgroup 0's loop

The values the block loop reads, as the events deliver them ("reads as"): the two halves of the
score words (Tensor Memory loads into `loRegs` = `%r2428`–`%r2459` and `hiRegs` =
`%r2460`–`%r2491`), the valid-mask word, the peer elements (the two elements of peer load `k`,
`pw k`), the peer's row maximum, the rescale vote's result (`vt`) and the words of the current
rescale chunk; and the statistics the block starts from: the running maximum `m` (`%r2492`), the
running sum `l` (`%r2497`) and the true running maximum `mx` (`%r2427`); and the sink word `sk`
(`%r2422`: `-inf` unless the sink's load, pc 156, set it); and the epilogue's read of the
peer lane's row sum (`pe`, `%r1270`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX

/-- The reads of one block. -/
structure Blk where
  lo : List Value := []
  hi : List Value := []
  mw : Value := .pred false
  pw : Nat → Value × Value := fun _ => (.pred false, .pred false)
  pm : Value := .pred false
  vt : Bool := false
  o : List Value := []
  m : Value := .pred false
  l : Value := .pred false
  mx : Value := .pred false
  sk : Value := .bits 32 (BitVec.ofNat 64 4286578688)
  pe : Value := .pred false

/-- The registers of the words of rescale chunk `c` (64 from `%r741`; chunks 129 apart). -/
@[expose]
def oRegs (c : Nat) : List Nat := List.range' (1199 + 129 * c) 64

/-- The registers of the low and the high half of the score words. -/
@[expose]
def loRegs : List Nat := List.range' 2886 32
@[expose]
def hiRegs : List Nat := List.range' 2918 32

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # The valid-mask chain against the mask word

`w0m_col i`: on a mask word `n` (a 32-bit word, "reads as"), the register the chain writes for
column `i` (`Gen.mask_v304`, ...) holds the high-half score word of the column if bit `i` of `n`
is set and the pattern of negative infinity otherwise. The registers of the chain's source
values first: the shifted words, the halfwords and the sign bytes of `n`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

set_option linter.unusedSimpArgs false

section Vals

variable (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
  (h : V 1002 = .bits 32 (BitVec.ofNat 64 n))
include hn h

theorem w0m_v292 : mask_v292 V = .bits 32 (BitVec.ofNat 64 (n / 2 ^ 8)) := by
  rw [mask_v292, h]
  exact congrArg (okVal (.bits 32 0))
    (w0m_shr (dd := 1003) (a := 1002) (k := 8) (kn := 8) rfl hn (by norm_num))

theorem w0m_v296 : mask_v296 V = .bits 32 (BitVec.ofNat 64 (n / 2 ^ 16)) := by
  rw [mask_v296, h]
  exact congrArg (okVal (.bits 32 0))
    (w0m_shr (dd := 1005) (a := 1002) (k := 16) (kn := 16) rfl hn (by norm_num))

theorem w0m_v300 : mask_v300 V = .bits 32 (BitVec.ofNat 64 (n / 2 ^ 24)) := by
  rw [mask_v300, h]
  exact congrArg (okVal (.bits 32 0))
    (w0m_shr (dd := 1007) (a := 1002) (k := 24) (kn := 24) rfl hn (by norm_num))

omit hn in
theorem w0m_v291 : mask_v291 V = .bits 16 (BitVec.ofNat 64 (n / 2 ^ 0 % 65536)) := by
  rw [mask_v291, show mask_op291 = w0mCvtU16 156 1002 from rfl, h, w0m_cvt_u16]
  simp [w0m_okVal]

theorem w0m_v295 : mask_v295 V = .bits 16 (BitVec.ofNat 64 (n / 2 ^ 8 % 65536)) := by
  rw [mask_v295, show mask_op295 = w0mCvtU16 158 1003 from rfl, w0m_v292 V n hn h,
    w0m_cvt_u16]
  rfl

theorem w0m_v301 : mask_v301 V = .bits 16 (BitVec.ofNat 64 (n / 2 ^ 24 % 65536)) := by
  rw [mask_v301, show mask_op301 = w0mCvtU16 161 1007 from rfl, w0m_v300 V n hn h,
    w0m_cvt_u16]
  rfl

theorem w0m_v299 : mask_v299 V = .bits 16 (BitVec.ofNat 64 (n / 2 ^ 16 % 65536)) := by
  simp [mask_v299, sinkW, okVal, lk, h, splitValue, Value.bytes, pure, Except.pure]
  rw [Nat.mod_eq_of_lt (by omega : n < 18446744073709551616)]
  apply BitVec.eq_of_toNat_eq
  simp [truncBits]

omit hn in
theorem w0m_v290 : mask_v290 V = .bits 16 (BitVec.ofNat 64 (w0mSx (n / 2 ^ 0 % 256))) := by
  rw [mask_v290, show mask_op290 = w0mCvtS8 155 1002 from rfl, h, w0m_cvt_s8]
  simp [w0m_okVal]

theorem w0m_v293 : mask_v293 V = .bits 32 (BitVec.ofNat 64 (if n / 2 ^ 8 % 256 < 128
    then n / 2 ^ 8 % 256 else n / 2 ^ 8 % 256 + 4294967040)) := by
  rw [mask_v293]
  show okVal _ (bfeW .s 32 (.reg 1002) (.imm ((8 : Nat) : Int)) (.imm 8)
    (lk [1002] [V 1002])) = _
  rw [h, w0m_bfe hn (by norm_num)]; rfl

theorem w0m_v297 : mask_v297 V = .bits 32 (BitVec.ofNat 64 (if n / 2 ^ 16 % 256 < 128
    then n / 2 ^ 16 % 256 else n / 2 ^ 16 % 256 + 4294967040)) := by
  rw [mask_v297]
  show okVal _ (bfeW .s 32 (.reg 1002) (.imm ((16 : Nat) : Int)) (.imm 8)
    (lk [1002] [V 1002])) = _
  rw [h, w0m_bfe hn (by norm_num)]; rfl

theorem w0m_v294 : mask_v294 V = .bits 16 (BitVec.ofNat 64 (w0mSx (n / 2 ^ 8 % 256))) := by
  rw [mask_v294, show mask_op294 = w0mCvtS8 157 1004 from rfl, w0m_v293 V n hn h, w0m_cvt_s8]
  simp only [w0m_okVal]
  congr 3
  split_ifs <;> omega

theorem w0m_v298 : mask_v298 V = .bits 16 (BitVec.ofNat 64 (w0mSx (n / 2 ^ 16 % 256))) := by
  rw [mask_v298, show mask_op298 = w0mCvtS8 159 1006 from rfl, w0m_v297 V n hn h, w0m_cvt_s8]
  simp only [w0m_okVal]
  congr 3
  split_ifs <;> omega

end Vals


theorem w0m_col0 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2918).bytes = 4) :
    mask_v304 V = if n.testBit 0 = true then V 2918 else w0NegInf :=
  w0m_colA hn (by simpa using h) (by decide) hv

theorem w0m_col1 (V : Nat → Value) (n : Nat) (_hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2919).bytes = 4) :
    mask_v307 V = if n.testBit 1 = true then V 2919 else w0NegInf :=
  w0m_colB (b := 1) (by norm_num) (by norm_num) (w0m_v291 V n h) (by decide) hv

theorem w0m_col2 (V : Nat → Value) (n : Nat) (_hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2920).bytes = 4) :
    mask_v310 V = if n.testBit 2 = true then V 2920 else w0NegInf :=
  w0m_colB (b := 2) (by norm_num) (by norm_num) (w0m_v291 V n h) (by decide) hv

theorem w0m_col3 (V : Nat → Value) (n : Nat) (_hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2921).bytes = 4) :
    mask_v313 V = if n.testBit 3 = true then V 2921 else w0NegInf :=
  w0m_colB (b := 3) (by norm_num) (by norm_num) (w0m_v291 V n h) (by decide) hv

theorem w0m_col4 (V : Nat → Value) (n : Nat) (_hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2922).bytes = 4) :
    mask_v316 V = if n.testBit 4 = true then V 2922 else w0NegInf :=
  w0m_colB (b := 4) (by norm_num) (by norm_num) (w0m_v291 V n h) (by decide) hv

theorem w0m_col5 (V : Nat → Value) (n : Nat) (_hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2923).bytes = 4) :
    mask_v319 V = if n.testBit 5 = true then V 2923 else w0NegInf :=
  w0m_colB (b := 5) (by norm_num) (by norm_num) (w0m_v291 V n h) (by decide) hv

theorem w0m_col6 (V : Nat → Value) (n : Nat) (_hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2924).bytes = 4) :
    mask_v322 V = if n.testBit 6 = true then V 2924 else w0NegInf :=
  w0m_colB (b := 6) (by norm_num) (by norm_num) (w0m_v291 V n h) (by decide) hv

theorem w0m_col7 (V : Nat → Value) (n : Nat) (_hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2925).bytes = 4) :
    mask_v324 V = if n.testBit 7 = true then V 2925 else w0NegInf :=
  w0m_colC (w0m_v290 V n h) (by decide) hv

theorem w0m_col8 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2926).bytes = 4) :
    mask_v327 V = if n.testBit 8 = true then V 2926 else w0NegInf :=
  w0m_colA hn (w0m_v292 V n hn h) (by decide) hv

theorem w0m_col9 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2927).bytes = 4) :
    mask_v330 V = if n.testBit 9 = true then V 2927 else w0NegInf :=
  w0m_colB (b := 1) (by norm_num) (by norm_num) (w0m_v295 V n hn h) (by decide) hv

theorem w0m_col10 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2928).bytes = 4) :
    mask_v333 V = if n.testBit 10 = true then V 2928 else w0NegInf :=
  w0m_colB (b := 2) (by norm_num) (by norm_num) (w0m_v295 V n hn h) (by decide) hv

theorem w0m_col11 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2929).bytes = 4) :
    mask_v336 V = if n.testBit 11 = true then V 2929 else w0NegInf :=
  w0m_colB (b := 3) (by norm_num) (by norm_num) (w0m_v295 V n hn h) (by decide) hv

theorem w0m_col12 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2930).bytes = 4) :
    mask_v339 V = if n.testBit 12 = true then V 2930 else w0NegInf :=
  w0m_colB (b := 4) (by norm_num) (by norm_num) (w0m_v295 V n hn h) (by decide) hv

theorem w0m_col13 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2931).bytes = 4) :
    mask_v342 V = if n.testBit 13 = true then V 2931 else w0NegInf :=
  w0m_colB (b := 5) (by norm_num) (by norm_num) (w0m_v295 V n hn h) (by decide) hv

theorem w0m_col14 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2932).bytes = 4) :
    mask_v345 V = if n.testBit 14 = true then V 2932 else w0NegInf :=
  w0m_colB (b := 6) (by norm_num) (by norm_num) (w0m_v295 V n hn h) (by decide) hv

theorem w0m_col15 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2933).bytes = 4) :
    mask_v347 V = if n.testBit 15 = true then V 2933 else w0NegInf :=
  w0m_colC (w0m_v294 V n hn h) (by decide) hv

theorem w0m_col16 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2934).bytes = 4) :
    mask_v350 V = if n.testBit 16 = true then V 2934 else w0NegInf :=
  w0m_colA hn (w0m_v296 V n hn h) (by decide) hv

theorem w0m_col17 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2935).bytes = 4) :
    mask_v353 V = if n.testBit 17 = true then V 2935 else w0NegInf :=
  w0m_colB (b := 1) (by norm_num) (by norm_num) (w0m_v299 V n hn h) (by decide) hv

theorem w0m_col18 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2936).bytes = 4) :
    mask_v356 V = if n.testBit 18 = true then V 2936 else w0NegInf :=
  w0m_colB (b := 2) (by norm_num) (by norm_num) (w0m_v299 V n hn h) (by decide) hv

theorem w0m_col19 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2937).bytes = 4) :
    mask_v359 V = if n.testBit 19 = true then V 2937 else w0NegInf :=
  w0m_colB (b := 3) (by norm_num) (by norm_num) (w0m_v299 V n hn h) (by decide) hv

theorem w0m_col20 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2938).bytes = 4) :
    mask_v362 V = if n.testBit 20 = true then V 2938 else w0NegInf :=
  w0m_colB (b := 4) (by norm_num) (by norm_num) (w0m_v299 V n hn h) (by decide) hv

theorem w0m_col21 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2939).bytes = 4) :
    mask_v365 V = if n.testBit 21 = true then V 2939 else w0NegInf :=
  w0m_colB (b := 5) (by norm_num) (by norm_num) (w0m_v299 V n hn h) (by decide) hv

theorem w0m_col22 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2940).bytes = 4) :
    mask_v368 V = if n.testBit 22 = true then V 2940 else w0NegInf :=
  w0m_colB (b := 6) (by norm_num) (by norm_num) (w0m_v299 V n hn h) (by decide) hv

theorem w0m_col23 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2941).bytes = 4) :
    mask_v370 V = if n.testBit 23 = true then V 2941 else w0NegInf :=
  w0m_colC (w0m_v298 V n hn h) (by decide) hv

theorem w0m_col24 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2942).bytes = 4) :
    mask_v373 V = if n.testBit 24 = true then V 2942 else w0NegInf :=
  w0m_colA hn (w0m_v300 V n hn h) (by decide) hv

theorem w0m_col25 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2943).bytes = 4) :
    mask_v376 V = if n.testBit 25 = true then V 2943 else w0NegInf :=
  w0m_colB (b := 1) (by norm_num) (by norm_num) (w0m_v301 V n hn h) (by decide) hv

theorem w0m_col26 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2944).bytes = 4) :
    mask_v379 V = if n.testBit 26 = true then V 2944 else w0NegInf :=
  w0m_colB (b := 2) (by norm_num) (by norm_num) (w0m_v301 V n hn h) (by decide) hv

theorem w0m_col27 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2945).bytes = 4) :
    mask_v382 V = if n.testBit 27 = true then V 2945 else w0NegInf :=
  w0m_colB (b := 3) (by norm_num) (by norm_num) (w0m_v301 V n hn h) (by decide) hv

theorem w0m_col28 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2946).bytes = 4) :
    mask_v385 V = if n.testBit 28 = true then V 2946 else w0NegInf :=
  w0m_colB (b := 4) (by norm_num) (by norm_num) (w0m_v301 V n hn h) (by decide) hv

theorem w0m_col29 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2947).bytes = 4) :
    mask_v388 V = if n.testBit 29 = true then V 2947 else w0NegInf :=
  w0m_colB (b := 5) (by norm_num) (by norm_num) (w0m_v301 V n hn h) (by decide) hv

theorem w0m_col30 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2948).bytes = 4) :
    mask_v391 V = if n.testBit 30 = true then V 2948 else w0NegInf :=
  w0m_colB (b := 6) (by norm_num) (by norm_num) (w0m_v301 V n hn h) (by decide) hv

theorem w0m_col31 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : (V 2949).bytes = 4) :
    mask_v393 V = if n.testBit 31 = true then V 2949 else w0NegInf :=
  w0m_colD hn h (by decide) hv

/-- The register of column `i` in the mask chain's facts. -/
@[expose]
def w0mReg (i : Nat) : Nat := 1009 + i + i / 8

/-- **The mask chain's facts** (`Gen.mask_facts4`): column `i`'s register holds the high-half word
if bit `i` of the mask word is set, else negative infinity. -/
theorem w0m_facts4 (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n)) (hv : ∀ i < 32, (V (2918 + i)).bytes = 4)
    (i : Nat) (hi : i < 32) :
    lookupD (mask_facts4 V) (w0mReg i) =
      if n.testBit i = true then V (2918 + i) else w0NegInf := by
  match i, hi with
  | 0, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col0 V n hn h (hv 0 (by norm_num))
  | 1, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col1 V n hn h (hv 1 (by norm_num))
  | 2, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col2 V n hn h (hv 2 (by norm_num))
  | 3, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col3 V n hn h (hv 3 (by norm_num))
  | 4, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col4 V n hn h (hv 4 (by norm_num))
  | 5, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col5 V n hn h (hv 5 (by norm_num))
  | 6, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col6 V n hn h (hv 6 (by norm_num))
  | 7, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col7 V n hn h (hv 7 (by norm_num))
  | 8, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col8 V n hn h (hv 8 (by norm_num))
  | 9, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col9 V n hn h (hv 9 (by norm_num))
  | 10, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col10 V n hn h (hv 10 (by norm_num))
  | 11, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col11 V n hn h (hv 11 (by norm_num))
  | 12, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col12 V n hn h (hv 12 (by norm_num))
  | 13, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col13 V n hn h (hv 13 (by norm_num))
  | 14, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col14 V n hn h (hv 14 (by norm_num))
  | 15, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col15 V n hn h (hv 15 (by norm_num))
  | 16, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col16 V n hn h (hv 16 (by norm_num))
  | 17, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col17 V n hn h (hv 17 (by norm_num))
  | 18, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col18 V n hn h (hv 18 (by norm_num))
  | 19, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col19 V n hn h (hv 19 (by norm_num))
  | 20, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col20 V n hn h (hv 20 (by norm_num))
  | 21, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col21 V n hn h (hv 21 (by norm_num))
  | 22, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col22 V n hn h (hv 22 (by norm_num))
  | 23, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col23 V n hn h (hv 23 (by norm_num))
  | 24, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col24 V n hn h (hv 24 (by norm_num))
  | 25, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col25 V n hn h (hv 25 (by norm_num))
  | 26, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col26 V n hn h (hv 26 (by norm_num))
  | 27, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col27 V n hn h (hv 27 (by norm_num))
  | 28, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col28 V n hn h (hv 28 (by norm_num))
  | 29, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col29 V n hn h (hv 29 (by norm_num))
  | 30, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col30 V n hn h (hv 30 (by norm_num))
  | 31, _ =>
    simpa [mask_facts4, lookupD, w0mReg, List.lookup] using
      w0m_col31 V n hn h (hv 31 (by norm_num))
  | _ + 32, hi => exact absurd hi (by omega)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # Values that read as an extended real

`Rd v x`: the value `v` is a clean four-byte word that reads as the extended real `x`, a real or
`-inf` ("reads as", valid rows). The numeric stages of the block (peer sums, row maximum, vote,
exponentials) are stated with it: the value of a register of a run is `Rd` of the extended real
the reference computes. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption

noncomputable section

theorem rd_erealValue {x : EReal} (h : ScoreLane x) : Rd (erealValue .f32 x) x := by
  have hne : x ≠ ⊤ := by
    rcases h with ⟨r, rfl⟩ | rfl
    · exact EReal.coe_ne_top r
    · exact bot_ne_top
  have hh := scoreWord_written h
  refine ⟨?_, readEReal_erealValue hne, h⟩
  exact scoreWord_clean hh

theorem rd_negInf : Rd negInf32 ⊥ :=
  ⟨V5.Core.clean_negInf, V5.Core.readEReal_negInf, .inr rfl⟩

theorem erealValue_f32 (r : ℝ) : erealValue .f32 (r : EReal) = .float .f32 r :=
  V5.Step.erealValue_coe r

theorem rd_float (r : ℝ) : Rd (.float .f32 r) (r : EReal) := by
  rw [← erealValue_f32 r]; exact rd_erealValue (.inl ⟨r, rfl⟩)

theorem rd_of_valFloat {v : Value} {r : ℝ} (hc : Clean v) (h : valFloat .f32 v = .ok r) :
    Rd v (r : EReal) := ⟨hc, V5.Step.readEReal_of_valFloat h, .inl ⟨r, rfl⟩⟩

/-- A pair of two words that read as `x` and `y`. -/
theorem pairRead_pair {a b : Value} {x y : EReal} (ha : Rd a x) (hb : Rd b y) :
    pairRead (.pair a b) = some (.ok (x, y)) :=
  pairRead_of_reads (by simpa [splitValue] using rd_read ha)
    (by simpa [splitValue] using rd_read hb)

/-- The join of two clean words reads as the pair. -/
theorem pairRead_join {a b : Value} {x y : EReal} (ha : Rd a x) (hb : Rd b y) :
    pairRead (joinValue a b) = some (.ok (x, y)) :=
  pairRead_of_reads (by rw [split_join_clean ha.1 hb.1]; exact rd_read ha)
    (by rw [split_join_clean ha.1 hb.1]; exact rd_read hb)

theorem split_pair_fst (a b : Value) : (splitValue 64 (.pair a b)).1 = a := rfl
theorem split_pair_snd (a b : Value) : (splitValue 64 (.pair a b)).2 = b := rfl

/-- The sum of a lane and a real is a lane (`⊥` stays `⊥`). -/
theorem lane_add_coe {x : EReal} (h : ScoreLane x) (y : ℝ) :
    ScoreLane (x + (y : EReal)) ∧ addEReal x (y : EReal) = some (x + (y : EReal)) := by
  rcases h with ⟨r, rfl⟩ | rfl
  · refine ⟨.inl ⟨r + y, by push_cast; rfl⟩, ?_⟩
    rw [V5.Step.addEReal_coe]; rfl
  · refine ⟨.inr (by simp), ?_⟩
    unfold addEReal
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by simp))]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # Lemmas of the strict conditions of the generated runs

The conditions `Gen.X_cond` of the value windows (each item's outcome is no fault) are proved in
the mask and probability windows using the numeric chain’s value equalities. The lemmas use
non-sentinel values (`cond_of_okVal`) and move widths (`pair_bytes`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption

noncomputable section

/-- An outcome whose value is not the sentinel is no fault. -/
theorem cond_of_okVal {d v : Value} {E : Exec Value} (h : okVal d E = v) (hne : v ≠ d) :
    ∃ x, E = .ok x := by
  cases E with
  | ok x => exact ⟨x, rfl⟩
  | error f => exact absurd h.symm (by simpa [okVal] using hne)

theorem erealValue_bytes (x : EReal) : (erealValue .f32 x).bytes = 4 := by
  unfold erealValue
  split_ifs <;> rfl

/-- The widths of a pair of two four-byte values and of its halves. -/
theorem pair_bytes {a b : Value} (ha : a.bytes = 4) (hb : b.bytes = 4) :
    (Value.pair a b).bytes = 8 ∧ (splitValue 64 (.pair a b)).1.bytes = 4 ∧
      (splitValue 64 (.pair a b)).2.bytes = 4 :=
  ⟨by simp [Value.bytes, ha, hb], ha, hb⟩

theorem fl_bytes {T : Value} {x : ℝ} (h : T = .float .f32 x) : T.bytes = 4 := by
  subst h; rfl

/-- The widths of a value that is a pair of two four-byte values, and of its halves. -/
theorem upk_cond {T a b : Value} (h : T = .pair a b) (ha : a.bytes = 4) (hb : b.bytes = 4) :
    T.bytes = 8 ∧ (splitValue 64 T).1.bytes = 4 ∧ (splitValue 64 T).2.bytes = 4 := by
  subst h; exact pair_bytes ha hb

/-- `cvt.rn.bf16x2.f32` of two finite words is no fault. -/
theorem bf_cond {a b : Value} {x y : ℝ} (ha : a = .float .f32 x) (hb : b = .float .f32 y) :
    ∃ v, Wg0.bfE [a, b] = .ok v := by
  subst ha hb
  exact ⟨Assumptions.bf16Pair y x, by simp [Wg0.bfE, valFloat, pure, Except.pure, Except.toOption]⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # A block's loads before the row-maximum exchange are final

Events of a block at the pcs 566 to 578 (the row-maximum exchange, its barriers, the vote) add
to the block's events but change none of the words its loads before the exchange read: the
tensor loads, the mask word and the peer pairs (`w0Words_ext`). The block in progress after such
events is the block before them with the events appended (`w0Fin_ext`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

theorem w0Last_ext {α : Type} (f : Event → Option α) (pcs : List Nat) (seg ex : List Event)
    (h : ∀ e ∈ ex, e.pc ∉ pcs) : w0Last f pcs (seg ++ ex) = w0Last f pcs seg := by
  unfold w0Last
  rw [List.filterMap_append]
  have : ex.filterMap (fun e => if e.pc ∈ pcs then f e else none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro e he
    simp [h e he]
  rw [this, List.append_nil]

theorem w0Peer_ext (seg ex : List Event) (h : ∀ e ∈ ex, 566 ≤ e.pc) {k : Nat} (hk : k < 8) :
    w0Peer (seg ++ ex) k = w0Peer seg k := by
  have hf : ex.filter (fun e => e.pc = 477 + 5 * k && (w0RdVal e).isSome) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    have := h e he
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro h'
    omega
  unfold w0Peer
  rw [List.filter_append, hf, List.append_nil]

/-- **The words of the loads before the exchange** of a block do not change by appending events
at the pcs 566 and above. -/
theorem w0Words_ext (seg ex : List Event) (h : ∀ e ∈ ex, 566 ≤ e.pc) :
    (w0Words (seg ++ ex)).lo = (w0Words seg).lo ∧ (w0Words (seg ++ ex)).hi = (w0Words seg).hi ∧
      (w0Words (seg ++ ex)).mw = (w0Words seg).mw ∧
      ∀ j, (w0Words (seg ++ ex)).pw j = (w0Words seg).pw j := by
  refine ⟨?_, ?_, ?_, fun j => ?_⟩
  · simp only [w0Words]
    rw [w0Last_ext _ _ _ _ (fun e he => by have := h e he; simp; omega)]
  · simp only [w0Words]
    rw [w0Last_ext _ _ _ _ (fun e he => by have := h e he; simp; omega)]
  · simp only [w0Words]
    rw [w0Last_ext _ _ _ _ (fun e he => by have := h e he; simp; omega)]
  · simp only [w0Words]
    by_cases hj : j < 8
    · simp only [hj, ↓reduceIte]
      exact w0Peer_ext seg ex h hj
    · simp [hj]

/-- **The block in progress after events** at pcs other than the arrivals at pcs 200 and 1122 is
the block before them with the events appended; the finished blocks are the same. -/
theorem w0Fin_ext (l ex : List Event) (h : ∀ e ∈ ex, e.pc ≠ w0ArrSPc ∧ e.pc ≠ w0ArrLPc) :
    w0Fin (l ++ ex) = ((w0Fin l).1, (w0Fin l).2 ++ ex) := by
  induction ex using List.reverseRecOn with
  | nil => simp
  | append_singleton ex e ih =>
    have h1 := h e (by simp)
    rw [← List.append_assoc, w0Fin_snoc, ih (fun e' he' => h e' (by simp [he']))]
    simp [h1.1, h1.2]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

open PTX PTX.Proof PTX.V5.Cert

noncomputable section

namespace RowMax

abbrev pairTemp (j : Nat) : Nat := 1044 + 4 * j

@[expose]
def low (V : Nat → Value) (j : Nat) : Value := (splitValue 64 (V (PeerSum.out j))).1

@[expose]
def high (V : Nat → Value) (j : Nat) : Value := (splitValue 64 (V (PeerSum.out j))).2

@[expose]
def maxItem (d : Nat) (src : List Opnd) : WindowStep :=
  .fn (fOp maxFI d src) d (regsOf src) (fF maxFL src)

@[expose]
def loadPair (j : Nat) : WindowStep :=
  .base (.unpack (pairTemp j) (pairTemp j + 1) (PeerSum.out j))

@[expose]
def maxLow (j : Nat) : WindowStep :=
  let r := pairTemp j
  if j % 8 = 0 then maxItem (r + 2) [.reg r, .f32imm 4286578688]
  else maxItem (r + 2) [.reg (r - 1), .reg r]

@[expose]
def maxHigh (j : Nat) : WindowStep :=
  let r := pairTemp j
  maxItem (r + 3) [.reg (r + 2), .reg (r + 1)]

@[expose]
def pairs (j : Nat) : Nat → List WindowStep
  | 0 => []
  | n + 1 => loadPair j :: maxLow j :: maxHigh j :: pairs (j + 1) n

/-- The two intermediate maxima of each pair. Both halves of the row start at negative infinity. -/
@[expose]
def foldPairs (V : Nat → Value) (first : Nat) : Nat → Value × Value
  | 0 => (.bits 32 4286578688, .bits 32 4286578688)
  | n + 1 =>
    let j := first + n
    let r := pairTemp j
    let lo := if j % 8 = 0 then fF maxFL [.reg r, .f32imm 4286578688] [low V j]
      else fF maxFL [.reg (r - 1), .reg r] [(foldPairs V first n).2, low V j]
    let a := okVal (.bits 32 0) lo
    let b := fF maxFL [.reg (r + 2), .reg (r + 1)] [a, high V j]
    (a, okVal (.bits 32 0) b)

private theorem active {pc : Nat} (h0 : 516 ≤ pc) (h1 : pc < 566) :
    w0Pc pc = true := by
  simp [w0Pc, paramAdds]
  omega

variable {L : Launch} {g : Nat}

private theorem lowRule (j pc : Nat) (hpc : w0Pc pc = true) :
    ∀ t : TState, t.pc = pc → (maxLow j).Rule Assumptions.all L g t := by
  unfold maxLow
  split
  · exact rule_maxF pc hpc rfl
  · exact rule_maxF pc hpc rfl

private theorem pairRules (j n pc : Nat) (hlo : 516 ≤ pc) (hhi : pc + 3 * n ≤ 566) :
    WindowRules Assumptions.all L g pc (pairs j n) := by
  induction n generalizing j pc with
  | zero => exact trivial
  | succ n ih =>
    simp only [pairs, WindowRules]
    exact ⟨⟨w0SegFree _, rule_move _ (active (by omega) (by omega))⟩,
      ⟨w0SegFree _, lowRule _ _ (active (by omega) (by omega))⟩,
      ⟨w0SegFree _, rule_maxF _ (active (by omega) (by omega)) rfl⟩,
      ih (j + 1) (pc + 1 + 1 + 1) (by omega) (by omega)⟩

private theorem rulesAppend {a b : List WindowStep} {pc : Nat}
    (ha : WindowRules Assumptions.all L g pc a)
    (hb : WindowRules Assumptions.all L g (pc + a.length) b) :
    WindowRules Assumptions.all L g pc (a ++ b) := by
  induction a generalizing pc with
  | nil => exact hb
  | cons i a ih =>
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm 1] using hb)⟩

@[expose]
def tailItems : List WindowStep :=
  [maxItem 1108 [.reg 1075, .reg 1107],
    .fn (fOp (mulI true) 1109 [.reg 1108, .reg 467]) 1109 [1108, 467]
      (fF (mulL true) [.reg 1108, .reg 467])]

theorem firstRules :
    WindowRules Assumptions.all L g 516 (pairs 0 10 ++ [loadPair 10, maxLow 10]) :=
  rulesAppend (pairRules 0 10 516 (by decide) (by decide)) ⟨
    ⟨w0SegFree 546, rule_move 546 rfl⟩, ⟨w0SegFree 547, lowRule 10 547 rfl⟩, trivial⟩

theorem secondRules :
    WindowRules Assumptions.all L g 548 (maxHigh 10 :: (pairs 11 5 ++ tailItems)) :=
  ⟨⟨w0SegFree 548, rule_maxF 548 rfl rfl⟩,
    rulesAppend (pairRules 11 5 549 (by decide) (by decide))
      ⟨⟨w0SegFree 564, rule_maxF 564 rfl rfl⟩,
        ⟨w0SegFree 565, rule_mulF 565 rfl rfl⟩, trivial⟩⟩

end RowMax

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

open PTX PTX.Proof PTX.V5.Cert

noncomputable section

@[expose]
def rmax_v564 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (fF maxFL [.reg 1075, .reg 1107]
    [(RowMax.foldPairs V 0 8).2, (RowMax.foldPairs V 8 8).2])
@[expose]
def rmax_v565 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (fF (mulL true) [.reg 1108, .reg 467] [rmax_v564 V, V 467])

/-- The facts at pc 516. -/
@[expose]
def rmax_facts0 (V : Nat → Value) : List (Nat × Value) :=
  factsFrom (467 :: (List.range 16).map PeerSum.out) V

/-- The facts at pc 548. -/
@[expose]
def rmax_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (467, V 467),
  (1075, (RowMax.foldPairs V 0 8).2),
  (1085, RowMax.high V 10),
  (1086, (RowMax.foldPairs V 8 3).1),
  (3288, V 3288),
  (3292, V 3292),
  (3296, V 3296),
  (3300, V 3300),
  (3304, V 3304)
]

/-- The facts at pc 566. -/
@[expose]
def rmax_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (1109, rmax_v565 V)
]

@[expose]
def rmax_items0 : List WindowStep := RowMax.pairs 0 10 ++ [RowMax.loadPair 10, RowMax.maxLow 10]

private theorem rmax_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 32 516 (rmax_facts0 V) 548
      (rmax_facts1 V) (windowCond (lookupD (rmax_facts0 V)) rmax_items0) :=
  certifiedWindow (items := rmax_items0)
    (checkCodeSubpath Paths1.path_entry_83_ok 3 32) RowMax.firstRules
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def rmax_items1 : List WindowStep := RowMax.maxHigh 10 :: (RowMax.pairs 11 5 ++ RowMax.tailItems)

private theorem rmax_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 18 548 (rmax_facts1 V) 566
      (rmax_facts2 V) (windowCond (lookupD (rmax_facts1 V)) rmax_items1) :=
  certifiedWindow (items := rmax_items1)
    (checkCodeSubpath Paths1.path_entry_83_ok 35 18) RowMax.secondRules
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

/-- The condition of `rmax`: each piece's outcomes are no fault. -/
@[expose]
def rmax_cond (V : Nat → Value) : Prop :=
  (windowCond (lookupD (rmax_facts0 V)) rmax_items0) ∧
    (windowCond (lookupD (rmax_facts1 V)) rmax_items1)

theorem rmax_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashMlaSparseDecodeH64.kernel
        PTX.Kernels.FlashMlaSparseDecodeH64.Assumptions.all L g 50 516 (rmax_facts0 V) 566
      (rmax_facts2 V) (rmax_cond V) :=
  (rmax_piece0 L g V).comp (rmax_piece1 L g V)

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

end

section

-- domain: valid-rows
public section

/-! # The peer sums against the extended reals

Stage `k` of the peer exchange (pcs 478-515) adds the two peer pairs `2k`, `2k+1`
(`Y`, finite reals) to the masked score pairs of columns `4k`..`4k+3` (`A`, the masked words read
as an extended real). Its two result registers hold the pairs of sums
(`w0SumV (A c + Y c) (A (c+1) + Y (c+1))`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

set_option linter.unusedSimpArgs false

/-- The pair of two extended reals as `f32` words. -/
@[expose]
def w0SumV (a b : EReal) : Value := .pair (erealValue .f32 a) (erealValue .f32 b)

/-- A peer pair that reads as the finite reals `y0`, `y1`. -/
@[expose]
def W0PairIs (v : Value) (y0 y1 : ℝ) : Prop := pairRead v = some (.ok ((y0 : EReal), (y1 : EReal)))

theorem w0s_add2 {r1 r2 : Nat} (hne : r1 ≠ r2) {va vb : Value} {x0 x1 : EReal} {y0 y1 : ℝ}
    (ha : pairRead va = some (.ok (x0, x1))) (l0 : ScoreLane x0) (l1 : ScoreLane x1)
    (hb : W0PairIs vb y0 y1) :
    okVal (.bits 32 0) (fF add2NL [.reg r1, .reg r2] [va, vb]) =
      w0SumV (x0 + (y0 : EReal)) (x1 + (y1 : EReal)) := by
  have e : fF add2NL [.reg r1, .reg r2] [va, vb] = add2NE va vb := by
    have h21 : (r2 == r1) = false := beq_false_of_ne (Ne.symm hne)
    simp [fF, fOpnd, lk, regsOf, regOf, add2NL, List.lookup, h21]
  rw [e, add2NE_reads ha hb (lane_add_coe l0 y0).2 (lane_add_coe l1 y1).2]
  rfl

theorem w0s_lane {a : EReal} {y : ℝ} (h : ScoreLane a) : ScoreLane (a + (y : EReal)) :=
  (lane_add_coe h y).1

theorem sumOutputs (k : Fin 8) (V : Nat → Value) (A : Nat → EReal) (Y : Nat → ℝ)
    (hj : pairRead (V (PeerSum.head k)) = some (.ok (A (4 * k.val), A (4 * k.val + 1))))
    (l0 : ScoreLane (A (4 * k.val))) (l1 : ScoreLane (A (4 * k.val + 1)))
    (h2 : Rd (V (PeerSum.source k 0)) (A (4 * k.val + 2)))
    (h3 : Rd (V (PeerSum.source k 1)) (A (4 * k.val + 3)))
    (hp0 : W0PairIs (V (PeerSum.head k + 1)) (Y (4 * k.val)) (Y (4 * k.val + 1)))
    (hp1 : W0PairIs (V (PeerSum.head k + 3)) (Y (4 * k.val + 2)) (Y (4 * k.val + 3))) :
    lookupD (PeerSum.outputs k V) (PeerSum.out (2 * k.val)) =
        w0SumV (A (4 * k.val) + (Y (4 * k.val) : EReal))
          (A (4 * k.val + 1) + (Y (4 * k.val + 1) : EReal)) ∧
      lookupD (PeerSum.outputs k V) (PeerSum.out (2 * k.val + 1)) =
        w0SumV (A (4 * k.val + 2) + (Y (4 * k.val + 2) : EReal))
          (A (4 * k.val + 3) + (Y (4 * k.val + 3) : EReal)) := by
  have hfirst : lookupD (PeerSum.outputs k V) (PeerSum.out (2 * k.val)) =
      okVal (.bits 32 0) (PeerSum.firstAdd k V) := by fin_cases k <;> rfl
  have hsecond : lookupD (PeerSum.outputs k V) (PeerSum.out (2 * k.val + 1)) =
      okVal (.bits 32 0) (PeerSum.secondAdd k V) := by fin_cases k <;> rfl
  rw [hfirst, hsecond]
  exact ⟨w0s_add2 (by omega) hj l0 l1 hp0,
    w0s_add2 (by omega) (pairRead_join h2 h3) (rd_lane h2) (rd_lane h3) hp1⟩

/-- A peer-sum window is safe when its lanes read as numbers or negative infinity. -/
theorem sumCondition (k : Fin 8) (V : Nat → Value) (A : Nat → EReal) (Y : Nat → ℝ)
    (hj : pairRead (V (PeerSum.head k)) = some (.ok (A (4 * k.val), A (4 * k.val + 1))))
    (l0 : ScoreLane (A (4 * k.val))) (l1 : ScoreLane (A (4 * k.val + 1)))
    (h2 : Rd (V (PeerSum.source k 0)) (A (4 * k.val + 2)))
    (h3 : Rd (V (PeerSum.source k 1)) (A (4 * k.val + 3)))
    (hp0 : W0PairIs (V (PeerSum.head k + 1)) (Y (4 * k.val)) (Y (4 * k.val + 1)))
    (hp1 : W0PairIs (V (PeerSum.head k + 3)) (Y (4 * k.val + 2)) (Y (4 * k.val + 3)))
    (hpack : k.val < 7 →
      (V (PeerSum.source k 2)).bytes = 4 ∧ (V (PeerSum.source k 3)).bytes = 4) :
    PeerSum.condition k V := by
  have hfirst : ∃ v, PeerSum.firstAdd k V = .ok v :=
    cond_of_okVal (w0s_add2 (by omega) hj l0 l1 hp0) (by intro h; cases h)
  have hsecond : ∃ v, PeerSum.secondAdd k V = .ok v :=
    cond_of_okVal (w0s_add2 (by omega) (pairRead_join h2 h3) (rd_lane h2) (rd_lane h3) hp1)
      (by intro h; cases h)
  fin_cases k
  on_goal 8 => exact ⟨hfirst, ⟨h2.1.1, h3.1.1⟩, hsecond, trivial⟩
  all_goals exact ⟨hfirst, ⟨h2.1.1, h3.1.1⟩, hsecond, hpack (by decide), trivial⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # Conditions of the valid-mask chain

Each column of the mask chain (`and`, `setp`, `selp`, or `setp`, `selp` for the sign bits) is no
fault on the 32-bit mask word `n` and a word of four bytes: the equations `w0m_colA` to
`w0m_colD` prove, with the same steps, that every outcome is `.ok`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

set_option linter.unusedSimpArgs false

theorem c_colA {d1 d2 d3 a1 a2 a p n : Nat} {src v : Value} (hn : n < 2 ^ 32) {k : Nat}
    (hs : src = .bits 32 (BitVec.ofNat 64 (n / 2 ^ k))) (hap : a ≠ p) (hv : v.bytes = 4) :
    (∃ x, coreF (.int ⟨.and, .int .b 32, false, [some d1], [.reg a1, .imm 1]⟩) [a1] [src] =
        .ok x) ∧
      (∃ x, coreF (.int ⟨.setp .ne none, .int .b 32, false, [some d2], [.reg a2, .imm 0]⟩) [a2]
        [okVal (.bits 32 0) (coreF (.int ⟨.and, .int .b 32, false, [some d1],
          [.reg a1, .imm 1]⟩) [a1] [src])] = .ok x) ∧
      (∃ x, coreF (.int ⟨.selp, .int .b 32, false, [some d3], [.reg a, .imm (-8388608), .reg p]⟩)
        [a, p] [v, okVal (.bits 32 0) (coreF (.int ⟨.setp .ne none, .int .b 32, false, [some d2],
          [.reg a2, .imm 0]⟩) [a2] [okVal (.bits 32 0) (coreF (.int ⟨.and, .int .b 32, false,
          [some d1], [.reg a1, .imm 1]⟩) [a1] [src])])] = .ok x) := by
  have hy : n / 2 ^ k < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) hn
  subst hs
  have e1 := w0m_and_imm (dd := d1) (a := a1) (k := 1) (kn := 1) rfl (by simp) hy (by norm_num)
  refine ⟨⟨_, e1⟩, ?_⟩
  rw [e1]
  simp only [w0m_okVal]
  have e2 := w0m_setp_ne0 (dd := d2) (a := a2) (y := n / 2 ^ k &&& 1)
    (lt_of_le_of_lt Nat.and_le_right (by norm_num))
  refine ⟨⟨_, e2⟩, ?_⟩
  rw [e2]
  simp only [w0m_okVal]
  exact ⟨_, w0m_selp_hi hap v hv _⟩

theorem c_colB {d1 d2 d3 a1 a2 a p n : Nat} {src v : Value} {k b : Nat}
    {km : Int} (hkm : km = ((2 ^ b : Nat) : Int)) (hb : b < 16)
    (hs : src = .bits 16 (BitVec.ofNat 64 (n / 2 ^ k % 65536))) (hap : a ≠ p)
    (hv : v.bytes = 4) :
    (∃ x, coreF (.int ⟨.and, .int .b 16, false, [some d1], [.reg a1, .imm km]⟩) [a1] [src] =
        .ok x) ∧
      (∃ x, coreF (.int ⟨.setp .eq none, .int .b 16, false, [some d2], [.reg a2, .imm 0]⟩) [a2]
        [okVal (.bits 32 0) (coreF (.int ⟨.and, .int .b 16, false, [some d1],
          [.reg a1, .imm km]⟩) [a1] [src])] = .ok x) ∧
      (∃ x, coreF (.int ⟨.selp, .int .b 32, false, [some d3], [.imm (-8388608), .reg a, .reg p]⟩)
        [a, p] [v, okVal (.bits 32 0) (coreF (.int ⟨.setp .eq none, .int .b 16, false, [some d2],
          [.reg a2, .imm 0]⟩) [a2] [okVal (.bits 32 0) (coreF (.int ⟨.and, .int .b 16, false,
          [some d1], [.reg a1, .imm km]⟩) [a1] [src])])] = .ok x) := by
  have hy : n / 2 ^ k % 65536 < 2 ^ 16 := by omega
  subst hs
  have e1 := w0m_and_imm (dd := d1) (a := a1) hkm (by simp) hy
    (Nat.pow_lt_pow_right (by norm_num) hb)
  refine ⟨⟨_, e1⟩, ?_⟩
  rw [e1]
  simp only [w0m_okVal]
  have e2 := w0m_setp_eq0 (dd := d2) (a := a2) (y := n / 2 ^ k % 65536 &&& 2 ^ b)
    (by simp) (lt_of_le_of_lt Nat.and_le_left hy)
  refine ⟨⟨_, e2⟩, ?_⟩
  rw [e2]
  simp only [w0m_okVal]
  exact ⟨_, w0m_selp_lo hap v hv _⟩

theorem c_colC {d2 d3 a2 a p n : Nat} {src v : Value} {k : Nat}
    (hs : src = .bits 16 (BitVec.ofNat 64 (w0mSx (n / 2 ^ k % 256)))) (hap : a ≠ p)
    (hv : v.bytes = 4) :
    (∃ x, coreF (.int ⟨.setp .gt none, .int .s 16, false, [some d2], [.reg a2, .imm (-1)]⟩) [a2]
        [src] = .ok x) ∧
      (∃ x, coreF (.int ⟨.selp, .int .b 32, false, [some d3], [.imm (-8388608), .reg a, .reg p]⟩)
        [a, p] [v, okVal (.bits 32 0) (coreF (.int ⟨.setp .gt none, .int .s 16, false, [some d2],
          [.reg a2, .imm (-1)]⟩) [a2] [src])] = .ok x) := by
  subst hs
  have e2 := w0m_setp_gt16 (dd := d2) (a := a2) (y := w0mSx (n / 2 ^ k % 256))
    (by unfold w0mSx; split_ifs <;> omega)
  refine ⟨⟨_, e2⟩, ?_⟩
  rw [e2]
  simp only [w0m_okVal]
  exact ⟨_, w0m_selp_lo hap v hv _⟩

theorem c_colD {d2 d3 a2 a p n : Nat} {src v : Value} (hn : n < 2 ^ 32)
    (hs : src = .bits 32 (BitVec.ofNat 64 n)) (hap : a ≠ p) (hv : v.bytes = 4) :
    (∃ x, coreF (.int ⟨.setp .gt none, .int .s 32, false, [some d2], [.reg a2, .imm (-1)]⟩) [a2]
        [src] = .ok x) ∧
      (∃ x, coreF (.int ⟨.selp, .int .b 32, false, [some d3], [.imm (-8388608), .reg a, .reg p]⟩)
        [a, p] [v, okVal (.bits 32 0) (coreF (.int ⟨.setp .gt none, .int .s 32, false, [some d2],
          [.reg a2, .imm (-1)]⟩) [a2] [src])] = .ok x) := by
  subst hs
  have e2 := w0m_setp_gt32 (dd := d2) (a := a2) hn
  refine ⟨⟨_, e2⟩, ?_⟩
  rw [e2]
  simp only [w0m_okVal]
  exact ⟨_, w0m_selp_lo hap v hv _⟩

theorem c_shr {dd a y kn : Nat} {k : Int} {x : Value} (hkn : k = (kn : Int)) (hy : y < 2 ^ 32)
    (hk : kn < 32) (hx : x = .bits 32 (BitVec.ofNat 64 y)) :
    ∃ v, coreF (.int ⟨.shr, .int .u 32, false, [some dd], [.reg a, .imm k]⟩) [a] [x] = .ok v := by
  subst hx
  exact ⟨_, w0m_shr hkn hy hk⟩

theorem c_bfe {a y p : Nat} {x : Value} (hy : y < 2 ^ 32) (hp : p + 8 ≤ 32)
    (hx : x = .bits 32 (BitVec.ofNat 64 y)) :
    ∃ v, bfeW .s 32 (.reg a) (.imm (p : Int)) (.imm 8) (lk [a] [x]) = .ok v := by
  subst hx
  exact ⟨_, w0m_bfe hy hp⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # Strict run windows: the shared lemmas

A window of data registers only is a chain of value runs between two events. `windowS_close` turns
the chain, framed over the control facts `Hc'` of the successor, into the exact segment from the
control facts `Hc` and the data facts to the successor's, under the runs' condition. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof

noncomputable section

theorem windowS_snd {R : Nat → Option Value} {A B : List (Nat × Value)}
    (h : Holds R (A ++ B)) : Holds R B := ((holds_append _ _ _).mp h).2

/-- **A framed run chain as an exact segment.** -/
theorem windowS_close {K : Kernel} {A : List Assumption} {L : Launch} {g n s b : Nat}
    {C : Prop} {Hc Hc' F Fr G Gr : List (Nat × Value)}
    (h : SegD K A L g n s (Fr ++ Hc') b (Gr ++ Hc') C) (hC : C)
    (hF : ∀ R, Holds R (Hc ++ F) → Holds R Fr) (hsub : ∀ R, Holds R Hc → Holds R Hc')
    (hG : ∀ R, Holds R Gr → Holds R G) : ∃ n, Seg K A L g n s (Hc ++ F) b (Hc' ++ G) := by
  refine ⟨n, ((h.seg hC).weaken_end fun R hR => ?_).weaken_start fun R hR => ?_⟩
  · have hs := (holds_append _ _ _).mp hR
    exact (holds_append _ _ _).mpr ⟨hs.2, hG R hs.1⟩
  · have hs := (holds_append _ _ _).mp hR
    exact (holds_append _ _ _).mpr ⟨hF R hR, hsub R hs.1⟩

/-- The certified vote preparation keeps every carried fact outside its two destinations. -/
theorem prepareVote {L : Launch} {g : Nat} (r : Bool) {F : List (Nat × Value)}
    (hp : 110 ∉ F.map Prod.fst) (hf : 2951 ∉ F.map Prod.fst) :
    Seg kernel Assumptions.all L g 2 579 ((1, .pred r) :: F) 581
      ((Regs.w0VoteFalse, .pred (!r)) :: (2951, .bits 32 1065353216) :: F) := by
  intro t ht
  have hv := ht.2.2.2.2.1
  have hr := Wg0V5.prepareVoteBranch (L := L) (g := g) ht.1 ht.2.2.2.1 hv
  refine ⟨_, hr, ?_, ht.2.1, ht.2.2.1, ht.2.2.2.1, ?_⟩
  · simp [PTX.next, setReg, ht.1]
  · refine ⟨by simp [PTX.next, setReg], ?_, ?_⟩
    · simp [PTX.next, setReg]
    · apply holds_update (holds_update ht.2.2.2.2.2 _)
      · intro p hm he
        exact hp (he ▸ List.mem_map_of_mem hm)
      · intro p hm he
        exact hf (he ▸ List.mem_map_of_mem hm)

def sinkCondition (v : Value) : Prop :=
  ∃ w, SinkScale.outcome v = .ok w

theorem sinkCondition_of_product {v : Value} {x y z : EReal}
    (hv : Assumption.readEReal .f32 v = some (.ok x))
    (hy : Assumption.readEReal .f32 (.bits 32 1069066811) = some (.ok y))
    (hxy : Assumption.mulEReal x y = some z) : sinkCondition v :=
  ⟨_, SinkScale.outcome_eq_product hv hy hxy⟩

/-- Scale the loaded sink word and keep the carried query word. -/
theorem sinkRun (L : Launch) (g : Nat) (x : BitVec 64) (v : Value) :
    SegD kernel Assumptions.all L g 1 157 [(932, v), (467, .bits 32 x)] 158
      [(467, .bits 32 x), (2880, SinkScale.word v)] (sinkCondition v) := by
  intro t ht
  have hc := Wg0SinkV5.runScale (L := L) (g := g) ht.1 ht.2.2.2.1 ht.2.2.2.2.1
  cases hs : SinkScale.outcome v with
  | ok w =>
    rw [hs] at hc
    refine ⟨fun _ => ⟨_, hc, ?_, ht.2.1, ht.2.2.1, ht.2.2.2.1, ?_⟩,
      fun hn => False.elim (hn ⟨w, hs⟩)⟩
    · simp [PTX.next, setReg, ht.1]
    · have hx := ht.2.2.2.2.2.1
      exact ⟨by simpa [PTX.next, setReg] using hx,
        by simp [PTX.next, setReg, SinkScale.word, hs, Except.toOption], trivial⟩
  | error f =>
    rw [hs] at hc
    refine ⟨?_, fun _ => hc⟩
    rintro ⟨w, hw⟩
    rw [hs] at hw
    cases hw

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof PTX.Assumption

noncomputable section

/-! ## `mld`: pcs 573–577 -/

@[expose]
def mld_op577 : Op :=
  PTX.Op.move
      { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1112],
        srcs := [PTX.Opnd.imm (-1)] }
@[expose]
def mld_v573 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (fF maxFL [.reg 1109, .reg 1110] [V 1109, V 1110])
@[expose]
def mld_v574 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (fF maxFL [.reg 2885, .reg 479] [V 2885, mld_v573 V])
@[expose]
def mld_v575 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (subE true (mld_v573 V) (V 2950))
@[expose]
def mld_v576 (V : Nat → Value) : Value :=
  .pred (okPred (setpE (.ord .gt) true (mld_v575 V) (.bits 32 (BitVec.ofNat 64 1086324736))))
@[expose]
def mld_v577 (_V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mld_op577 [] [])

/-- The facts at pc 573. -/
@[expose]
def mld_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1109, V 1109),
  (1110, V 1110),
  (2885, V 2885),
  (2950, V 2950)
]

/-- The facts at pc 578. -/
@[expose]
def mld_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (109, mld_v576 V),
  (479, mld_v573 V),
  (1112, mld_v577 V),
  (2885, mld_v574 V)
]

@[expose]
def mld_items0 : List WindowStep := [
  .fn ((Wg0.fOp Wg0.maxFI 479 [(.reg 1109), (.reg 1110)])) 479 [1109, 1110]
      (fF maxFL [.reg 1109, .reg 1110]),
  .fn ((Wg0.fOp Wg0.maxFI 2885 [(.reg 2885), (.reg 479)])) 2885 [2885, 479]
      (fF maxFL [.reg 2885, .reg 479]),
  .base (.sub true 1111 479 2950),
  .base (.setp (.ord .gt) true 109 1111 1086324736),
  .fn mld_op577 1112 [] (coreF mld_op577 [])
]

/-- The condition of `mld`: each piece's outcomes are no fault. -/
@[expose]
def mld_cond (V : Nat → Value) : Prop :=
  windowCond (lookupD (mld_facts0 V)) mld_items0

theorem mld_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 5 573 (mld_facts0 V) 578
      (mld_facts1 V) (mld_cond V) :=
  certifiedWindow (items := mld_items0) Paths1.path_entry_86_ok
    ⟨⟨w0SegFree 573, rule_maxF 573 rfl rfl⟩,
      ⟨w0SegFree 574, rule_maxF 574 rfl rfl⟩,
      ⟨w0SegFree 575, rule_w0 575 rfl⟩,
      ⟨w0SegFree 576, rule_w0 576 rfl⟩,
      ⟨w0SegFree 577,
        rule_coreMov 577 rfl rfl⟩, trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

/-! ## `vt`: pcs 582–585 -/

@[expose]
def vt_v582 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (fF maxFL [.reg 479, .reg 2950] [V 479, V 2950])
@[expose]
def vt_v583 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (subE true (V 2950) (vt_v582 V))
@[expose]
def vt_v584 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (vt_v583 V))
@[expose]
def vt_v585 (V : Nat → Value) : Value :=
  vt_v582 V

/-- The facts at pc 582. -/
@[expose]
def vt_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (479, V 479),
  (2950, V 2950)
]

/-- The facts at pc 586. -/
@[expose]
def vt_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2950, vt_v585 V),
  (2951, vt_v584 V)
]

@[expose]
def vt_items0 : List WindowStep := [
  .fn ((Wg0.fOp Wg0.maxFI 480 [(.reg 479), (.reg 2950)])) 480 [479, 2950]
      (fF maxFL [.reg 479, .reg 2950]),
  .base (.sub true 1114 2950 480),
  .base (.ex2 true 2951 1114),
  .base (.mov 2950 480)
]

/-- The condition of `vt`: each piece's outcomes are no fault. -/
@[expose]
def vt_cond (V : Nat → Value) : Prop :=
  windowCond (lookupD (vt_facts0 V)) vt_items0

theorem vt_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 582 (vt_facts0 V) 586
      (vt_facts1 V) (vt_cond V) :=
  certifiedWindow (items := vt_items0) Paths1.path_entry_88_ok
    ⟨⟨w0SegFree 582, rule_maxF 582 rfl rfl⟩,
      ⟨w0SegFree 583, rule_w0 583 rfl⟩,
      ⟨w0SegFree 584, rule_w0ex2 584 rfl⟩,
      ⟨w0SegFree 585, rule_move 585 rfl⟩, trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

-- domain: valid-rows
public section

/-! # The row maximum against the extended reals

The lane's maximum over its 32 columns (`Gen.rmax`, pcs 516-565): the sixteen sum pairs are folded
by `max.ftz`, in two halves joined at pc 564, and the maximum is multiplied by the scale (`%r9`,
a positive real). With the sums as `w0SumV (S c) (S (c+1))` the result reads as
`sc * sup_c S c`. Generated by `Gen/w0num_row_gen.py`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

set_option linter.unusedSimpArgs false

/-- The register of sum pair `j`. -/
@[expose]
def w0SumReg (j : Nat) : Nat := PeerSum.out j

/-- The fold of `max` over `n` columns from column `a`, from `-inf`. -/
@[expose]
def w0Fold (S : Nat → EReal) (a : Nat) : Nat → EReal
  | 0 => ⊥
  | n + 1 => max (w0Fold S a n) (S (a + n))

theorem w0Fold_add (S : Nat → EReal) (a p : Nat) :
    w0Fold S 0 (a + p) = max (w0Fold S 0 a) (w0Fold S a p) := by
  induction p with
  | zero => simp [w0Fold]
  | succ p ih =>
    show max (w0Fold S 0 (a + p)) (S (0 + (a + p))) =
      max (w0Fold S 0 a) (max (w0Fold S a p) (S (a + p)))
    rw [ih, max_assoc]; simp

theorem w0Fold_sup (S : Nat → EReal) (n : Nat) : w0Fold S 0 n = (Finset.range n).sup S := by
  induction n with
  | zero => simp [w0Fold]
  | succ n ih => rw [Finset.range_add_one, Finset.sup_insert, ← ih]; simp [w0Fold, max_comm]

theorem w0r_max {r1 r2 : Nat} (hne : r1 ≠ r2) {va vb : Value} {x y : EReal} (ha : Rd va x)
    (hb : Rd vb y) :
    Rd (okVal (.bits 32 0) (fF maxFL [.reg r1, .reg r2] [va, vb])) (max x y) := by
  have e : fF maxFL [.reg r1, .reg r2] [va, vb] = maxFE va vb := by
    have h21 : (r2 == r1) = false := beq_false_of_ne (Ne.symm hne)
    simp [fF, fOpnd, lk, regsOf, regOf, maxFL, List.lookup, h21]
  rw [e, maxFE_reads (rd_read ha) (rd_read hb)]
  exact rd_erealValue (scoreLane_max (rd_lane ha) (rd_lane hb))

theorem w0r_maxI {r : Nat} {va : Value} {x : EReal} (ha : Rd va x) :
    Rd (okVal (.bits 32 0) (fF maxFL [.reg r, .f32imm 4286578688] [va])) (max ⊥ x) := by
  have e : fF maxFL [.reg r, .f32imm 4286578688] [va] = maxFE va negInf32 := by
    simp [fF, fOpnd, lk, regsOf, regOf, maxFL, List.lookup]
  rw [e, maxFE_reads (rd_read ha) readEReal_negInf, max_comm]
  exact rd_erealValue (scoreLane_max (.inr rfl) (rd_lane ha))

/-- Multiplying a lane by a positive real: no declined case, and a lane again. -/
theorem w0r_mulpos {M : EReal} (hm : ScoreLane M) {sc : ℝ} (hsc : 0 < sc) :
    mulEReal M (sc : EReal) = some (M * (sc : EReal)) ∧ ScoreLane (M * (sc : EReal)) := by
  rcases hm with ⟨r, rfl⟩ | rfl
  · exact ⟨by rw [V5.Step.mulEReal_coe]; rfl, .inl ⟨r * sc, by push_cast; rfl⟩⟩
  · refine ⟨?_, .inr (EReal.bot_mul_of_pos (by exact_mod_cast hsc))⟩
    unfold mulEReal
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by simp [EReal.coe_eq_zero, hsc.ne']))]

theorem w0r_scale_has {a b : Nat} (hne : a ≠ b) {vm vs : Value} {M : EReal} {sc : ℝ}
    (hsc : 0 < sc) (hm : Rd vm M) (hs : readEReal .f32 vs = some (.ok (sc : EReal))) :
    Rd (okVal (.bits 32 0) (fF (mulL true) [.reg a, .reg b] [vm, vs])) (M * (sc : EReal)) ∧
      ScoreWord (okVal (.bits 32 0) (fF (mulL true) [.reg a, .reg b] [vm, vs])) := by
  have e : fF (mulL true) [.reg a, .reg b] [vm, vs] = mulE true vm vs := by
    have h21 : (b == a) = false := beq_false_of_ne (Ne.symm hne)
    simp [fF, fOpnd, lk, regsOf, regOf, mulL, List.lookup, h21]
  obtain ⟨hz, hl⟩ := w0r_mulpos hm.2.2 hsc
  rw [e, mulE_reads (rd_read hm) hs hz]
  exact ⟨rd_erealValue hl, scoreWord_written hl⟩

theorem w0r_scale {a b : Nat} (hne : a ≠ b) {vm vs : Value} {M : EReal} {sc : ℝ} (hsc : 0 < sc)
    (hm : Rd vm M) (hs : readEReal .f32 vs = some (.ok (sc : EReal))) :
    Rd (okVal (.bits 32 0) (fF (mulL true) [.reg a, .reg b] [vm, vs])) (M * (sc : EReal)) :=
  (w0r_scale_has hne hsc hm hs).1

theorem rowPairRead (V : Nat → Value) (S : Nat → EReal)
    (hV : ∀ j < 16, V (w0SumReg j) = w0SumV (S (2 * j)) (S (2 * j + 1)))
    (hS : ∀ c < 32, ScoreLane (S c)) (j : Nat) (hj : j < 16) :
    Rd (RowMax.low V j) (S (2 * j)) ∧ Rd (RowMax.high V j) (S (2 * j + 1)) := by
  have h : V (PeerSum.out j) = w0SumV (S (2 * j)) (S (2 * j + 1)) := hV j hj
  simp only [RowMax.low, RowMax.high, h, w0SumV, split_pair_fst, split_pair_snd]
  exact ⟨rd_erealValue (hS _ (by omega)), rd_erealValue (hS _ (by omega))⟩

/-- Each half of the row uses the same two-lane maximum update. -/
theorem rowFoldRead (V : Nat → Value) (S : Nat → EReal)
    (hV : ∀ j < 16, V (w0SumReg j) = w0SumV (S (2 * j)) (S (2 * j + 1)))
    (hS : ∀ c < 32, ScoreLane (S c)) (first n : Nat) (hf : first = 0 ∨ first = 8)
    (hn : n < 8) :
    Rd (RowMax.foldPairs V first (n + 1)).1 (w0Fold S (2 * first) (2 * n + 1)) ∧
      Rd (RowMax.foldPairs V first (n + 1)).2 (w0Fold S (2 * first) (2 * n + 2)) := by
  have update (i : Nat) (hi : i < 8)
      (prev : i ≠ 0 → Rd (RowMax.foldPairs V first i).2 (w0Fold S (2 * first) (2 * i))) :
      Rd (RowMax.foldPairs V first (i + 1)).1 (w0Fold S (2 * first) (2 * i + 1)) ∧
        Rd (RowMax.foldPairs V first (i + 1)).2 (w0Fold S (2 * first) (2 * i + 2)) := by
    obtain ⟨hl, hh⟩ := rowPairRead V S hV hS (first + i) (by omega)
    have hlo : Rd (RowMax.foldPairs V first (i + 1)).1 (w0Fold S (2 * first) (2 * i + 1)) := by
      rw [RowMax.foldPairs]
      change Rd _ (max (w0Fold S (2 * first) (2 * i)) (S (2 * first + 2 * i)))
      rw [show 2 * first + 2 * i = 2 * (first + i) by omega]
      by_cases hz : i = 0
      · subst i
        have hzero : first % 8 = 0 := by rcases hf with rfl | rfl <;> decide
        simp only [Nat.add_zero, hzero, ite_true] at hl ⊢
        exact w0r_maxI hl
      · have hne : (first + i) % 8 ≠ 0 := by rcases hf with rfl | rfl <;> omega
        simp only [hne, ite_false]
        exact w0r_max (by simp only [RowMax.pairTemp]; omega) (prev hz) hl
    refine ⟨hlo, ?_⟩
    let r := RowMax.pairTemp (first + i)
    change Rd (okVal (.bits 32 0) (fF maxFL [.reg (r + 2), .reg (r + 1)]
      [(RowMax.foldPairs V first (i + 1)).1, RowMax.high V (first + i)]))
      (max (w0Fold S (2 * first) (2 * i + 1)) (S (2 * first + (2 * i + 1))))
    rw [show 2 * first + (2 * i + 1) = 2 * (first + i) + 1 by omega]
    exact w0r_max (by omega) hlo hh
  induction n with
  | zero => exact update 0 (by decide) (fun h => absurd rfl h)
  | succ n ih =>
    apply update (n + 1) hn
    intro _
    simpa only [Nat.mul_add, Nat.mul_one] using (ih (by omega)).2

theorem w0r_rmax (V : Nat → Value) (S : Nat → EReal) (sc : ℝ) (hsc : 0 < sc)
    (h467 : readEReal .f32 (V 467) = some (.ok (sc : EReal)))
    (hV : ∀ j < 16, V (w0SumReg j) = w0SumV (S (2 * j)) (S (2 * j + 1)))
    (hS : ∀ c < 32, ScoreLane (S c)) :
    Rd (lookupD (rmax_facts2 V) 1109) ((sc : EReal) * (Finset.range 32).sup S) ∧
      ScoreWord (lookupD (rmax_facts2 V) 1109) := by
  have m0_16 := (rowFoldRead V S hV hS 0 7 (Or.inl rfl) (by decide)).2
  have m16_16 := (rowFoldRead V S hV hS 8 7 (Or.inr rfl) (by decide)).2
  have mm : Rd (rmax_v564 V) (max (w0Fold S 0 16) (w0Fold S 16 16)) :=
    w0r_max (by decide) m0_16 m16_16
  have ms : Rd (rmax_v565 V) (max (w0Fold S 0 16) (w0Fold S 16 16) * (sc : EReal)) :=
    (w0r_scale_has (by decide) hsc mm h467).1
  have hsh : ScoreWord (rmax_v565 V) := (w0r_scale_has (by decide) hsc mm h467).2
  have hfin : max (w0Fold S 0 16) (w0Fold S 16 16) = (Finset.range 32).sup S := by
    have h := w0Fold_add S 16 16
    rw [show 16 + 16 = 32 from rfl, w0Fold_sup] at h
    rw [← h]
  rw [hfin, mul_comm] at ms
  exact ⟨ms, hsh⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof PTX.V5.Cert

noncomputable section

@[expose]
def alpha_op715 : Op :=
  PTX.Op.move
      { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1263],
        srcs := [PTX.Opnd.imm 0] }
@[expose]
def alpha_v713 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) ((fun vs => sinkW 64 true 3565 (lk [3565] vs)) [V 3565])
@[expose]
def alpha_v714 (V : Nat → Value) : Value :=
  joinValue (alpha_v713 V) (alpha_v713 V)
@[expose]
def alpha_v715 (_V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF alpha_op715 [] [])

/-- The facts at pc 713. -/
@[expose]
def alpha_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (3565, V 3565)
]

/-- The facts at pc 716. -/
@[expose]
def alpha_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3312, alpha_v714 V)
]

@[expose]
def alpha_items0 : List WindowStep := [
  .fn (sinkOp 64 true 1716 3565) 1716 [3565] (fun vs => sinkW 64 true 3565 (lk [3565] vs)),
  .base (.pack 3312 1716 1716),
  .fn alpha_op715 1263 [] (coreF alpha_op715 [])
]

theorem alpha_run_with_control (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel
        Assumptions.all L g 3 713 (alpha_facts0 V) 716
      ((1263, alpha_v715 V) :: alpha_facts1 V)
      (windowCond (lookupD (alpha_facts0 V)) alpha_items0) :=
  certifiedWindow (items := alpha_items0)
    (checkCodeSubpath Paths1.path_entry_91_ok 1 3)
    ⟨⟨w0SegFree 713, item_core_sink
          (w0SegFree 713)
          (noRuleW0 713 rfl) rfl⟩,
     ⟨w0SegFree 714,
         rule_move 714 rfl⟩,
     ⟨w0SegFree 715, rule_coreMov 715 rfl rfl⟩,
     trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

/-- The condition of `alpha`: each piece's outcomes are no fault. -/
@[expose]
def alpha_cond (V : Nat → Value) : Prop :=
  windowCond (lookupD (alpha_facts0 V)) alpha_items0

theorem alpha_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel
        Assumptions.all L g 3 713 (alpha_facts0 V) 716
      (alpha_facts1 V) (alpha_cond V) :=
  (alpha_run_with_control L g V).weaken_end (fun _ h => h.2)

/-- A rescale window's register layout. The first window skips the factor register
after processing two pairs. -/
structure RescaleChunk where
  input : Nat
  output : Nat
  firstProduct : Nat
  skipFactor : Bool

namespace RescaleChunk

abbrev factor : Nat := 3312

abbrev product (c : RescaleChunk) (j : Nat) : Nat :=
  c.firstProduct + 2 * j + if c.skipFactor && 2 ≤ j then 1 else 0

@[expose]
def pairItems (c : RescaleChunk) (j : Nat) : List WindowStep :=
  let a := c.input + 2 * j
  let p := c.product j
  let pair := p + 1
  let out := c.output + 2 * j
  let srcs : List Opnd := [.reg pair, .reg factor]
  [.base (.pack pair a (a + 1)),
    .fn (fOp mul2NI p srcs) p [pair, factor] (fF mul2NL srcs),
    .base (.unpack out (out + 1) p)]

@[expose]
def items (c : RescaleChunk) (start : Nat) : Nat → List WindowStep
  | 0 => []
  | n + 1 => c.pairItems start ++ c.items (start + 1) n

@[expose]
def multiply (c : RescaleChunk) (V : Nat → Value) (j : Nat) : Exec Value :=
  let a := c.input + 2 * j
  fF mul2NL [.reg (c.product j + 1), .reg factor] [joinValue (V a) (V (a + 1)), V factor]

@[expose]
def result (c : RescaleChunk) (V : Nat → Value) (i : Nat) : Value :=
  let pair := splitValue 64 (okVal (.bits 32 0) (c.multiply V (i / 2)))
  if i % 2 = 0 then pair.1 else pair.2

/-- A checkpoint keeps the remaining inputs, completed outputs, and live scale. -/
@[expose]
def facts (c : RescaleChunk) (part : Nat) (V : Nat → Value) : List (Nat × Value) :=
  factsFrom (List.range' (c.input + 16 * part) (64 - 16 * part)) V ++
    (List.range (16 * part)).map (fun i => (c.output + i, c.result V i)) ++
    (if part < 4 then [(factor, V factor)] else [])

private theorem rulePc {pc : Nat} (hlo : 718 ≤ pc) (hhi : pc < 1117) :
    w0Pc pc = true := by
  simp [w0Pc, paramAdds]
  omega

private theorem rules {L : Launch} {g : Nat} (c : RescaleChunk) (start n pc : Nat)
    (hlo : 718 ≤ pc) (hhi : pc + 3 * n ≤ 1117) :
    WindowRules Assumptions.all L g pc (c.items start n) := by
  induction n generalizing start pc with
  | zero => exact trivial
  | succ n ih =>
    simp only [items, pairItems, List.cons_append, List.nil_append, WindowRules]
    exact ⟨⟨w0SegFree _, rule_move _ (rulePc hlo (by omega))⟩,
      ⟨w0SegFree _, rule_mul2N _ (rulePc (by omega) (by omega))⟩,
      ⟨w0SegFree _, rule_move _ (rulePc (by omega) (by omega))⟩,
      ih (start + 1) (pc + 1 + 1 + 1) (by omega) (by omega)⟩

end RescaleChunk

@[expose]
def rescaleChunk : Nat → RescaleChunk
  | 0 => ⟨Regs.reg_tc_10_dst0, Regs.reg_tc_12_src0, 3308, true⟩
  | 1 => ⟨Regs.reg_tc_14_dst0, Regs.reg_tc_16_src0, 3373, false⟩
  | 2 => ⟨Regs.reg_tc_18_dst0, Regs.reg_tc_20_src0, 3437, false⟩
  | _ => ⟨Regs.reg_tc_22_dst0, Regs.reg_tc_24_src0, 3501, false⟩

@[expose]
def rs0_facts3 (V : Nat → Value) : List (Nat × Value) := (rescaleChunk 0).facts 4 V

private theorem rs0_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 24 718 ((rescaleChunk 0).facts 0 V) 742
      ((rescaleChunk 0).facts 1 V)
      (windowCond (lookupD ((rescaleChunk 0).facts 0 V)) ((rescaleChunk 0).items 0 8)) :=
  certifiedWindow (items := (rescaleChunk 0).items 0 8)
    (checkCodeSubpath Paths1.path_entry_92_ok 0 24)
    (RescaleChunk.rules (rescaleChunk 0) 0 8 718 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

private theorem rs0_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 24 742 ((rescaleChunk 0).facts 1 V) 766
      ((rescaleChunk 0).facts 2 V)
      (windowCond (lookupD ((rescaleChunk 0).facts 1 V)) ((rescaleChunk 0).items 8 8)) :=
  certifiedWindow (items := (rescaleChunk 0).items 8 8)
    (checkCodeSubpath Paths1.path_entry_92_ok 24 24)
    (RescaleChunk.rules (rescaleChunk 0) 8 8 742 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

private theorem rs0_piece2 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 24 766 ((rescaleChunk 0).facts 2 V) 790
      ((rescaleChunk 0).facts 3 V)
      (windowCond (lookupD ((rescaleChunk 0).facts 2 V)) ((rescaleChunk 0).items 16 8)) :=
  certifiedWindow (items := (rescaleChunk 0).items 16 8)
    (checkCodeSubpath Paths1.path_entry_92_ok 48 24)
    (RescaleChunk.rules (rescaleChunk 0) 16 8 766 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

private theorem rs0_piece3 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 24 790 ((rescaleChunk 0).facts 3 V) 814
      ((rescaleChunk 0).facts 4 V)
      (windowCond (lookupD ((rescaleChunk 0).facts 3 V)) ((rescaleChunk 0).items 24 8)) :=
  certifiedWindow (items := (rescaleChunk 0).items 24 8)
    (checkCodeSubpath Paths1.path_entry_92_ok 72 24)
    (RescaleChunk.rules (rescaleChunk 0) 24 8 790 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def rs0_cond (V : Nat → Value) : Prop :=
  let c := rescaleChunk 0
  ((windowCond (lookupD (c.facts 0 V)) (c.items 0 8) ∧
    windowCond (lookupD (c.facts 1 V)) (c.items 8 8)) ∧
    windowCond (lookupD (c.facts 2 V)) (c.items 16 8)) ∧
    windowCond (lookupD (c.facts 3 V)) (c.items 24 8)

theorem rs0_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 96 718 ((rescaleChunk 0).facts 0 V) 814
      (rs0_facts3 V) (rs0_cond V) :=
  (((rs0_piece0 L g V).comp (rs0_piece1 L g V)).comp (rs0_piece2 L g V)).comp
    (rs0_piece3 L g V)

@[expose]
def rs1_facts3 (V : Nat → Value) : List (Nat × Value) := (rescaleChunk 1).facts 4 V

private theorem rs1_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 24 819 ((rescaleChunk 1).facts 0 V) 843
      ((rescaleChunk 1).facts 1 V)
      (windowCond (lookupD ((rescaleChunk 1).facts 0 V)) ((rescaleChunk 1).items 0 8)) :=
  certifiedWindow (items := (rescaleChunk 1).items 0 8)
    (checkCodeSubpath Paths1.path_entry_94_ok 0 24)
    (RescaleChunk.rules (rescaleChunk 1) 0 8 819 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

private theorem rs1_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 24 843 ((rescaleChunk 1).facts 1 V) 867
      ((rescaleChunk 1).facts 2 V)
      (windowCond (lookupD ((rescaleChunk 1).facts 1 V)) ((rescaleChunk 1).items 8 8)) :=
  certifiedWindow (items := (rescaleChunk 1).items 8 8)
    (checkCodeSubpath Paths1.path_entry_94_ok 24 24)
    (RescaleChunk.rules (rescaleChunk 1) 8 8 843 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

private theorem rs1_piece2 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 24 867 ((rescaleChunk 1).facts 2 V) 891
      ((rescaleChunk 1).facts 3 V)
      (windowCond (lookupD ((rescaleChunk 1).facts 2 V)) ((rescaleChunk 1).items 16 8)) :=
  certifiedWindow (items := (rescaleChunk 1).items 16 8)
    (checkCodeSubpath Paths1.path_entry_94_ok 48 24)
    (RescaleChunk.rules (rescaleChunk 1) 16 8 867 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

private theorem rs1_piece3 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 24 891 ((rescaleChunk 1).facts 3 V) 915
      ((rescaleChunk 1).facts 4 V)
      (windowCond (lookupD ((rescaleChunk 1).facts 3 V)) ((rescaleChunk 1).items 24 8)) :=
  certifiedWindow (items := (rescaleChunk 1).items 24 8)
    (checkCodeSubpath Paths1.path_entry_94_ok 72 24)
    (RescaleChunk.rules (rescaleChunk 1) 24 8 891 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def rs1_cond (V : Nat → Value) : Prop :=
  let c := rescaleChunk 1
  ((windowCond (lookupD (c.facts 0 V)) (c.items 0 8) ∧
    windowCond (lookupD (c.facts 1 V)) (c.items 8 8)) ∧
    windowCond (lookupD (c.facts 2 V)) (c.items 16 8)) ∧
    windowCond (lookupD (c.facts 3 V)) (c.items 24 8)

theorem rs1_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 96 819 ((rescaleChunk 1).facts 0 V) 915
      (rs1_facts3 V) (rs1_cond V) :=
  (((rs1_piece0 L g V).comp (rs1_piece1 L g V)).comp (rs1_piece2 L g V)).comp
    (rs1_piece3 L g V)

@[expose]
def rs2_facts3 (V : Nat → Value) : List (Nat × Value) := (rescaleChunk 2).facts 4 V

private theorem rs2_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 24 920 ((rescaleChunk 2).facts 0 V) 944
      ((rescaleChunk 2).facts 1 V)
      (windowCond (lookupD ((rescaleChunk 2).facts 0 V)) ((rescaleChunk 2).items 0 8)) :=
  certifiedWindow (items := (rescaleChunk 2).items 0 8)
    (checkCodeSubpath Paths1.path_entry_96_ok 0 24)
    (RescaleChunk.rules (rescaleChunk 2) 0 8 920 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

private theorem rs2_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 24 944 ((rescaleChunk 2).facts 1 V) 968
      ((rescaleChunk 2).facts 2 V)
      (windowCond (lookupD ((rescaleChunk 2).facts 1 V)) ((rescaleChunk 2).items 8 8)) :=
  certifiedWindow (items := (rescaleChunk 2).items 8 8)
    (checkCodeSubpath Paths1.path_entry_96_ok 24 24)
    (RescaleChunk.rules (rescaleChunk 2) 8 8 944 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

private theorem rs2_piece2 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 24 968 ((rescaleChunk 2).facts 2 V) 992
      ((rescaleChunk 2).facts 3 V)
      (windowCond (lookupD ((rescaleChunk 2).facts 2 V)) ((rescaleChunk 2).items 16 8)) :=
  certifiedWindow (items := (rescaleChunk 2).items 16 8)
    (checkCodeSubpath Paths1.path_entry_96_ok 48 24)
    (RescaleChunk.rules (rescaleChunk 2) 16 8 968 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

private theorem rs2_piece3 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 24 992 ((rescaleChunk 2).facts 3 V) 1016
      ((rescaleChunk 2).facts 4 V)
      (windowCond (lookupD ((rescaleChunk 2).facts 3 V)) ((rescaleChunk 2).items 24 8)) :=
  certifiedWindow (items := (rescaleChunk 2).items 24 8)
    (checkCodeSubpath Paths1.path_entry_96_ok 72 24)
    (RescaleChunk.rules (rescaleChunk 2) 24 8 992 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def rs2_cond (V : Nat → Value) : Prop :=
  let c := rescaleChunk 2
  ((windowCond (lookupD (c.facts 0 V)) (c.items 0 8) ∧
    windowCond (lookupD (c.facts 1 V)) (c.items 8 8)) ∧
    windowCond (lookupD (c.facts 2 V)) (c.items 16 8)) ∧
    windowCond (lookupD (c.facts 3 V)) (c.items 24 8)

theorem rs2_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 96 920 ((rescaleChunk 2).facts 0 V) 1016
      (rs2_facts3 V) (rs2_cond V) :=
  (((rs2_piece0 L g V).comp (rs2_piece1 L g V)).comp (rs2_piece2 L g V)).comp
    (rs2_piece3 L g V)

@[expose]
def rs3_facts3 (V : Nat → Value) : List (Nat × Value) := (rescaleChunk 3).facts 4 V

private theorem rs3_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 24 1021 ((rescaleChunk 3).facts 0 V) 1045
      ((rescaleChunk 3).facts 1 V)
      (windowCond (lookupD ((rescaleChunk 3).facts 0 V)) ((rescaleChunk 3).items 0 8)) :=
  certifiedWindow (items := (rescaleChunk 3).items 0 8)
    (checkCodeSubpath Paths1.path_entry_98_ok 0 24)
    (RescaleChunk.rules (rescaleChunk 3) 0 8 1021 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

private theorem rs3_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 24 1045 ((rescaleChunk 3).facts 1 V) 1069
      ((rescaleChunk 3).facts 2 V)
      (windowCond (lookupD ((rescaleChunk 3).facts 1 V)) ((rescaleChunk 3).items 8 8)) :=
  certifiedWindow (items := (rescaleChunk 3).items 8 8)
    (checkCodeSubpath Paths1.path_entry_98_ok 24 24)
    (RescaleChunk.rules (rescaleChunk 3) 8 8 1045 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

private theorem rs3_piece2 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 24 1069 ((rescaleChunk 3).facts 2 V) 1093
      ((rescaleChunk 3).facts 3 V)
      (windowCond (lookupD ((rescaleChunk 3).facts 2 V)) ((rescaleChunk 3).items 16 8)) :=
  certifiedWindow (items := (rescaleChunk 3).items 16 8)
    (checkCodeSubpath Paths1.path_entry_98_ok 48 24)
    (RescaleChunk.rules (rescaleChunk 3) 16 8 1069 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

private theorem rs3_piece3 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 24 1093 ((rescaleChunk 3).facts 3 V) 1117
      ((rescaleChunk 3).facts 4 V)
      (windowCond (lookupD ((rescaleChunk 3).facts 3 V)) ((rescaleChunk 3).items 24 8)) :=
  certifiedWindow (items := (rescaleChunk 3).items 24 8)
    (checkCodeSubpath Paths1.path_entry_98_ok 72 24)
    (RescaleChunk.rules (rescaleChunk 3) 24 8 1093 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def rs3_cond (V : Nat → Value) : Prop :=
  let c := rescaleChunk 3
  ((windowCond (lookupD (c.facts 0 V)) (c.items 0 8) ∧
    windowCond (lookupD (c.facts 1 V)) (c.items 8 8)) ∧
    windowCond (lookupD (c.facts 2 V)) (c.items 16 8)) ∧
    windowCond (lookupD (c.facts 3 V)) (c.items 24 8)

theorem rs3_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 96 1021 ((rescaleChunk 3).facts 0 V) 1117
      (rs3_facts3 V) (rs3_cond V) :=
  (((rs3_piece0 L g V).comp (rs3_piece1 L g V)).comp (rs3_piece2 L g V)).comp
    (rs3_piece3 L g V)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

-- domain: valid-rows
public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof

/-- A clean scalar holding a finite single-precision value. -/
@[expose]
def OkF (v : Value) (x : ℝ) : Prop := V5.Core.Clean v ∧ valFloat .f32 v = .ok x

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof

/-- The consecutive registers containing one chunk of rescaled values. -/
@[expose]
def mulFacts (out : Nat) (x : Nat → ℝ) (s : ℝ) (n : Nat) : List (Nat × Value) :=
  (List.range n).map fun j => (out + j, .float .f32 (x j * s))

private theorem rescaleProduct_ne_factor (c : Fin 4) (j : Nat) :
    (rescaleChunk c.val).product j + 1 ≠ RescaleChunk.factor := by
  fin_cases c <;> simp [rescaleChunk, RescaleChunk.product, RescaleChunk.factor]
  all_goals first | omega | split <;> omega

private theorem rescaleProduct (c : Fin 4) {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk c.val).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s)
    (j : Nat) (hj : j < 32) :
    (rescaleChunk c.val).multiply V j =
      .ok (.pair (.float .f32 (x (2 * j) * s)) (.float .f32 (x (2 * j + 1) * s))) := by
  let lo := V ((rescaleChunk c.val).input + 2 * j)
  let hi := V ((rescaleChunk c.val).input + 2 * j + 1)
  let factor := V RescaleChunk.factor
  let p := (rescaleChunk c.val).product j + 1
  let q := RescaleChunk.factor
  have hlo : OkF lo (x (2 * j)) := hX (2 * j) (by omega)
  have hhi : OkF hi (x (2 * j + 1)) := by
    simpa only [hi, Nat.add_assoc] using hX (2 * j + 1) (by omega)
  have hfactor0 : valFloat .f32 (splitValue 64 factor).1 = .ok s := hs0
  have hfactor1 : valFloat .f32 (splitValue 64 factor).2 = .ok s := hs1
  have hjn := split_join_clean hlo.1 hhi.1
  have hne : (q == p) = false := beq_false_of_ne (rescaleProduct_ne_factor c j).symm
  have hp : lk [p, q] [joinValue lo hi, factor] p = joinValue lo hi := by simp [lk]
  have hq : lk [p, q] [joinValue lo hi, factor] q = factor := by simp [lk, List.lookup, hne]
  change fF mul2NL [.reg p, .reg q] [joinValue lo hi, factor] = _
  simp only [fF, regsOf, regOf, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.append_nil, List.map_cons, List.map_nil, fOpnd, hp, hq, mul2NL]
  have he : idealVal mul2NI [joinValue lo hi, factor] =
      some (.ok (.pair (.float .f32 (x (2 * j) * s)) (.float .f32 (x (2 * j + 1) * s)))) := by
    change V5.Step.idealPair Assumption.mulEReal (joinValue lo hi) factor = _
    simp only [V5.Step.idealPair, V5.Step.readPairV, hjn, V5.Step.readEReal_of_valFloat hlo.2,
      V5.Step.readEReal_of_valFloat hhi.2, V5.Step.readEReal_of_valFloat hfactor0,
      V5.Step.readEReal_of_valFloat hfactor1, Assumption.bindRead, V5.Step.mulEReal_coe,
      V5.Step.erealValue_coe, V5.Core.f32, pure, Except.pure]
  rw [floatE, he]
  rfl

private theorem rescaleValues (c : Fin 4) {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk c.val).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s) :
    (rescaleChunk c.val).facts 4 V = mulFacts (rescaleChunk c.val).output x s 64 := by
  let layout := rescaleChunk c.val
  change (List.range 64).map (fun i => (layout.output + i, layout.result V i)) =
    (List.range 64).map (fun i => (layout.output + i, .float .f32 (x i * s)))
  apply List.map_congr_left
  intro i hi
  have hil := List.mem_range.mp hi
  have hm := rescaleProduct c hX hs0 hs1 (i / 2) (by omega)
  congr 1
  unfold RescaleChunk.result
  rw [hm]
  by_cases h : i % 2 = 0
  · have he : 2 * (i / 2) = i := by omega
    simp only [okVal, splitValue, h, ↓reduceIte, he]
  · have he : 2 * (i / 2) + 1 = i := by omega
    simp only [okVal, splitValue, h, ↓reduceIte, he]

private theorem rescalePair_cond (c : Fin 4) {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk c.val).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s)
    (j : Nat) (hj : j < 32) :
    let layout := rescaleChunk c.val
    let product := layout.multiply V j
    let v := okVal (.bits 32 0) product
    let parts := splitValue 64 v
    ((V (layout.input + 2 * j)).bytes = 4 ∧ (V (layout.input + 2 * j + 1)).bytes = 4) ∧
      (∃ w, product = .ok w) ∧ (v.bytes = 8 ∧ parts.1.bytes = 4 ∧ parts.2.bytes = 4) := by
  have hm := rescaleProduct c hX hs0 hs1 j hj
  have lo := (hX (2 * j) (by omega)).1.1
  have hi := (hX (2 * j + 1) (by omega)).1.1
  refine ⟨⟨lo, by simpa only [Nat.add_assoc] using hi⟩, ⟨_, hm⟩, ?_⟩
  rw [hm]
  exact ⟨rfl, rfl, rfl⟩

/-- Collect the pair conditions at the certified checkpoint. -/
local macro "rescale_piece" c:num p:num hX:ident hs0:ident hs1:ident : tactic =>
  `(tactic|(
    have pair (i : Nat) (hi : i < 8) :=
      rescalePair_cond $c $hX $hs0 $hs1 (8 * ($p : Nat) + i) (by omega)
    have w0 := pair 0 (by decide)
    have w1 := pair 1 (by decide)
    have w2 := pair 2 (by decide)
    have w3 := pair 3 (by decide)
    have w4 := pair 4 (by decide)
    have w5 := pair 5 (by decide)
    have w6 := pair 6 (by decide)
    have w7 := pair 7 (by decide)
    exact ⟨w0.1, w0.2.1, w0.2.2, w1.1, w1.2.1, w1.2.2,
      w2.1, w2.2.1, w2.2.2, w3.1, w3.2.1, w3.2.2,
      w4.1, w4.2.1, w4.2.2, w5.1, w5.2.1, w5.2.2,
      w6.1, w6.2.1, w6.2.2, w7.1, w7.2.1, w7.2.2, trivial⟩
  ))

private theorem rescalePiece00 {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk 0).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s) :
    windowCond (lookupD ((rescaleChunk 0).facts 0 V)) ((rescaleChunk 0).items 0 8) := by
  rescale_piece 0 0 hX hs0 hs1

private theorem rescalePiece01 {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk 0).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s) :
    windowCond (lookupD ((rescaleChunk 0).facts 1 V)) ((rescaleChunk 0).items 8 8) := by
  rescale_piece 0 1 hX hs0 hs1

private theorem rescalePiece02 {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk 0).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s) :
    windowCond (lookupD ((rescaleChunk 0).facts 2 V)) ((rescaleChunk 0).items 16 8) := by
  rescale_piece 0 2 hX hs0 hs1

private theorem rescalePiece03 {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk 0).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s) :
    windowCond (lookupD ((rescaleChunk 0).facts 3 V)) ((rescaleChunk 0).items 24 8) := by
  rescale_piece 0 3 hX hs0 hs1

theorem rs0_vals {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk 0).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s) :
    rs0_cond V ∧ rs0_facts3 V = mulFacts (rescaleChunk 0).output x s 64 :=
  ⟨⟨⟨⟨rescalePiece00 hX hs0 hs1, rescalePiece01 hX hs0 hs1⟩,
    rescalePiece02 hX hs0 hs1⟩, rescalePiece03 hX hs0 hs1⟩, rescaleValues 0 hX hs0 hs1⟩

private theorem rescalePiece10 {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk 1).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s) :
    windowCond (lookupD ((rescaleChunk 1).facts 0 V)) ((rescaleChunk 1).items 0 8) := by
  rescale_piece 1 0 hX hs0 hs1

private theorem rescalePiece11 {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk 1).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s) :
    windowCond (lookupD ((rescaleChunk 1).facts 1 V)) ((rescaleChunk 1).items 8 8) := by
  rescale_piece 1 1 hX hs0 hs1

private theorem rescalePiece12 {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk 1).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s) :
    windowCond (lookupD ((rescaleChunk 1).facts 2 V)) ((rescaleChunk 1).items 16 8) := by
  rescale_piece 1 2 hX hs0 hs1

private theorem rescalePiece13 {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk 1).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s) :
    windowCond (lookupD ((rescaleChunk 1).facts 3 V)) ((rescaleChunk 1).items 24 8) := by
  rescale_piece 1 3 hX hs0 hs1

theorem rs1_vals {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk 1).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s) :
    rs1_cond V ∧ rs1_facts3 V = mulFacts (rescaleChunk 1).output x s 64 :=
  ⟨⟨⟨⟨rescalePiece10 hX hs0 hs1, rescalePiece11 hX hs0 hs1⟩,
    rescalePiece12 hX hs0 hs1⟩, rescalePiece13 hX hs0 hs1⟩, rescaleValues 1 hX hs0 hs1⟩

private theorem rescalePiece20 {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk 2).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s) :
    windowCond (lookupD ((rescaleChunk 2).facts 0 V)) ((rescaleChunk 2).items 0 8) := by
  rescale_piece 2 0 hX hs0 hs1

private theorem rescalePiece21 {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk 2).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s) :
    windowCond (lookupD ((rescaleChunk 2).facts 1 V)) ((rescaleChunk 2).items 8 8) := by
  rescale_piece 2 1 hX hs0 hs1

private theorem rescalePiece22 {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk 2).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s) :
    windowCond (lookupD ((rescaleChunk 2).facts 2 V)) ((rescaleChunk 2).items 16 8) := by
  rescale_piece 2 2 hX hs0 hs1

private theorem rescalePiece23 {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk 2).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s) :
    windowCond (lookupD ((rescaleChunk 2).facts 3 V)) ((rescaleChunk 2).items 24 8) := by
  rescale_piece 2 3 hX hs0 hs1

theorem rs2_vals {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk 2).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s) :
    rs2_cond V ∧ rs2_facts3 V = mulFacts (rescaleChunk 2).output x s 64 :=
  ⟨⟨⟨⟨rescalePiece20 hX hs0 hs1, rescalePiece21 hX hs0 hs1⟩,
    rescalePiece22 hX hs0 hs1⟩, rescalePiece23 hX hs0 hs1⟩, rescaleValues 2 hX hs0 hs1⟩

private theorem rescalePiece30 {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk 3).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s) :
    windowCond (lookupD ((rescaleChunk 3).facts 0 V)) ((rescaleChunk 3).items 0 8) := by
  rescale_piece 3 0 hX hs0 hs1

private theorem rescalePiece31 {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk 3).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s) :
    windowCond (lookupD ((rescaleChunk 3).facts 1 V)) ((rescaleChunk 3).items 8 8) := by
  rescale_piece 3 1 hX hs0 hs1

private theorem rescalePiece32 {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk 3).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s) :
    windowCond (lookupD ((rescaleChunk 3).facts 2 V)) ((rescaleChunk 3).items 16 8) := by
  rescale_piece 3 2 hX hs0 hs1

private theorem rescalePiece33 {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk 3).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s) :
    windowCond (lookupD ((rescaleChunk 3).facts 3 V)) ((rescaleChunk 3).items 24 8) := by
  rescale_piece 3 3 hX hs0 hs1

theorem rs3_vals {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ i < 64, OkF (V ((rescaleChunk 3).input + i)) (x i))
    (hs0 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V RescaleChunk.factor)).2 = .ok s) :
    rs3_cond V ∧ rs3_facts3 V = mulFacts (rescaleChunk 3).output x s 64 :=
  ⟨⟨⟨⟨rescalePiece30 hX hs0 hs1, rescalePiece31 hX hs0 hs1⟩,
    rescalePiece32 hX hs0 hs1⟩, rescalePiece33 hX hs0 hs1⟩, rescaleValues 3 hX hs0 hs1⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof PTX.Assumption

noncomputable section

/-- The peer exchange widens four scores, arranges the two pairs, then packs them for a store.
The eight windows share this sequence with disjoint source and temporary registers. -/
@[expose]
def peerPackOp (temp dst : Nat) : Op :=
  .move ⟨.pack, .int .b 128, [some dst], [.reg (temp + 6), .reg (temp + 7)]⟩

@[expose]
def peerPackItems (src temp dst : Nat) : List WindowStep :=
  let finish := peerPackOp temp dst
  [.fn (extOp temp [src + 3]) temp [src + 3] extE,
    .fn (upOp (temp + 1) [temp]) (temp + 1) [temp] (upperE (temp + 1) [temp]),
    .fn (extOp (temp + 2) [src + 2]) (temp + 2) [src + 2] extE,
    .fn (extOp (temp + 3) [src + 1]) (temp + 3) [src + 1] extE,
    .fn (upOp (temp + 4) [temp + 3]) (temp + 4) [temp + 3]
      (upperE (temp + 4) [temp + 3]),
    .fn (extOp (temp + 5) [src]) (temp + 5) [src] extE,
    .fn (mgOp (temp + 6) [temp + 4, temp + 5]) (temp + 6) [temp + 4, temp + 5]
      (mergeE (temp + 6) [temp + 4, temp + 5]),
    .fn (mgOp (temp + 7) [temp + 2, temp + 1]) (temp + 7) [temp + 2, temp + 1]
      (mergeE (temp + 7) [temp + 2, temp + 1]),
    .fn finish dst [temp + 6, temp + 7] (coreF finish [temp + 6, temp + 7])]

@[expose]
def peerPackInputs (src : Nat) (V : Nat → Value) : List (Nat × Value) :=
  [(src, V src), (src + 1, V (src + 1)), (src + 2, V (src + 2)), (src + 3, V (src + 3))]

-- The local reading of the 128-bit pack, including Core's fallback on malformed operands.
@[expose]
def peerPackValue (src temp dst : Nat) (V : Nat → Value) : Value :=
  let extend (v : Value) := okVal (.bits 32 0) (extE [v])
  let raise (d a : Nat) (v : Value) := okVal (.bits 32 0) (upperE d [a] [extend v])
  let lo := okVal (.bits 32 0) (mergeE (temp + 6) [temp + 4, temp + 5]
    [raise (temp + 4) (temp + 3) (V (src + 1)), extend (V src)])
  let hi := okVal (.bits 32 0) (mergeE (temp + 7) [temp + 2, temp + 1]
    [extend (V (src + 2)), raise (temp + 1) temp (V (src + 3))])
  okVal (.bits 32 0) (coreF (peerPackOp temp dst) [temp + 6, temp + 7] [lo, hi])

@[expose]
def peerPackOutputs (src temp dst : Nat) (V : Nat → Value) : List (Nat × Value) :=
  [(dst, peerPackValue src temp dst V)]

@[expose]
def pk394_items0 : List WindowStep := peerPackItems 2886 3177 4031

@[expose]
def pk394_facts0 (V : Nat → Value) : List (Nat × Value) := peerPackInputs 2886 V

@[expose]
def pk394_facts1 (V : Nat → Value) : List (Nat × Value) := peerPackOutputs 2886 3177 4031 V

@[expose]
def pk394_cond (V : Nat → Value) : Prop :=
  windowCond (lookupD (pk394_facts0 V)) pk394_items0

theorem pk394_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 9 394 (pk394_facts0 V) 403
      (pk394_facts1 V) (pk394_cond V) :=
  certifiedWindow (items := pk394_items0)
    (checkCodeSubpath Paths0.path_entry_66_ok 104 9)
    ⟨⟨w0SegFree 394, rule_ext 394 rfl⟩,
      ⟨w0SegFree 395, rule_upper 395 rfl⟩,
      ⟨w0SegFree 396, rule_ext 396 rfl⟩,
      ⟨w0SegFree 397, rule_ext 397 rfl⟩,
      ⟨w0SegFree 398, rule_upper 398 rfl⟩,
      ⟨w0SegFree 399, rule_ext 399 rfl⟩,
      ⟨w0SegFree 400, rule_merge 400 rfl⟩,
      ⟨w0SegFree 401, rule_merge 401 rfl⟩,
      ⟨w0SegFree 402, rule_corePack 402 (by decide) rfl⟩,
      trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def pk404_items0 : List WindowStep := peerPackItems 2890 3185 4032

@[expose]
def pk404_facts0 (V : Nat → Value) : List (Nat × Value) := peerPackInputs 2890 V

@[expose]
def pk404_facts1 (V : Nat → Value) : List (Nat × Value) := peerPackOutputs 2890 3185 4032 V

@[expose]
def pk404_cond (V : Nat → Value) : Prop :=
  windowCond (lookupD (pk404_facts0 V)) pk404_items0

theorem pk404_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 9 404 (pk404_facts0 V) 413
      (pk404_facts1 V) (pk404_cond V) :=
  certifiedWindow (items := pk404_items0)
    Paths0.path_entry_67_ok
    ⟨⟨w0SegFree 404, rule_ext 404 rfl⟩,
      ⟨w0SegFree 405, rule_upper 405 rfl⟩,
      ⟨w0SegFree 406, rule_ext 406 rfl⟩,
      ⟨w0SegFree 407, rule_ext 407 rfl⟩,
      ⟨w0SegFree 408, rule_upper 408 rfl⟩,
      ⟨w0SegFree 409, rule_ext 409 rfl⟩,
      ⟨w0SegFree 410, rule_merge 410 rfl⟩,
      ⟨w0SegFree 411, rule_merge 411 rfl⟩,
      ⟨w0SegFree 412, rule_corePack 412 (by decide) rfl⟩,
      trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def pk414_items0 : List WindowStep := peerPackItems 2894 3193 4033

@[expose]
def pk414_facts0 (V : Nat → Value) : List (Nat × Value) := peerPackInputs 2894 V

@[expose]
def pk414_facts1 (V : Nat → Value) : List (Nat × Value) := peerPackOutputs 2894 3193 4033 V

@[expose]
def pk414_cond (V : Nat → Value) : Prop :=
  windowCond (lookupD (pk414_facts0 V)) pk414_items0

theorem pk414_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 9 414 (pk414_facts0 V) 423
      (pk414_facts1 V) (pk414_cond V) :=
  certifiedWindow (items := pk414_items0)
    Paths0.path_entry_68_ok
    ⟨⟨w0SegFree 414, rule_ext 414 rfl⟩,
      ⟨w0SegFree 415, rule_upper 415 rfl⟩,
      ⟨w0SegFree 416, rule_ext 416 rfl⟩,
      ⟨w0SegFree 417, rule_ext 417 rfl⟩,
      ⟨w0SegFree 418, rule_upper 418 rfl⟩,
      ⟨w0SegFree 419, rule_ext 419 rfl⟩,
      ⟨w0SegFree 420, rule_merge 420 rfl⟩,
      ⟨w0SegFree 421, rule_merge 421 rfl⟩,
      ⟨w0SegFree 422, rule_corePack 422 (by decide) rfl⟩,
      trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def pk424_items0 : List WindowStep := peerPackItems 2898 3201 4034

@[expose]
def pk424_facts0 (V : Nat → Value) : List (Nat × Value) := peerPackInputs 2898 V

@[expose]
def pk424_facts1 (V : Nat → Value) : List (Nat × Value) := peerPackOutputs 2898 3201 4034 V

@[expose]
def pk424_cond (V : Nat → Value) : Prop :=
  windowCond (lookupD (pk424_facts0 V)) pk424_items0

theorem pk424_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 9 424 (pk424_facts0 V) 433
      (pk424_facts1 V) (pk424_cond V) :=
  certifiedWindow (items := pk424_items0)
    Paths0.path_entry_69_ok
    ⟨⟨w0SegFree 424, rule_ext 424 rfl⟩,
      ⟨w0SegFree 425, rule_upper 425 rfl⟩,
      ⟨w0SegFree 426, rule_ext 426 rfl⟩,
      ⟨w0SegFree 427, rule_ext 427 rfl⟩,
      ⟨w0SegFree 428, rule_upper 428 rfl⟩,
      ⟨w0SegFree 429, rule_ext 429 rfl⟩,
      ⟨w0SegFree 430, rule_merge 430 rfl⟩,
      ⟨w0SegFree 431, rule_merge 431 rfl⟩,
      ⟨w0SegFree 432, rule_corePack 432 (by decide) rfl⟩,
      trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def pk434_items0 : List WindowStep := peerPackItems 2902 3209 4035

@[expose]
def pk434_facts0 (V : Nat → Value) : List (Nat × Value) := peerPackInputs 2902 V

@[expose]
def pk434_facts1 (V : Nat → Value) : List (Nat × Value) := peerPackOutputs 2902 3209 4035 V

@[expose]
def pk434_cond (V : Nat → Value) : Prop :=
  windowCond (lookupD (pk434_facts0 V)) pk434_items0

theorem pk434_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 9 434 (pk434_facts0 V) 443
      (pk434_facts1 V) (pk434_cond V) :=
  certifiedWindow (items := pk434_items0)
    Paths0.path_entry_70_ok
    ⟨⟨w0SegFree 434, rule_ext 434 rfl⟩,
      ⟨w0SegFree 435, rule_upper 435 rfl⟩,
      ⟨w0SegFree 436, rule_ext 436 rfl⟩,
      ⟨w0SegFree 437, rule_ext 437 rfl⟩,
      ⟨w0SegFree 438, rule_upper 438 rfl⟩,
      ⟨w0SegFree 439, rule_ext 439 rfl⟩,
      ⟨w0SegFree 440, rule_merge 440 rfl⟩,
      ⟨w0SegFree 441, rule_merge 441 rfl⟩,
      ⟨w0SegFree 442, rule_corePack 442 (by decide) rfl⟩,
      trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def pk444_items0 : List WindowStep := peerPackItems 2906 3217 4036

@[expose]
def pk444_facts0 (V : Nat → Value) : List (Nat × Value) := peerPackInputs 2906 V

@[expose]
def pk444_facts1 (V : Nat → Value) : List (Nat × Value) := peerPackOutputs 2906 3217 4036 V

@[expose]
def pk444_cond (V : Nat → Value) : Prop :=
  windowCond (lookupD (pk444_facts0 V)) pk444_items0

theorem pk444_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 9 444 (pk444_facts0 V) 453
      (pk444_facts1 V) (pk444_cond V) :=
  certifiedWindow (items := pk444_items0)
    Paths0.path_entry_71_ok
    ⟨⟨w0SegFree 444, rule_ext 444 rfl⟩,
      ⟨w0SegFree 445, rule_upper 445 rfl⟩,
      ⟨w0SegFree 446, rule_ext 446 rfl⟩,
      ⟨w0SegFree 447, rule_ext 447 rfl⟩,
      ⟨w0SegFree 448, rule_upper 448 rfl⟩,
      ⟨w0SegFree 449, rule_ext 449 rfl⟩,
      ⟨w0SegFree 450, rule_merge 450 rfl⟩,
      ⟨w0SegFree 451, rule_merge 451 rfl⟩,
      ⟨w0SegFree 452, rule_corePack 452 (by decide) rfl⟩,
      trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def pk454_items0 : List WindowStep := peerPackItems 2910 3225 4037

@[expose]
def pk454_facts0 (V : Nat → Value) : List (Nat × Value) := peerPackInputs 2910 V

@[expose]
def pk454_facts1 (V : Nat → Value) : List (Nat × Value) := peerPackOutputs 2910 3225 4037 V

@[expose]
def pk454_cond (V : Nat → Value) : Prop :=
  windowCond (lookupD (pk454_facts0 V)) pk454_items0

theorem pk454_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 9 454 (pk454_facts0 V) 463
      (pk454_facts1 V) (pk454_cond V) :=
  certifiedWindow (items := pk454_items0)
    Paths0.path_entry_72_ok
    ⟨⟨w0SegFree 454, rule_ext 454 rfl⟩,
      ⟨w0SegFree 455, rule_upper 455 rfl⟩,
      ⟨w0SegFree 456, rule_ext 456 rfl⟩,
      ⟨w0SegFree 457, rule_ext 457 rfl⟩,
      ⟨w0SegFree 458, rule_upper 458 rfl⟩,
      ⟨w0SegFree 459, rule_ext 459 rfl⟩,
      ⟨w0SegFree 460, rule_merge 460 rfl⟩,
      ⟨w0SegFree 461, rule_merge 461 rfl⟩,
      ⟨w0SegFree 462, rule_corePack 462 (by decide) rfl⟩,
      trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def pk464_items0 : List WindowStep := peerPackItems 2914 3233 4038

@[expose]
def pk464_facts0 (V : Nat → Value) : List (Nat × Value) := peerPackInputs 2914 V

@[expose]
def pk464_facts1 (V : Nat → Value) : List (Nat × Value) := peerPackOutputs 2914 3233 4038 V

@[expose]
def pk464_cond (V : Nat → Value) : Prop :=
  windowCond (lookupD (pk464_facts0 V)) pk464_items0

theorem pk464_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 9 464 (pk464_facts0 V) 473
      (pk464_facts1 V) (pk464_cond V) :=
  certifiedWindow (items := pk464_items0)
    Paths0.path_entry_73_ok
    ⟨⟨w0SegFree 464, rule_ext 464 rfl⟩,
      ⟨w0SegFree 465, rule_upper 465 rfl⟩,
      ⟨w0SegFree 466, rule_ext 466 rfl⟩,
      ⟨w0SegFree 467, rule_ext 467 rfl⟩,
      ⟨w0SegFree 468, rule_upper 468 rfl⟩,
      ⟨w0SegFree 469, rule_ext 469 rfl⟩,
      ⟨w0SegFree 470, rule_merge 470 rfl⟩,
      ⟨w0SegFree 471, rule_merge 471 rfl⟩,
      ⟨w0SegFree 472, rule_corePack 472 (by decide) rfl⟩,
      trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

/-! ## `pk474`: pcs 474–474 -/

@[expose]
def pk474_op474 : Op :=
  PTX.Op.move
      { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 997],
        srcs := [PTX.Opnd.imm 64] }
@[expose]
def pk474_v474 (_V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF pk474_op474 [] [])

/-- The facts at pc 474. -/
@[expose]
def pk474_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (996, V 996)
]

/-- The facts at pc 475. -/
@[expose]
def pk474_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (996, V 996),
  (997, pk474_v474 V)
]

@[expose]
def pk474_items0 : List WindowStep := [
  .fn pk474_op474 997 [] (coreF pk474_op474 [])
]

theorem pk474_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel
        Assumptions.all L g 1 474 (pk474_facts0 V) 475
      (pk474_facts1 V) (windowCond (lookupD (pk474_facts0 V)) pk474_items0) :=
  certifiedWindow (items := pk474_items0)
    Paths0.path_entry_74_ok
    ⟨⟨w0SegFree 474, rule_coreMov 474 rfl rfl⟩,
     trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

/-- The condition of `pk474`: each piece's outcomes are no fault. -/
@[expose]
def pk474_cond (V : Nat → Value) : Prop :=
  windowCond (lookupD (pk474_facts0 V)) pk474_items0

theorem pk474_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel
        Assumptions.all L g 1 474 (pk474_facts0 V) 475
      (pk474_facts1 V) (pk474_cond V) :=
  pk474_piece0 L g V

/-! ## `pk476`: pcs 476–476 -/

@[expose]
def pk476_v476 (V : Nat → Value) : Value :=
  joinValue (V 1009) (V 1010)

/-- The facts at pc 476. -/
@[expose]
def pk476_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1009, V 1009),
  (1010, V 1010)
]

/-- The facts at pc 477. -/
@[expose]
def pk476_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3145, pk476_v476 V)
]

@[expose]
def pk476_items0 : List WindowStep := [
  .base (.pack 3145 1009 1010)
]

theorem pk476_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel
        Assumptions.all L g 1 476 (pk476_facts0 V) 477
      (pk476_facts1 V) (windowCond (lookupD (pk476_facts0 V)) pk476_items0) :=
  certifiedWindow (items := pk476_items0)
    Paths0.path_entry_75_ok
    ⟨⟨w0SegFree 476,
          rule_pack 476⟩,
     trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

/-- The condition of `pk476`: each piece's outcomes are no fault. -/
@[expose]
def pk476_cond (V : Nat → Value) : Prop :=
  windowCond (lookupD (pk476_facts0 V)) pk476_items0

theorem pk476_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel
        Assumptions.all L g 1 476 (pk476_facts0 V) 477
      (pk476_facts1 V) (pk476_cond V) :=
  pk476_piece0 L g V

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen
open PTX PTX.Proof PTX.Assumption PTX.V5.Cert

noncomputable section

/-! ## `pw`: pcs 586–703 -/

@[expose]
def pw_op593 : Op :=
  (Paths1.path_entry_89[7]'(by decide)).2.op
@[expose]
def pw_v586 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (((Wg0.fF (Wg0.negL true) [(.reg 2950)])) [V 2950])
@[expose]
def pw_v587 (V : Nat → Value) : Value :=
  joinValue (pw_v586 V) (pw_v586 V)
@[expose]
def pw_v588 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (fma2E (V 3242) (V 3243) (pw_v587 V))
@[expose]
def pw_v589_0 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v588 V)).1
@[expose]
def pw_v589_1 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v588 V)).2
@[expose]
def pw_v590 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v589_0 V))
@[expose]
def pw_v591 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v589_1 V))
@[expose]
def pw_v592 (V : Nat → Value) : Value :=
  joinValue (pw_v590 V) (pw_v591 V)
@[expose]
def pw_v593 (_V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF pw_op593 [] [])
@[expose]
def pw_v594 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (((Wg0.fF Wg0.add2NL [(.reg 3244), (.reg 3245)])) [pw_v593 V, pw_v592 V])
@[expose]
def pw_v595 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE [pw_v591 V, pw_v590 V])
@[expose]
def pw_v596 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (fma2E (V 3247) (V 3243) (pw_v587 V))
@[expose]
def pw_v597_0 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v596 V)).1
@[expose]
def pw_v597_1 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v596 V)).2
@[expose]
def pw_v598 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v597_0 V))
@[expose]
def pw_v599 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v597_1 V))
@[expose]
def pw_v600 (V : Nat → Value) : Value :=
  joinValue (pw_v598 V) (pw_v599 V)
@[expose]
def pw_v601 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (((Wg0.fF Wg0.add2NL [(.reg 3249), (.reg 3250)])) [pw_v594 V, pw_v600 V])
@[expose]
def pw_v602 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE [pw_v599 V, pw_v598 V])
@[expose]
def pw_v603 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (fma2E (V 3252) (V 3243) (pw_v587 V))
@[expose]
def pw_v604_0 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v603 V)).1
@[expose]
def pw_v604_1 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v603 V)).2
@[expose]
def pw_v605 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v604_0 V))
@[expose]
def pw_v606 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v604_1 V))
@[expose]
def pw_v607 (V : Nat → Value) : Value :=
  joinValue (pw_v605 V) (pw_v606 V)
@[expose]
def pw_v608 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (((Wg0.fF Wg0.add2NL [(.reg 3253), (.reg 3254)])) [pw_v601 V, pw_v607 V])
@[expose]
def pw_v609 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE [pw_v606 V, pw_v605 V])
@[expose]
def pw_v610 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (fma2E (V 3256) (V 3243) (pw_v587 V))
@[expose]
def pw_v611_0 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v610 V)).1
@[expose]
def pw_v611_1 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v610 V)).2
@[expose]
def pw_v612 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v611_0 V))
@[expose]
def pw_v613 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v611_1 V))
@[expose]
def pw_v614 (V : Nat → Value) : Value :=
  joinValue (pw_v612 V) (pw_v613 V)
@[expose]
def pw_v615 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (((Wg0.fF Wg0.add2NL [(.reg 3257), (.reg 3258)])) [pw_v608 V, pw_v614 V])
@[expose]
def pw_v616 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE [pw_v613 V, pw_v612 V])
@[expose]
def pw_v617 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (fma2E (V 3260) (V 3243) (pw_v587 V))
@[expose]
def pw_v618_0 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v617 V)).1
@[expose]
def pw_v618_1 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v617 V)).2
@[expose]
def pw_v619 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v618_0 V))
@[expose]
def pw_v620 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v618_1 V))
@[expose]
def pw_v621 (V : Nat → Value) : Value :=
  joinValue (pw_v619 V) (pw_v620 V)
@[expose]
def pw_v622 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (((Wg0.fF Wg0.add2NL [(.reg 3261), (.reg 3262)])) [pw_v615 V, pw_v621 V])
@[expose]
def pw_v623 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE [pw_v620 V, pw_v619 V])
@[expose]
def pw_v624 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (fma2E (V 3264) (V 3243) (pw_v587 V))
@[expose]
def pw_v625_0 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v624 V)).1
@[expose]
def pw_v625_1 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v624 V)).2
@[expose]
def pw_v626 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v625_0 V))
@[expose]
def pw_v627 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v625_1 V))
@[expose]
def pw_v628 (V : Nat → Value) : Value :=
  joinValue (pw_v626 V) (pw_v627 V)
@[expose]
def pw_v629 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (((Wg0.fF Wg0.add2NL [(.reg 3265), (.reg 3266)])) [pw_v622 V, pw_v628 V])
@[expose]
def pw_v630 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE [pw_v627 V, pw_v626 V])
@[expose]
def pw_v631 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (fma2E (V 3268) (V 3243) (pw_v587 V))
@[expose]
def pw_v632_0 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v631 V)).1
@[expose]
def pw_v632_1 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v631 V)).2
@[expose]
def pw_v633 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v632_0 V))
@[expose]
def pw_v634 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v632_1 V))
@[expose]
def pw_v635 (V : Nat → Value) : Value :=
  joinValue (pw_v633 V) (pw_v634 V)
@[expose]
def pw_v636 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (((Wg0.fF Wg0.add2NL [(.reg 3269), (.reg 3270)])) [pw_v629 V, pw_v635 V])
@[expose]
def pw_v637 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE [pw_v634 V, pw_v633 V])
@[expose]
def pw_v638 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (fma2E (V 3272) (V 3243) (pw_v587 V))
@[expose]
def pw_v639_0 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v638 V)).1
@[expose]
def pw_v639_1 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v638 V)).2
@[expose]
def pw_v640 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v639_0 V))
@[expose]
def pw_v641 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v639_1 V))
@[expose]
def pw_v642 (V : Nat → Value) : Value :=
  joinValue (pw_v640 V) (pw_v641 V)
@[expose]
def pw_v643 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (((Wg0.fF Wg0.add2NL [(.reg 3273), (.reg 3274)])) [pw_v636 V, pw_v642 V])
@[expose]
def pw_v644 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE [pw_v641 V, pw_v640 V])
@[expose]
def pw_v645 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (fma2E (V 3276) (V 3243) (pw_v587 V))
@[expose]
def pw_v646_0 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v645 V)).1
@[expose]
def pw_v646_1 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v645 V)).2
@[expose]
def pw_v647 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v646_0 V))
@[expose]
def pw_v648 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v646_1 V))
@[expose]
def pw_v649 (V : Nat → Value) : Value :=
  joinValue (pw_v647 V) (pw_v648 V)
@[expose]
def pw_v650 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (((Wg0.fF Wg0.add2NL [(.reg 3277), (.reg 3278)])) [pw_v643 V, pw_v649 V])
@[expose]
def pw_v651 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE [pw_v648 V, pw_v647 V])
@[expose]
def pw_v652 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (fma2E (V 3280) (V 3243) (pw_v587 V))
@[expose]
def pw_v653_0 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v652 V)).1
@[expose]
def pw_v653_1 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v652 V)).2
@[expose]
def pw_v654 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v653_0 V))
@[expose]
def pw_v655 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v653_1 V))
@[expose]
def pw_v656 (V : Nat → Value) : Value :=
  joinValue (pw_v654 V) (pw_v655 V)
@[expose]
def pw_v657 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (((Wg0.fF Wg0.add2NL [(.reg 3281), (.reg 3282)])) [pw_v650 V, pw_v656 V])
@[expose]
def pw_v658 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE [pw_v655 V, pw_v654 V])
@[expose]
def pw_v659 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (fma2E (V 3284) (V 3243) (pw_v587 V))
@[expose]
def pw_v660_0 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v659 V)).1
@[expose]
def pw_v660_1 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v659 V)).2
@[expose]
def pw_v661 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v660_0 V))
@[expose]
def pw_v662 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v660_1 V))
@[expose]
def pw_v663 (V : Nat → Value) : Value :=
  joinValue (pw_v661 V) (pw_v662 V)
@[expose]
def pw_v664 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (((Wg0.fF Wg0.add2NL [(.reg 3285), (.reg 3286)])) [pw_v657 V, pw_v663 V])
@[expose]
def pw_v665 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE [pw_v662 V, pw_v661 V])
@[expose]
def pw_v666 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (fma2E (V 3288) (V 3243) (pw_v587 V))
@[expose]
def pw_v667_0 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v666 V)).1
@[expose]
def pw_v667_1 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v666 V)).2
@[expose]
def pw_v668 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v667_0 V))
@[expose]
def pw_v669 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v667_1 V))
@[expose]
def pw_v670 (V : Nat → Value) : Value :=
  joinValue (pw_v668 V) (pw_v669 V)
@[expose]
def pw_v671 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (((Wg0.fF Wg0.add2NL [(.reg 3289), (.reg 3290)])) [pw_v664 V, pw_v670 V])
@[expose]
def pw_v672 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE [pw_v669 V, pw_v668 V])
@[expose]
def pw_v673 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (fma2E (V 3292) (V 3243) (pw_v587 V))
@[expose]
def pw_v674_0 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v673 V)).1
@[expose]
def pw_v674_1 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v673 V)).2
@[expose]
def pw_v675 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v674_0 V))
@[expose]
def pw_v676 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v674_1 V))
@[expose]
def pw_v677 (V : Nat → Value) : Value :=
  joinValue (pw_v675 V) (pw_v676 V)
@[expose]
def pw_v678 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (((Wg0.fF Wg0.add2NL [(.reg 3293), (.reg 3294)])) [pw_v671 V, pw_v677 V])
@[expose]
def pw_v679 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE [pw_v676 V, pw_v675 V])
@[expose]
def pw_v680 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (fma2E (V 3296) (V 3243) (pw_v587 V))
@[expose]
def pw_v681_0 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v680 V)).1
@[expose]
def pw_v681_1 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v680 V)).2
@[expose]
def pw_v682 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v681_0 V))
@[expose]
def pw_v683 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v681_1 V))
@[expose]
def pw_v684 (V : Nat → Value) : Value :=
  joinValue (pw_v682 V) (pw_v683 V)
@[expose]
def pw_v685 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (((Wg0.fF Wg0.add2NL [(.reg 3297), (.reg 3298)])) [pw_v678 V, pw_v684 V])
@[expose]
def pw_v686 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE [pw_v683 V, pw_v682 V])
@[expose]
def pw_v687 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (fma2E (V 3300) (V 3243) (pw_v587 V))
@[expose]
def pw_v688_0 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v687 V)).1
@[expose]
def pw_v688_1 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v687 V)).2
@[expose]
def pw_v689 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v688_0 V))
@[expose]
def pw_v690 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v688_1 V))
@[expose]
def pw_v691 (V : Nat → Value) : Value :=
  joinValue (pw_v689 V) (pw_v690 V)
@[expose]
def pw_v692 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (((Wg0.fF Wg0.add2NL [(.reg 3301), (.reg 3302)])) [pw_v685 V, pw_v691 V])
@[expose]
def pw_v693 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE [pw_v690 V, pw_v689 V])
@[expose]
def pw_v694 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (fma2E (V 3304) (V 3243) (pw_v587 V))
@[expose]
def pw_v695_0 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v694 V)).1
@[expose]
def pw_v695_1 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v694 V)).2
@[expose]
def pw_v696 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v695_0 V))
@[expose]
def pw_v697 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (pw_v695_1 V))
@[expose]
def pw_v698 (V : Nat → Value) : Value :=
  joinValue (pw_v696 V) (pw_v697 V)
@[expose]
def pw_v699 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (((Wg0.fF Wg0.add2NL [(.reg 3306), (.reg 3307)])) [pw_v692 V, pw_v698 V])
@[expose]
def pw_v700_0 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v699 V)).1
@[expose]
def pw_v700_1 (V : Nat → Value) : Value :=
  (splitValue 64 (pw_v699 V)).2
@[expose]
def pw_v701 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE [pw_v697 V, pw_v696 V])
@[expose]
def pw_v702 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (addI true) [pw_v700_0 V, pw_v700_1 V])
@[expose]
def pw_v703 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (((Wg0.fF (floatE (fmaI .rn true)) [(.reg 2955),
            (.reg 2951), (.reg 1198)])) [V 2955, V 2951, pw_v702 V])

/-- The facts at pc 586. -/
@[expose]
def pw_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2950, V 2950),
  (2951, V 2951),
  (2955, V 2955),
  (3242, V 3242),
  (3243, V 3243),
  (3247, V 3247),
  (3252, V 3252),
  (3256, V 3256),
  (3260, V 3260),
  (3264, V 3264),
  (3268, V 3268),
  (3272, V 3272),
  (3276, V 3276),
  (3280, V 3280),
  (3284, V 3284),
  (3288, V 3288),
  (3292, V 3292),
  (3296, V 3296),
  (3300, V 3300),
  (3304, V 3304)
]

/-- The facts at pc 618. -/
@[expose]
def pw_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1115, pw_v595 V),
  (1118, pw_v602 V),
  (1121, pw_v609 V),
  (1124, pw_v616 V),
  (2951, V 2951),
  (2955, V 2955),
  (3243, V 3243),
  (3248, pw_v587 V),
  (3259, pw_v617 V),
  (3261, pw_v615 V),
  (3264, V 3264),
  (3268, V 3268),
  (3272, V 3272),
  (3276, V 3276),
  (3280, V 3280),
  (3284, V 3284),
  (3288, V 3288),
  (3292, V 3292),
  (3296, V 3296),
  (3300, V 3300),
  (3304, V 3304)
]

/-- The facts at pc 650. -/
@[expose]
def pw_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (1115, pw_v595 V),
  (1118, pw_v602 V),
  (1121, pw_v609 V),
  (1124, pw_v616 V),
  (1127, pw_v623 V),
  (1130, pw_v630 V),
  (1133, pw_v637 V),
  (1136, pw_v644 V),
  (1140, pw_v647 V),
  (1141, pw_v648 V),
  (2951, V 2951),
  (2955, V 2955),
  (3243, V 3243),
  (3248, pw_v587 V),
  (3277, pw_v643 V),
  (3278, pw_v649 V),
  (3280, V 3280),
  (3284, V 3284),
  (3288, V 3288),
  (3292, V 3292),
  (3296, V 3296),
  (3300, V 3300),
  (3304, V 3304)
]

/-- The facts at pc 682. -/
@[expose]
def pw_facts3 (V : Nat → Value) : List (Nat × Value) := [
  (1115, pw_v595 V),
  (1118, pw_v602 V),
  (1121, pw_v609 V),
  (1124, pw_v616 V),
  (1127, pw_v623 V),
  (1130, pw_v630 V),
  (1133, pw_v637 V),
  (1136, pw_v644 V),
  (1139, pw_v651 V),
  (1142, pw_v658 V),
  (1145, pw_v665 V),
  (1148, pw_v672 V),
  (1151, pw_v679 V),
  (1190, pw_v681_0 V),
  (1191, pw_v681_1 V),
  (2951, V 2951),
  (2955, V 2955),
  (3243, V 3243),
  (3248, pw_v587 V),
  (3297, pw_v678 V),
  (3300, V 3300),
  (3304, V 3304)
]

/-- The facts at pc 704. -/
@[expose]
def pw_facts4 (V : Nat → Value) : List (Nat × Value) := [
  (1115, pw_v595 V),
  (1118, pw_v602 V),
  (1121, pw_v609 V),
  (1124, pw_v616 V),
  (1127, pw_v623 V),
  (1130, pw_v630 V),
  (1133, pw_v637 V),
  (1136, pw_v644 V),
  (1139, pw_v651 V),
  (1142, pw_v658 V),
  (1145, pw_v665 V),
  (1148, pw_v672 V),
  (1151, pw_v679 V),
  (1154, pw_v686 V),
  (1157, pw_v693 V),
  (1160, pw_v701 V),
  (2955, pw_v703 V)
]

@[expose]
def pw_items0 : List WindowStep := [
  .fn ((Wg0.fOp (Wg0.negI true) 1163 [(.reg 2950)])) 1163 [2950]
      ((Wg0.fF (Wg0.negL true) [(.reg 2950)])),
  .base (.pack 3248 1163 1163),
  .base (.fma2 3241 3242 3243 3248),
  .base (.unpack 1164 1165 3241),
  .base (.ex2 true 1116 1164),
  .base (.ex2 true 1117 1165),
  .base (.pack 3245 1116 1117),
  .fn pw_op593 3244 [] (coreF pw_op593 []),
  .fn ((Wg0.fOp Wg0.add2NI 3249 [(.reg 3244), (.reg 3245)])) 3249 [3244, 3245]
      ((Wg0.fF Wg0.add2NL [(.reg 3244), (.reg 3245)])),
  .fn (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfOp 1115 [1117, 1116]) 1115 [1117,
      1116] PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE,
  .base (.fma2 3246 3247 3243 3248),
  .base (.unpack 1166 1167 3246),
  .base (.ex2 true 1119 1166),
  .base (.ex2 true 1120 1167),
  .base (.pack 3250 1119 1120),
  .fn ((Wg0.fOp Wg0.add2NI 3253 [(.reg 3249), (.reg 3250)])) 3253 [3249, 3250]
      ((Wg0.fF Wg0.add2NL [(.reg 3249), (.reg 3250)])),
  .fn (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfOp 1118 [1120, 1119]) 1118 [1120,
      1119] PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE,
  .base (.fma2 3251 3252 3243 3248),
  .base (.unpack 1168 1169 3251),
  .base (.ex2 true 1122 1168),
  .base (.ex2 true 1123 1169),
  .base (.pack 3254 1122 1123),
  .fn ((Wg0.fOp Wg0.add2NI 3257 [(.reg 3253), (.reg 3254)])) 3257 [3253, 3254]
      ((Wg0.fF Wg0.add2NL [(.reg 3253), (.reg 3254)])),
  .fn (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfOp 1121 [1123, 1122]) 1121 [1123,
      1122] PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE,
  .base (.fma2 3255 3256 3243 3248),
  .base (.unpack 1170 1171 3255),
  .base (.ex2 true 1125 1170),
  .base (.ex2 true 1126 1171),
  .base (.pack 3258 1125 1126),
  .fn ((Wg0.fOp Wg0.add2NI 3261 [(.reg 3257), (.reg 3258)])) 3261 [3257, 3258]
      ((Wg0.fF Wg0.add2NL [(.reg 3257), (.reg 3258)])),
  .fn (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfOp 1124 [1126, 1125]) 1124 [1126,
      1125] PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE,
  .base (.fma2 3259 3260 3243 3248)
]

theorem pw_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashMlaSparseDecodeH64.kernel
        PTX.Kernels.FlashMlaSparseDecodeH64.Assumptions.all L g 32 586 (pw_facts0 V) 618
      (pw_facts1 V) (windowCond (lookupD (pw_facts0 V)) pw_items0) :=
  certifiedWindow (items := pw_items0)
    (checkCodeSubpath Paths1.path_entry_89_ok 0 32)
    ⟨⟨w0SegFree 586,
          rule_negF 586 rfl rfl⟩,
     ⟨w0SegFree 587,
         rule_move 587 rfl⟩,
     ⟨w0SegFree 588,
         rule_w0 588 rfl⟩,
     ⟨w0SegFree 589,
         rule_move 589 rfl⟩,
     ⟨w0SegFree 590,
         rule_w0ex2 590 rfl⟩,
     ⟨w0SegFree 591,
         rule_w0ex2 591 rfl⟩,
     ⟨w0SegFree 592,
         rule_move 592 rfl⟩,
     ⟨w0SegFree 593, rule_coreMov 593 rfl rfl⟩,
     ⟨w0SegFree 594,
         rule_add2N 594 rfl⟩,
     ⟨w0SegFree 595,
         rule_bf 595 rfl⟩,
     ⟨w0SegFree 596,
         rule_w0 596 rfl⟩,
     ⟨w0SegFree 597,
         rule_move 597 rfl⟩,
     ⟨w0SegFree 598,
         rule_w0ex2 598 rfl⟩,
     ⟨w0SegFree 599,
         rule_w0ex2 599 rfl⟩,
     ⟨w0SegFree 600,
         rule_move 600 rfl⟩,
     ⟨w0SegFree 601,
         rule_add2N 601 rfl⟩,
     ⟨w0SegFree 602,
         rule_bf 602 rfl⟩,
     ⟨w0SegFree 603,
         rule_w0 603 rfl⟩,
     ⟨w0SegFree 604,
         rule_move 604 rfl⟩,
     ⟨w0SegFree 605,
         rule_w0ex2 605 rfl⟩,
     ⟨w0SegFree 606,
         rule_w0ex2 606 rfl⟩,
     ⟨w0SegFree 607,
         rule_move 607 rfl⟩,
     ⟨w0SegFree 608,
         rule_add2N 608 rfl⟩,
     ⟨w0SegFree 609,
         rule_bf 609 rfl⟩,
     ⟨w0SegFree 610,
         rule_w0 610 rfl⟩,
     ⟨w0SegFree 611,
         rule_move 611 rfl⟩,
     ⟨w0SegFree 612,
         rule_w0ex2 612 rfl⟩,
     ⟨w0SegFree 613,
         rule_w0ex2 613 rfl⟩,
     ⟨w0SegFree 614,
         rule_move 614 rfl⟩,
     ⟨w0SegFree 615,
         rule_add2N 615 rfl⟩,
     ⟨w0SegFree 616,
         rule_bf 616 rfl⟩,
     ⟨w0SegFree 617,
         rule_w0 617 rfl⟩,
     trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def pw_items1 : List WindowStep := [
  .base (.unpack 1172 1173 3259),
  .base (.ex2 true 1128 1172),
  .base (.ex2 true 1129 1173),
  .base (.pack 3262 1128 1129),
  .fn ((Wg0.fOp Wg0.add2NI 3265 [(.reg 3261), (.reg 3262)])) 3265 [3261, 3262]
      ((Wg0.fF Wg0.add2NL [(.reg 3261), (.reg 3262)])),
  .fn (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfOp 1127 [1129, 1128]) 1127 [1129,
      1128] PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE,
  .base (.fma2 3263 3264 3243 3248),
  .base (.unpack 1174 1175 3263),
  .base (.ex2 true 1131 1174),
  .base (.ex2 true 1132 1175),
  .base (.pack 3266 1131 1132),
  .fn ((Wg0.fOp Wg0.add2NI 3269 [(.reg 3265), (.reg 3266)])) 3269 [3265, 3266]
      ((Wg0.fF Wg0.add2NL [(.reg 3265), (.reg 3266)])),
  .fn (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfOp 1130 [1132, 1131]) 1130 [1132,
      1131] PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE,
  .base (.fma2 3267 3268 3243 3248),
  .base (.unpack 1176 1177 3267),
  .base (.ex2 true 1134 1176),
  .base (.ex2 true 1135 1177),
  .base (.pack 3270 1134 1135),
  .fn ((Wg0.fOp Wg0.add2NI 3273 [(.reg 3269), (.reg 3270)])) 3273 [3269, 3270]
      ((Wg0.fF Wg0.add2NL [(.reg 3269), (.reg 3270)])),
  .fn (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfOp 1133 [1135, 1134]) 1133 [1135,
      1134] PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE,
  .base (.fma2 3271 3272 3243 3248),
  .base (.unpack 1178 1179 3271),
  .base (.ex2 true 1137 1178),
  .base (.ex2 true 1138 1179),
  .base (.pack 3274 1137 1138),
  .fn ((Wg0.fOp Wg0.add2NI 3277 [(.reg 3273), (.reg 3274)])) 3277 [3273, 3274]
      ((Wg0.fF Wg0.add2NL [(.reg 3273), (.reg 3274)])),
  .fn (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfOp 1136 [1138, 1137]) 1136 [1138,
      1137] PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE,
  .base (.fma2 3275 3276 3243 3248),
  .base (.unpack 1180 1181 3275),
  .base (.ex2 true 1140 1180),
  .base (.ex2 true 1141 1181),
  .base (.pack 3278 1140 1141)
]

theorem pw_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashMlaSparseDecodeH64.kernel
        PTX.Kernels.FlashMlaSparseDecodeH64.Assumptions.all L g 32 618 (pw_facts1 V) 650
      (pw_facts2 V) (windowCond (lookupD (pw_facts1 V)) pw_items1) :=
  certifiedWindow (items := pw_items1)
    (checkCodeSubpath Paths1.path_entry_89_ok 32 32)
    ⟨⟨w0SegFree 618,
          rule_move 618 rfl⟩,
     ⟨w0SegFree 619,
         rule_w0ex2 619 rfl⟩,
     ⟨w0SegFree 620,
         rule_w0ex2 620 rfl⟩,
     ⟨w0SegFree 621,
         rule_move 621 rfl⟩,
     ⟨w0SegFree 622,
         rule_add2N 622 rfl⟩,
     ⟨w0SegFree 623,
         rule_bf 623 rfl⟩,
     ⟨w0SegFree 624,
         rule_w0 624 rfl⟩,
     ⟨w0SegFree 625,
         rule_move 625 rfl⟩,
     ⟨w0SegFree 626,
         rule_w0ex2 626 rfl⟩,
     ⟨w0SegFree 627,
         rule_w0ex2 627 rfl⟩,
     ⟨w0SegFree 628,
         rule_move 628 rfl⟩,
     ⟨w0SegFree 629,
         rule_add2N 629 rfl⟩,
     ⟨w0SegFree 630,
         rule_bf 630 rfl⟩,
     ⟨w0SegFree 631,
         rule_w0 631 rfl⟩,
     ⟨w0SegFree 632,
         rule_move 632 rfl⟩,
     ⟨w0SegFree 633,
         rule_w0ex2 633 rfl⟩,
     ⟨w0SegFree 634,
         rule_w0ex2 634 rfl⟩,
     ⟨w0SegFree 635,
         rule_move 635 rfl⟩,
     ⟨w0SegFree 636,
         rule_add2N 636 rfl⟩,
     ⟨w0SegFree 637,
         rule_bf 637 rfl⟩,
     ⟨w0SegFree 638,
         rule_w0 638 rfl⟩,
     ⟨w0SegFree 639,
         rule_move 639 rfl⟩,
     ⟨w0SegFree 640,
         rule_w0ex2 640 rfl⟩,
     ⟨w0SegFree 641,
         rule_w0ex2 641 rfl⟩,
     ⟨w0SegFree 642,
         rule_move 642 rfl⟩,
     ⟨w0SegFree 643,
         rule_add2N 643 rfl⟩,
     ⟨w0SegFree 644,
         rule_bf 644 rfl⟩,
     ⟨w0SegFree 645,
         rule_w0 645 rfl⟩,
     ⟨w0SegFree 646,
         rule_move 646 rfl⟩,
     ⟨w0SegFree 647,
         rule_w0ex2 647 rfl⟩,
     ⟨w0SegFree 648,
         rule_w0ex2 648 rfl⟩,
     ⟨w0SegFree 649,
         rule_move 649 rfl⟩,
     trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def pw_items2 : List WindowStep := [
  .fn ((Wg0.fOp Wg0.add2NI 3281 [(.reg 3277), (.reg 3278)])) 3281 [3277, 3278]
      ((Wg0.fF Wg0.add2NL [(.reg 3277), (.reg 3278)])),
  .fn (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfOp 1139 [1141, 1140]) 1139 [1141,
      1140] PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE,
  .base (.fma2 3279 3280 3243 3248),
  .base (.unpack 1182 1183 3279),
  .base (.ex2 true 1143 1182),
  .base (.ex2 true 1144 1183),
  .base (.pack 3282 1143 1144),
  .fn ((Wg0.fOp Wg0.add2NI 3285 [(.reg 3281), (.reg 3282)])) 3285 [3281, 3282]
      ((Wg0.fF Wg0.add2NL [(.reg 3281), (.reg 3282)])),
  .fn (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfOp 1142 [1144, 1143]) 1142 [1144,
      1143] PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE,
  .base (.fma2 3283 3284 3243 3248),
  .base (.unpack 1184 1185 3283),
  .base (.ex2 true 1146 1184),
  .base (.ex2 true 1147 1185),
  .base (.pack 3286 1146 1147),
  .fn ((Wg0.fOp Wg0.add2NI 3289 [(.reg 3285), (.reg 3286)])) 3289 [3285, 3286]
      ((Wg0.fF Wg0.add2NL [(.reg 3285), (.reg 3286)])),
  .fn (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfOp 1145 [1147, 1146]) 1145 [1147,
      1146] PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE,
  .base (.fma2 3287 3288 3243 3248),
  .base (.unpack 1186 1187 3287),
  .base (.ex2 true 1149 1186),
  .base (.ex2 true 1150 1187),
  .base (.pack 3290 1149 1150),
  .fn ((Wg0.fOp Wg0.add2NI 3293 [(.reg 3289), (.reg 3290)])) 3293 [3289, 3290]
      ((Wg0.fF Wg0.add2NL [(.reg 3289), (.reg 3290)])),
  .fn (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfOp 1148 [1150, 1149]) 1148 [1150,
      1149] PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE,
  .base (.fma2 3291 3292 3243 3248),
  .base (.unpack 1188 1189 3291),
  .base (.ex2 true 1152 1188),
  .base (.ex2 true 1153 1189),
  .base (.pack 3294 1152 1153),
  .fn ((Wg0.fOp Wg0.add2NI 3297 [(.reg 3293), (.reg 3294)])) 3297 [3293, 3294]
      ((Wg0.fF Wg0.add2NL [(.reg 3293), (.reg 3294)])),
  .fn (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfOp 1151 [1153, 1152]) 1151 [1153,
      1152] PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE,
  .base (.fma2 3295 3296 3243 3248),
  .base (.unpack 1190 1191 3295)
]

theorem pw_piece2 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashMlaSparseDecodeH64.kernel
        PTX.Kernels.FlashMlaSparseDecodeH64.Assumptions.all L g 32 650 (pw_facts2 V) 682
      (pw_facts3 V) (windowCond (lookupD (pw_facts2 V)) pw_items2) :=
  certifiedWindow (items := pw_items2)
    (checkCodeSubpath Paths1.path_entry_89_ok 64 32)
    ⟨⟨w0SegFree 650,
          rule_add2N 650 rfl⟩,
     ⟨w0SegFree 651,
         rule_bf 651 rfl⟩,
     ⟨w0SegFree 652,
         rule_w0 652 rfl⟩,
     ⟨w0SegFree 653,
         rule_move 653 rfl⟩,
     ⟨w0SegFree 654,
         rule_w0ex2 654 rfl⟩,
     ⟨w0SegFree 655,
         rule_w0ex2 655 rfl⟩,
     ⟨w0SegFree 656,
         rule_move 656 rfl⟩,
     ⟨w0SegFree 657,
         rule_add2N 657 rfl⟩,
     ⟨w0SegFree 658,
         rule_bf 658 rfl⟩,
     ⟨w0SegFree 659,
         rule_w0 659 rfl⟩,
     ⟨w0SegFree 660,
         rule_move 660 rfl⟩,
     ⟨w0SegFree 661,
         rule_w0ex2 661 rfl⟩,
     ⟨w0SegFree 662,
         rule_w0ex2 662 rfl⟩,
     ⟨w0SegFree 663,
         rule_move 663 rfl⟩,
     ⟨w0SegFree 664,
         rule_add2N 664 rfl⟩,
     ⟨w0SegFree 665,
         rule_bf 665 rfl⟩,
     ⟨w0SegFree 666,
         rule_w0 666 rfl⟩,
     ⟨w0SegFree 667,
         rule_move 667 rfl⟩,
     ⟨w0SegFree 668,
         rule_w0ex2 668 rfl⟩,
     ⟨w0SegFree 669,
         rule_w0ex2 669 rfl⟩,
     ⟨w0SegFree 670,
         rule_move 670 rfl⟩,
     ⟨w0SegFree 671,
         rule_add2N 671 rfl⟩,
     ⟨w0SegFree 672,
         rule_bf 672 rfl⟩,
     ⟨w0SegFree 673,
         rule_w0 673 rfl⟩,
     ⟨w0SegFree 674,
         rule_move 674 rfl⟩,
     ⟨w0SegFree 675,
         rule_w0ex2 675 rfl⟩,
     ⟨w0SegFree 676,
         rule_w0ex2 676 rfl⟩,
     ⟨w0SegFree 677,
         rule_move 677 rfl⟩,
     ⟨w0SegFree 678,
         rule_add2N 678 rfl⟩,
     ⟨w0SegFree 679,
         rule_bf 679 rfl⟩,
     ⟨w0SegFree 680,
         rule_w0 680 rfl⟩,
     ⟨w0SegFree 681,
         rule_move 681 rfl⟩,
     trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def pw_items3 : List WindowStep := [
  .base (.ex2 true 1155 1190),
  .base (.ex2 true 1156 1191),
  .base (.pack 3298 1155 1156),
  .fn ((Wg0.fOp Wg0.add2NI 3301 [(.reg 3297), (.reg 3298)])) 3301 [3297, 3298]
      ((Wg0.fF Wg0.add2NL [(.reg 3297), (.reg 3298)])),
  .fn (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfOp 1154 [1156, 1155]) 1154 [1156,
      1155] PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE,
  .base (.fma2 3299 3300 3243 3248),
  .base (.unpack 1192 1193 3299),
  .base (.ex2 true 1158 1192),
  .base (.ex2 true 1159 1193),
  .base (.pack 3302 1158 1159),
  .fn ((Wg0.fOp Wg0.add2NI 3306 [(.reg 3301), (.reg 3302)])) 3306 [3301, 3302]
      ((Wg0.fF Wg0.add2NL [(.reg 3301), (.reg 3302)])),
  .fn (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfOp 1157 [1159, 1158]) 1157 [1159,
      1158] PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE,
  .base (.fma2 3303 3304 3243 3248),
  .base (.unpack 1194 1195 3303),
  .base (.ex2 true 1161 1194),
  .base (.ex2 true 1162 1195),
  .base (.pack 3307 1161 1162),
  .fn ((Wg0.fOp Wg0.add2NI 3305 [(.reg 3306), (.reg 3307)])) 3305 [3306, 3307]
      ((Wg0.fF Wg0.add2NL [(.reg 3306), (.reg 3307)])),
  .base (.unpack 1196 1197 3305),
  .fn (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfOp 1160 [1162, 1161]) 1160 [1162,
      1161] PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.bfE,
  .base (.add true 1198 1196 1197),
  .fn ((Wg0.fOp (fmaI .rn true) 2955 [(.reg 2955), (.reg 2951), (.reg 1198)])) 2955
      [2955, 2951, 1198] ((Wg0.fF (floatE (fmaI .rn true)) [(.reg 2955),
          (.reg 2951), (.reg 1198)]))
]

theorem pw_piece3 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashMlaSparseDecodeH64.kernel
        PTX.Kernels.FlashMlaSparseDecodeH64.Assumptions.all L g 22 682 (pw_facts3 V) 704
      (pw_facts4 V) (windowCond (lookupD (pw_facts3 V)) pw_items3) :=
  certifiedWindow (items := pw_items3)
    (checkCodeSubpath Paths1.path_entry_89_ok 96 22)
    ⟨⟨w0SegFree 682,
          rule_w0ex2 682 rfl⟩,
     ⟨w0SegFree 683,
         rule_w0ex2 683 rfl⟩,
     ⟨w0SegFree 684,
         rule_move 684 rfl⟩,
     ⟨w0SegFree 685,
         rule_add2N 685 rfl⟩,
     ⟨w0SegFree 686,
         rule_bf 686 rfl⟩,
     ⟨w0SegFree 687,
         rule_w0 687 rfl⟩,
     ⟨w0SegFree 688,
         rule_move 688 rfl⟩,
     ⟨w0SegFree 689,
         rule_w0ex2 689 rfl⟩,
     ⟨w0SegFree 690,
         rule_w0ex2 690 rfl⟩,
     ⟨w0SegFree 691,
         rule_move 691 rfl⟩,
     ⟨w0SegFree 692,
         rule_add2N 692 rfl⟩,
     ⟨w0SegFree 693,
         rule_bf 693 rfl⟩,
     ⟨w0SegFree 694,
         rule_w0 694 rfl⟩,
     ⟨w0SegFree 695,
         rule_move 695 rfl⟩,
     ⟨w0SegFree 696,
         rule_w0ex2 696 rfl⟩,
     ⟨w0SegFree 697,
         rule_w0ex2 697 rfl⟩,
     ⟨w0SegFree 698,
         rule_move 698 rfl⟩,
     ⟨w0SegFree 699,
         rule_add2N 699 rfl⟩,
     ⟨w0SegFree 700,
         rule_move 700 rfl⟩,
     ⟨w0SegFree 701,
         rule_bf 701 rfl⟩,
     ⟨w0SegFree 702,
         rule_w0 702 rfl⟩,
     ⟨w0SegFree 703,
         rule_fmaF 703 rfl rfl⟩,
     trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

/-- The condition of `pw`: each piece's outcomes are no fault. -/
@[expose]
def pw_cond (V : Nat → Value) : Prop :=
  (((windowCond (lookupD (pw_facts0 V)) pw_items0) ∧
    (windowCond (lookupD (pw_facts1 V)) pw_items1)) ∧
      (windowCond (lookupD (pw_facts2 V)) pw_items2)) ∧
    (windowCond (lookupD (pw_facts3 V)) pw_items3)

theorem pw_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashMlaSparseDecodeH64.kernel
        PTX.Kernels.FlashMlaSparseDecodeH64.Assumptions.all L g 118 586 (pw_facts0 V) 704
      (pw_facts4 V) (pw_cond V) :=
  (((pw_piece0 L g V).comp (pw_piece1 L g V)).comp (pw_piece2 L g V)).comp (pw_piece3 L g V)

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

end
