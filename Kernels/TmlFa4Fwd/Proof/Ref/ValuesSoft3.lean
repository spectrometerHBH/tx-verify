-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Lib.CodeLookup

public import Kernels.TmlFa4Fwd.Proof.Ref.SoftRoundsOps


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

/-! The first softmax round's maximum stretch `FA` by stages (fork F4). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.Kernels.TmlFa4Fwd.Proof.SoftOps PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section
set_option maxRecDepth 100000

/-- The items of `FA`. -/
@[expose] def itsFA (s : Nat) : List Item := match pcsFA s with | [.run its] => its | _ => []

theorem pcsFA_eq (s : Nat) : pcsFA s = [.run (itsFA s)] := rfl

/-- Stage A (products), B (mask), C (maximum tree and guard). -/
@[expose] def segA (s : Nat) : List Item := (itsFA s).take 257
@[expose] def segB (s : Nat) : List Item := ((itsFA s).drop 257).take 479
@[expose] def segC (s : Nat) : List Item := (itsFA s).drop 736

theorem itsFA_split (s : Nat) : itsFA s = segA s ++ segB s ++ segC s := by
  have h : (itsFA s).drop 736 = ((itsFA s).drop 257).drop 479 := by rw [List.drop_drop]
  rw [segA, segB, segC, h, List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- The register of Bias half `n` of the first round's loads. -/
@[expose] def hreg (n : Nat) : Nat := 786 + 8 * (n / 8) + (7 - n % 8)

/-- Product pair `j` from the registers `W`. -/
@[expose] def prodW (W : Nat → Value) (j : Nat) : Value :=
  okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (W (hreg (2 * j)))))
    (okVal (.bits 32 0) (widenE (W (hreg (2 * j + 1)))))) (joinValue (W 7135) (W 7135))
    (W (7303 + j)))

theorem stA (s : Nat) (W : Nat → Value) :
    ((List.range 64).map (7897 + 2 * ·)).map (runV W (segA s)) = (List.range 64).map (prodW W) := by
  kernel_rfl
/-- The masked-product registers in element order. -/
@[expose] def mskRegsF : List Nat :=
  [3240, 3242, 3246, 3248, 3252, 3254, 3258, 3260, 3264, 3266, 3270, 3272, 3276, 3278,
   3282, 3284, 3288, 3290, 3294, 3296, 3300, 3302, 3306, 3308, 3312, 3314, 3318, 3320,
   3324, 3326, 3330, 3331, 3336, 3338, 3342, 3344, 3348, 3350, 3354, 3356, 3360, 3362,
   3366, 3368, 3372, 3374, 3378, 3380, 3384, 3386, 3390, 3392, 3396, 3398, 3402, 3404,
   3408, 3410, 3414, 3416, 3420, 3422, 3426, 3427, 3432, 3434, 3438, 3440, 3444, 3446,
   3450, 3452, 3456, 3458, 3462, 3464, 3468, 3470, 3474, 3476, 3480, 3482, 3486, 3488,
   3492, 3494, 3498, 3500, 3504, 3506, 3510, 3512, 3516, 3518, 3522, 3523, 3528, 3530,
   3534, 3536, 3540, 3542, 3546, 3548, 3552, 3554, 3558, 3560, 3564, 3566, 3570, 3572,
   3576, 3578, 3582, 3584, 3588, 3590, 3594, 3596, 3600, 3602, 3606, 3608, 3612, 3614,
   3618, 3619]

@[expose] def maxT (e : Nat → Value) : Value :=
  let m3620 := okVal (.bits 32 0) (maxE [e 0, e 1])
  let m3621 := okVal (.bits 32 0) (maxE [e 2, e 3])
  let m3622 := okVal (.bits 32 0) (maxE [e 4, e 5])
  let m3623 := okVal (.bits 32 0) (maxE [e 6, e 7])
  let m3624 := okVal (.bits 32 0) (maxE [m3620, e 8, e 9])
  let m3625 := okVal (.bits 32 0) (maxE [m3621, e 10, e 11])
  let m3626 := okVal (.bits 32 0) (maxE [m3622, e 12, e 13])
  let m3627 := okVal (.bits 32 0) (maxE [m3623, e 14, e 15])
  let m3628 := okVal (.bits 32 0) (maxE [m3624, e 16, e 17])
  let m3629 := okVal (.bits 32 0) (maxE [m3625, e 18, e 19])
  let m3630 := okVal (.bits 32 0) (maxE [m3626, e 20, e 21])
  let m3631 := okVal (.bits 32 0) (maxE [m3627, e 22, e 23])
  let m3632 := okVal (.bits 32 0) (maxE [m3628, e 24, e 25])
  let m3633 := okVal (.bits 32 0) (maxE [m3629, e 26, e 27])
  let m3634 := okVal (.bits 32 0) (maxE [m3630, e 28, e 29])
  let m3635 := okVal (.bits 32 0) (maxE [m3631, e 30, e 31])
  let m3636 := okVal (.bits 32 0) (maxE [m3632, e 32, e 33])
  let m3637 := okVal (.bits 32 0) (maxE [m3633, e 34, e 35])
  let m3638 := okVal (.bits 32 0) (maxE [m3634, e 36, e 37])
  let m3639 := okVal (.bits 32 0) (maxE [m3635, e 38, e 39])
  let m3640 := okVal (.bits 32 0) (maxE [m3636, e 40, e 41])
  let m3641 := okVal (.bits 32 0) (maxE [m3637, e 42, e 43])
  let m3642 := okVal (.bits 32 0) (maxE [m3638, e 44, e 45])
  let m3643 := okVal (.bits 32 0) (maxE [m3639, e 46, e 47])
  let m3644 := okVal (.bits 32 0) (maxE [m3640, e 48, e 49])
  let m3645 := okVal (.bits 32 0) (maxE [m3641, e 50, e 51])
  let m3646 := okVal (.bits 32 0) (maxE [m3642, e 52, e 53])
  let m3647 := okVal (.bits 32 0) (maxE [m3643, e 54, e 55])
  let m3648 := okVal (.bits 32 0) (maxE [m3644, e 56, e 57])
  let m3649 := okVal (.bits 32 0) (maxE [m3645, e 58, e 59])
  let m3650 := okVal (.bits 32 0) (maxE [m3646, e 60, e 61])
  let m3651 := okVal (.bits 32 0) (maxE [m3647, e 62, e 63])
  let m3652 := okVal (.bits 32 0) (maxE [m3648, e 64, e 65])
  let m3653 := okVal (.bits 32 0) (maxE [m3649, e 66, e 67])
  let m3654 := okVal (.bits 32 0) (maxE [m3650, e 68, e 69])
  let m3655 := okVal (.bits 32 0) (maxE [m3651, e 70, e 71])
  let m3656 := okVal (.bits 32 0) (maxE [m3652, e 72, e 73])
  let m3657 := okVal (.bits 32 0) (maxE [m3653, e 74, e 75])
  let m3658 := okVal (.bits 32 0) (maxE [m3654, e 76, e 77])
  let m3659 := okVal (.bits 32 0) (maxE [m3655, e 78, e 79])
  let m3660 := okVal (.bits 32 0) (maxE [m3656, e 80, e 81])
  let m3661 := okVal (.bits 32 0) (maxE [m3657, e 82, e 83])
  let m3662 := okVal (.bits 32 0) (maxE [m3658, e 84, e 85])
  let m3663 := okVal (.bits 32 0) (maxE [m3659, e 86, e 87])
  let m3664 := okVal (.bits 32 0) (maxE [m3660, e 88, e 89])
  let m3665 := okVal (.bits 32 0) (maxE [m3661, e 90, e 91])
  let m3666 := okVal (.bits 32 0) (maxE [m3662, e 92, e 93])
  let m3667 := okVal (.bits 32 0) (maxE [m3663, e 94, e 95])
  let m3668 := okVal (.bits 32 0) (maxE [m3664, e 96, e 97])
  let m3669 := okVal (.bits 32 0) (maxE [m3665, e 98, e 99])
  let m3670 := okVal (.bits 32 0) (maxE [m3666, e 100, e 101])
  let m3671 := okVal (.bits 32 0) (maxE [m3667, e 102, e 103])
  let m3672 := okVal (.bits 32 0) (maxE [m3668, e 104, e 105])
  let m3673 := okVal (.bits 32 0) (maxE [m3669, e 106, e 107])
  let m3674 := okVal (.bits 32 0) (maxE [m3670, e 108, e 109])
  let m3675 := okVal (.bits 32 0) (maxE [m3671, e 110, e 111])
  let m3676 := okVal (.bits 32 0) (maxE [m3672, e 112, e 113])
  let m3677 := okVal (.bits 32 0) (maxE [m3673, e 114, e 115])
  let m3678 := okVal (.bits 32 0) (maxE [m3674, e 116, e 117])
  let m3679 := okVal (.bits 32 0) (maxE [m3675, e 118, e 119])
  let m3680 := okVal (.bits 32 0) (maxE [m3676, e 120, e 121])
  let m3681 := okVal (.bits 32 0) (maxE [m3677, e 122, e 123])
  let m3682 := okVal (.bits 32 0) (maxE [m3678, e 124, e 125])
  let m3683 := okVal (.bits 32 0) (maxE [m3679, e 126, e 127])
  let m3684 := okVal (.bits 32 0) (maxE [m3680, m3681])
  let m7256 := okVal (.bits 32 0) (maxE [m3684, m3682, m3683])
  m7256

/-- The mask word register of load `k`. -/
@[expose] def wreg (k : Nat) : Nat := [3079, 3082, 3084, 3086].getD k 0

/-- The `-∞` pattern of a `0fFF800000` operand. -/
abbrev ninfB : Value := .bits 32 (BitVec.ofNat 64 4286578688)

/-- The lane `n % 2` of a pair. -/
@[expose] def lane (x : Value) (n : Nat) : Value :=
  if n % 2 = 0 then (splitValue 64 x).1 else (splitValue 64 x).2

/-- The mask predicate the code tests for element `n` of a mask word `w` (bit `n % 32`). -/
@[expose] def bitPick (w : BitVec 64) (n : Nat) : Bool :=
  if n % 32 = 0 then
    compare .ne .b 32 (truncBits 32 (truncBits 32 w &&& truncBits 32 (BitVec.ofInt 64 1)))
      (truncBits 32 (BitVec.ofInt 64 0))
  else if n % 32 < 31 then
    compare .eq .b 32 (truncBits 32 (truncBits 32 w &&&
      truncBits 32 (BitVec.ofInt 64 (2 ^ (n % 32))))) (truncBits 32 (BitVec.ofInt 64 0))
  else compare .gt .s 32 (truncBits 32 w) (truncBits 32 (BitVec.ofInt 64 (-1)))

/-- The masked element `n` from the registers `W` before the mask stage. -/
@[expose] def mskB (s : Nat) (W : Nat → Value) (n : Nat) : Value :=
  let w := bitsOf (runV W (segB s) (wreg (n / 32)))
  if n % 32 = 0 then (if bitPick w n then lane (W (7897 + 2 * (n / 2))) n else ninfB)
  else if bitPick w n then ninfB else lane (W (7897 + 2 * (n / 2))) n

theorem stB (s : Nat) (W : Nat → Value) :
    mskRegsF.map (runV W (segB s)) = (List.range 128).map (mskB s W) := by
  kernel_rfl

/-- The guard of the maximum (`%r2625`, pc 4396): the maximum, or `0` for `-∞`. -/
@[expose] def guardV (M : Value) : Value :=
  if okPred (setpE (.unord .ne) M (.bits 32 (BitVec.ofNat 64 4286578688))) then M
  else .bits 32 (BitVec.ofNat 64 0)

theorem stC_max (s : Nat) (W : Nat → Value) :
    runV W (segC s) 7256 = maxT fun n => W (mskRegsF.getD n 0) := by
  kernel_rfl

theorem stC_sel (s : Nat) (W : Nat → Value) :
    runV W (segC s) 3685 = guardV (maxT fun n => W (mskRegsF.getD n 0)) := by
  kernel_rfl


theorem vFA_runV (p : Params) (L : Launch) (g : Nat) (v : V) :
    vFA p L g v = runV (runV (runV (inF p L g v) (segA (tidX L g))) (segB (tidX L g)))
      (segC (tidX L g)) := by
  rw [vFA, pcsFA_eq, itsFA_split, ← runV_append, ← runV_append]
  rfl

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

/-! The first round's maximum in closed form (fork F4). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.Assumption PTX.Kernels.TmlFa4Fwd.Proof.SoftOps PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section
set_option maxRecDepth 100000

/-- The registers after the products (stage `A`). -/
@[expose] def W1 (p : Params) (L : Launch) (g : Nat) (v : V) : Nat → Value :=
  runV (inF p L g v) (segA (tidX L g))

/-- The mask word of load `k` (registers 3079, 3082, 3084, 3086). -/
@[expose] def wordF (p : Params) (L : Launch) (g : Nat) (v : V) (k : Nat) : BitVec 64 :=
  bitsOf (runV (W1 p L g v) (segB (tidX L g)) (wreg k))

/-- Whether the code keeps element `n` (bit `n % 32` of the mask word of load `n / 32`). -/
@[expose] def keepF (p : Params) (L : Launch) (g : Nat) (v : V) (n : Nat) : Bool :=
  if n % 32 = 0 then bitPick (wordF p L g v (n / 32)) n else !bitPick (wordF p L g v (n / 32)) n

/-- Element `n`'s product: Bias half `(n / 8, n % 8)` times the inverse scale plus score `n`. -/
@[expose] def feF (v : V) (ι : ℝ) (n : Nat) : EReal := bel v (n / 8) (n % 8) ι (n / 2) (n % 2)

/-- Element `n` after the mask (`-∞` where dropped). -/
@[expose] def xF (p : Params) (L : Launch) (g : Nat) (v : V) (ι : ℝ) (n : Nat) : EReal :=
  if keepF p L g v n then feF v ι n else ⊥

@[expose] def maxTR (x : Nat → EReal) : EReal :=
  let m3620 := max (x 0) (x 1)
  let m3621 := max (x 2) (x 3)
  let m3622 := max (x 4) (x 5)
  let m3623 := max (x 6) (x 7)
  let m3624 := max (max m3620 (x 8)) (x 9)
  let m3625 := max (max m3621 (x 10)) (x 11)
  let m3626 := max (max m3622 (x 12)) (x 13)
  let m3627 := max (max m3623 (x 14)) (x 15)
  let m3628 := max (max m3624 (x 16)) (x 17)
  let m3629 := max (max m3625 (x 18)) (x 19)
  let m3630 := max (max m3626 (x 20)) (x 21)
  let m3631 := max (max m3627 (x 22)) (x 23)
  let m3632 := max (max m3628 (x 24)) (x 25)
  let m3633 := max (max m3629 (x 26)) (x 27)
  let m3634 := max (max m3630 (x 28)) (x 29)
  let m3635 := max (max m3631 (x 30)) (x 31)
  let m3636 := max (max m3632 (x 32)) (x 33)
  let m3637 := max (max m3633 (x 34)) (x 35)
  let m3638 := max (max m3634 (x 36)) (x 37)
  let m3639 := max (max m3635 (x 38)) (x 39)
  let m3640 := max (max m3636 (x 40)) (x 41)
  let m3641 := max (max m3637 (x 42)) (x 43)
  let m3642 := max (max m3638 (x 44)) (x 45)
  let m3643 := max (max m3639 (x 46)) (x 47)
  let m3644 := max (max m3640 (x 48)) (x 49)
  let m3645 := max (max m3641 (x 50)) (x 51)
  let m3646 := max (max m3642 (x 52)) (x 53)
  let m3647 := max (max m3643 (x 54)) (x 55)
  let m3648 := max (max m3644 (x 56)) (x 57)
  let m3649 := max (max m3645 (x 58)) (x 59)
  let m3650 := max (max m3646 (x 60)) (x 61)
  let m3651 := max (max m3647 (x 62)) (x 63)
  let m3652 := max (max m3648 (x 64)) (x 65)
  let m3653 := max (max m3649 (x 66)) (x 67)
  let m3654 := max (max m3650 (x 68)) (x 69)
  let m3655 := max (max m3651 (x 70)) (x 71)
  let m3656 := max (max m3652 (x 72)) (x 73)
  let m3657 := max (max m3653 (x 74)) (x 75)
  let m3658 := max (max m3654 (x 76)) (x 77)
  let m3659 := max (max m3655 (x 78)) (x 79)
  let m3660 := max (max m3656 (x 80)) (x 81)
  let m3661 := max (max m3657 (x 82)) (x 83)
  let m3662 := max (max m3658 (x 84)) (x 85)
  let m3663 := max (max m3659 (x 86)) (x 87)
  let m3664 := max (max m3660 (x 88)) (x 89)
  let m3665 := max (max m3661 (x 90)) (x 91)
  let m3666 := max (max m3662 (x 92)) (x 93)
  let m3667 := max (max m3663 (x 94)) (x 95)
  let m3668 := max (max m3664 (x 96)) (x 97)
  let m3669 := max (max m3665 (x 98)) (x 99)
  let m3670 := max (max m3666 (x 100)) (x 101)
  let m3671 := max (max m3667 (x 102)) (x 103)
  let m3672 := max (max m3668 (x 104)) (x 105)
  let m3673 := max (max m3669 (x 106)) (x 107)
  let m3674 := max (max m3670 (x 108)) (x 109)
  let m3675 := max (max m3671 (x 110)) (x 111)
  let m3676 := max (max m3672 (x 112)) (x 113)
  let m3677 := max (max m3673 (x 114)) (x 115)
  let m3678 := max (max m3674 (x 116)) (x 117)
  let m3679 := max (max m3675 (x 118)) (x 119)
  let m3680 := max (max m3676 (x 120)) (x 121)
  let m3681 := max (max m3677 (x 122)) (x 123)
  let m3682 := max (max m3678 (x 124)) (x 125)
  let m3683 := max (max m3679 (x 126)) (x 127)
  let m3684 := max m3680 m3681
  let m7256 := max (max m3684 m3682) m3683
  m7256

theorem inF_half (p : Params) (L : Launch) (g : Nat) (v : V) {n : Nat} (hn : n < 128) :
    inF p L g v (hreg n) = halfV v (n / 8) (n % 8) := by
  have h1 : ¬ (7303 ≤ hreg n ∧ hreg n < 7367) := by unfold hreg; omega
  have h2 : 786 ≤ hreg n ∧ hreg n < 914 := by unfold hreg; omega
  have h3 : (hreg n - 786) / 8 = n / 8 := by unfold hreg; omega
  have h4 : 7 - (hreg n - 786) % 8 = n % 8 := by unfold hreg; omega
  simp only [inF, h1, h2, and_self, ↓reduceIte, h3, h4]

theorem inF_pair (p : Params) (L : Launch) (g : Nat) (v : V) {j : Nat} (hj : j < 64) :
    inF p L g v (7303 + j) = pairV v j := by
  have h1 : 7303 ≤ 7303 + j ∧ 7303 + j < 7367 := by omega
  simp only [inF, h1, and_self, ↓reduceIte, Nat.add_sub_cancel_left]

theorem inF_7135 (p : Params) (L : Launch) (g : Nat) (v : V) :
    inF p L g v 7135 = w32 (paramW p.invScaleBits) := by
  simp only [inF]; rfl

theorem prodW_inF {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {j : Nat} (hj : j < 64) :
    prodW (inF p L g v) j = .pair (erealValue .f32 (feF v (abiFloat p.invScaleBits) (2 * j)))
      (erealValue .f32 (feF v (abiFloat p.invScaleBits) (2 * j + 1))) := by
  obtain ⟨hib, hib0⟩ := invScale_pair hp
  unfold prodW
  rw [inF_half p L g v (by omega), inF_half p L g v (by omega), inF_7135, inF_pair p L g v hj,
    widenE_halfV, widenE_halfV, okVal_ok, okVal_ok, fma2_bias hib hib0.ne', okVal_ok]
  have e1 : 2 * j / 2 = j := by omega
  have e2 : 2 * j % 2 = 0 := by omega
  have e3 : (2 * j + 1) / 2 = j := by omega
  have e4 : (2 * j + 1) % 2 = 1 := by omega
  simp only [feF, e1, e2, e3, e4]

theorem W1_prod {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {j : Nat} (hj : j < 64) :
    W1 p L g v (7897 + 2 * j) = .pair (erealValue .f32 (feF v (abiFloat p.invScaleBits) (2 * j)))
      (erealValue .f32 (feF v (abiFloat p.invScaleBits) (2 * j + 1))) := by
  have h := congrArg (fun l => l[j]?) (stA (tidX L g) (inF p L g v))
  simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some] at h
  rw [W1, Option.some.inj h, prodW_inF hp g v hj]

theorem mskB_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {n : Nat} (hn : n < 128) :
    mskB (tidX L g) (W1 p L g v) n = erealValue .f32 (xF p L g v (abiFloat p.invScaleBits) n) := by
  have hl : lane (W1 p L g v (7897 + 2 * (n / 2))) n =
      erealValue .f32 (feF v (abiFloat p.invScaleBits) n) := by
    rw [W1_prod hp g v (by omega)]
    unfold lane
    split
    · simp only [split_pair]; congr 2; omega
    · simp only [split_pair]; congr 2; omega
  unfold mskB xF keepF
  rw [hl]
  simp only [wordF, W1]
  split_ifs <;> simp_all [erealValue_bot']

theorem maxT_ereal (x : Nat → EReal) :
    maxT (fun n => erealValue .f32 (x n)) = erealValue .f32 (maxTR x) := by
  simp only [maxT, maxTR, maxE_ee2, maxE_ee3, okVal_ok]

theorem maxT_congr {e e' : Nat → Value} (h : ∀ n < 128, e n = e' n) : maxT e = maxT e' := by
  have : maxT e = maxT (fun n => if n < 128 then e n else e' n) := rfl
  rw [this]
  congr 1
  funext n
  split
  · exact h n (by assumption)
  · rfl

/-- **The first round's maximum** (`%r6196` after `FA`): the code's tree over the masked
elements. -/
theorem fa_max {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V) :
    vFA p L g v 7256 = erealValue .f32 (maxTR (xF p L g v (abiFloat p.invScaleBits))) := by
  rw [vFA_runV, stC_max, ← maxT_ereal]
  apply maxT_congr
  intro n hn
  have hl : n < mskRegsF.length := by
    have : mskRegsF.length = 128 := by decide
    omega
  have h := congrArg (fun l => l[n]?) (stB (tidX L g) (W1 p L g v))
  simp only [List.getElem?_map, List.getElem?_range hn, Option.map_some,
    List.getElem?_eq_getElem hl] at h
  rw [← mskB_eq hp g v hn, ← Option.some.inj h, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hl, Option.getD_some]
  rfl

theorem maxTR_le (x : Nat → EReal) {y : EReal} (h : ∀ n < 128, x n ≤ y) : maxTR x ≤ y := by
  simp only [maxTR, max_le_iff]
  and_intros
  all_goals exact h _ (by norm_num)

theorem maxTR_ne_top (x : Nat → EReal) (h : ∀ n < 128, x n ≠ ⊤) : maxTR x ≠ ⊤ := by
  simp only [maxTR, ne_eq, max_eq_top, not_or]
  and_intros
  all_goals exact h _ (by norm_num)

theorem le_maxTR (x : Nat → EReal) : ∀ n < 128, x n ≤ maxTR x := by
  intro n hn
  interval_cases n <;> simp only [maxTR, le_max_iff, le_refl, true_or, or_true]

theorem feF_ne_top (v : V) {ι : ℝ} (hι : 0 < ι) (n : Nat) : feF v ι n ≠ ⊤ :=
  bel_ne_top v _ _ hι _ _

theorem xF_ne_top (p : Params) (L : Launch) (g : Nat) (v : V) {ι : ℝ} (hι : 0 < ι) (n : Nat) :
    xF p L g v ι n ≠ ⊤ := by
  unfold xF; split
  · exact feF_ne_top v hι n
  · exact bot_ne_top

theorem fa_sel_eq (p : Params) (L : Launch) (g : Nat) (v : V) :
    vFA p L g v 3685 = guardV (vFA p L g v 7256) := by
  rw [vFA_runV, stC_sel, ← stC_max]

theorem read_guard {M : EReal} (hM : M ≠ ⊤) :
    readEReal .f32 (guardV (erealValue .f32 M)) = some (.ok ((gBA M : ℝ) : EReal)) := by
  unfold guardV gBA
  rw [setpE_ne_ninf']
  by_cases hb : M = ⊥
  · simp only [hb, ne_eq, not_true_eq_false, decide_false, okPred, Bool.false_eq_true,
      ↓reduceIte, readEReal_b0B]
  · simp only [ne_eq, hb, not_false_eq_true, decide_true, okPred, ↓reduceIte, readEReal_ereal]
    rw [EReal.coe_toReal hM hb]

/-- **The guarded maximum** (`%r2625`, pc 4396): the maximum, or `0` when every element is
masked. -/
theorem fa_sel {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V) :
    readEReal .f32 (vFA p L g v 3685) =
      some (.ok ((gBA (maxTR (xF p L g v (abiFloat p.invScaleBits))) : ℝ) : EReal)) := by
  rw [fa_sel_eq, fa_max hp g v]
  exact read_guard (maxTR_ne_top _ fun n _ => xF_ne_top p L g v (invScale_pair hp).2 n)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

/-! The first round's exponent stretch `FB`, the unpacks `FU*` and the row sum `FE` by stages
(fork F4). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.Assumption PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section
set_option maxRecDepth 100000

/-- The items of a one-run piece list. -/
@[expose] def itsOf : List Piece → List Item
  | [.run its] => its
  | _ => []

theorem chainV_run (W : Nat → Value) (its : List Item) : chainV W [.run its] = runV W its := rfl

/-- The scale term `-σ · mg` of the exponents (`%r3686`). -/
@[expose] def cW (W : Nat → Value) : Value :=
  okVal (.bits 32 0) (mulE (W 3685) (okVal (.bits 32 0) (negE (W 7132))))

/-- The exponential of element `n` (`ex2` of lane `n` of the pair `fma2`). -/
@[expose] def eW (W : Nat → Value) (n : Nat) : Value :=
  okVal (.bits 32 0) (ex2E true (lane (okVal (.bits 64 0) (fma2E
    (joinValue (W (mskRegsF.getD (2 * (n / 2)) 0)) (W (mskRegsF.getD (2 * (n / 2) + 1) 0)))
    (joinValue (W 7132) (W 7132)) (joinValue (cW W) (cW W)))) n))

/-- The BF16 pair word of elements `2 k`, `2 k + 1`. -/
@[expose] def cvW (W : Nat → Value) (k : Nat) : Value :=
  okVal (.bits 32 0) (cvtPE (eW W (2 * k + 1)) (eW W (2 * k)))

/-- The pair index of word `t` of P store `q`. -/
@[expose] def kP (q t : Nat) : Nat := 16 * q + 14 - 2 * (t / 2) + t % 2

/-- Word `t` of P store `q`: a half of the packed pair of words. -/
@[expose] def pwordW (W : Nat → Value) (q t : Nat) : Value :=
  let x := splitValue 64 (joinValue (cvW W (kP q (t - t % 2))) (cvW W (kP q (t - t % 2) + 1)))
  if t % 2 = 0 then x.1 else x.2

theorem stFB0 (W : Nat → Value) :
    stF0.map (runV W (itsOf pcsFB)) = (List.range 16).map (pwordW W 0) := by
  kernel_rfl

theorem stFB1 (W : Nat → Value) :
    stF1.map (runV (runV W (itsOf pcsFB)) (itsOf pcsFU1)) =
      (List.range 16).map (pwordW W 1) := by
  kernel_rfl

theorem stFB2 (W : Nat → Value) :
    stF2.map (runV (runV (runV W (itsOf pcsFB)) (itsOf pcsFU1)) (itsOf pcsFU2)) =
      (List.range 16).map (pwordW W 2) := by
  kernel_rfl

theorem stFB3 (W : Nat → Value) :
    stF3.map (runV (runV (runV (runV W (itsOf pcsFB)) (itsOf pcsFU1)) (itsOf pcsFU2))
      (itsOf pcsFU3)) = (List.range 16).map (pwordW W 3) := by
  kernel_rfl

theorem stFBe (W : Nat → Value) :
    ((List.range 128).map (1231 + ·)).map (runV (runV (runV (runV W (itsOf pcsFB))
      (itsOf pcsFU1)) (itsOf pcsFU2)) (itsOf pcsFU3)) = (List.range 128).map (eW W) := by
  kernel_rfl

/-- The first round's row-sum tree (`FE`, pcs 4877 to 5030) over the exponentials `e`. -/
@[expose] def sumT (e : Nat → Value) : Value :=
  let v8188 := joinValue (e 0) (e 1)
  let v8189 := joinValue (e 2) (e 3)
  let v8190 := joinValue (e 4) (e 5)
  let v8191 := joinValue (e 6) (e 7)
  let v8192 := joinValue (e 8) (e 9)
  let v8193 := okVal (.bits 64 0) (add2E v8188 v8192)
  let v8194 := joinValue (e 10) (e 11)
  let v8195 := okVal (.bits 64 0) (add2E v8189 v8194)
  let v8196 := joinValue (e 12) (e 13)
  let v8197 := okVal (.bits 64 0) (add2E v8190 v8196)
  let v8198 := joinValue (e 14) (e 15)
  let v8199 := okVal (.bits 64 0) (add2E v8191 v8198)
  let v8200 := joinValue (e 16) (e 17)
  let v8201 := okVal (.bits 64 0) (add2E v8193 v8200)
  let v8202 := joinValue (e 18) (e 19)
  let v8203 := okVal (.bits 64 0) (add2E v8195 v8202)
  let v8204 := joinValue (e 20) (e 21)
  let v8205 := okVal (.bits 64 0) (add2E v8197 v8204)
  let v8206 := joinValue (e 22) (e 23)
  let v8207 := okVal (.bits 64 0) (add2E v8199 v8206)
  let v8208 := joinValue (e 24) (e 25)
  let v8209 := okVal (.bits 64 0) (add2E v8201 v8208)
  let v8210 := joinValue (e 26) (e 27)
  let v8211 := okVal (.bits 64 0) (add2E v8203 v8210)
  let v8212 := joinValue (e 28) (e 29)
  let v8213 := okVal (.bits 64 0) (add2E v8205 v8212)
  let v8214 := joinValue (e 30) (e 31)
  let v8215 := okVal (.bits 64 0) (add2E v8207 v8214)
  let v8216 := joinValue (e 32) (e 33)
  let v8217 := okVal (.bits 64 0) (add2E v8209 v8216)
  let v8218 := joinValue (e 34) (e 35)
  let v8219 := okVal (.bits 64 0) (add2E v8211 v8218)
  let v8220 := joinValue (e 36) (e 37)
  let v8221 := okVal (.bits 64 0) (add2E v8213 v8220)
  let v8222 := joinValue (e 38) (e 39)
  let v8223 := okVal (.bits 64 0) (add2E v8215 v8222)
  let v8224 := joinValue (e 40) (e 41)
  let v8225 := okVal (.bits 64 0) (add2E v8217 v8224)
  let v8226 := joinValue (e 42) (e 43)
  let v8227 := okVal (.bits 64 0) (add2E v8219 v8226)
  let v8228 := joinValue (e 44) (e 45)
  let v8229 := okVal (.bits 64 0) (add2E v8221 v8228)
  let v8230 := joinValue (e 46) (e 47)
  let v8231 := okVal (.bits 64 0) (add2E v8223 v8230)
  let v8232 := joinValue (e 48) (e 49)
  let v8233 := okVal (.bits 64 0) (add2E v8225 v8232)
  let v8234 := joinValue (e 50) (e 51)
  let v8235 := okVal (.bits 64 0) (add2E v8227 v8234)
  let v8236 := joinValue (e 52) (e 53)
  let v8237 := okVal (.bits 64 0) (add2E v8229 v8236)
  let v8238 := joinValue (e 54) (e 55)
  let v8239 := okVal (.bits 64 0) (add2E v8231 v8238)
  let v8240 := joinValue (e 56) (e 57)
  let v8241 := okVal (.bits 64 0) (add2E v8233 v8240)
  let v8242 := joinValue (e 58) (e 59)
  let v8243 := okVal (.bits 64 0) (add2E v8235 v8242)
  let v8244 := joinValue (e 60) (e 61)
  let v8245 := okVal (.bits 64 0) (add2E v8237 v8244)
  let v8246 := joinValue (e 62) (e 63)
  let v8247 := okVal (.bits 64 0) (add2E v8239 v8246)
  let v8248 := joinValue (e 64) (e 65)
  let v8249 := okVal (.bits 64 0) (add2E v8241 v8248)
  let v8250 := joinValue (e 66) (e 67)
  let v8251 := okVal (.bits 64 0) (add2E v8243 v8250)
  let v8252 := joinValue (e 68) (e 69)
  let v8253 := okVal (.bits 64 0) (add2E v8245 v8252)
  let v8254 := joinValue (e 70) (e 71)
  let v8255 := okVal (.bits 64 0) (add2E v8247 v8254)
  let v8256 := joinValue (e 72) (e 73)
  let v8257 := okVal (.bits 64 0) (add2E v8249 v8256)
  let v8258 := joinValue (e 74) (e 75)
  let v8259 := okVal (.bits 64 0) (add2E v8251 v8258)
  let v8260 := joinValue (e 76) (e 77)
  let v8261 := okVal (.bits 64 0) (add2E v8253 v8260)
  let v8262 := joinValue (e 78) (e 79)
  let v8263 := okVal (.bits 64 0) (add2E v8255 v8262)
  let v8264 := joinValue (e 80) (e 81)
  let v8265 := okVal (.bits 64 0) (add2E v8257 v8264)
  let v8266 := joinValue (e 82) (e 83)
  let v8267 := okVal (.bits 64 0) (add2E v8259 v8266)
  let v8268 := joinValue (e 84) (e 85)
  let v8269 := okVal (.bits 64 0) (add2E v8261 v8268)
  let v8270 := joinValue (e 86) (e 87)
  let v8271 := okVal (.bits 64 0) (add2E v8263 v8270)
  let v8272 := joinValue (e 88) (e 89)
  let v8273 := okVal (.bits 64 0) (add2E v8265 v8272)
  let v8274 := joinValue (e 90) (e 91)
  let v8275 := okVal (.bits 64 0) (add2E v8267 v8274)
  let v8276 := joinValue (e 92) (e 93)
  let v8277 := okVal (.bits 64 0) (add2E v8269 v8276)
  let v8278 := joinValue (e 94) (e 95)
  let v8279 := okVal (.bits 64 0) (add2E v8271 v8278)
  let v8280 := joinValue (e 96) (e 97)
  let v8281 := okVal (.bits 64 0) (add2E v8273 v8280)
  let v8282 := joinValue (e 98) (e 99)
  let v8283 := okVal (.bits 64 0) (add2E v8275 v8282)
  let v8284 := joinValue (e 100) (e 101)
  let v8285 := okVal (.bits 64 0) (add2E v8277 v8284)
  let v8286 := joinValue (e 102) (e 103)
  let v8287 := okVal (.bits 64 0) (add2E v8279 v8286)
  let v8288 := joinValue (e 104) (e 105)
  let v8289 := okVal (.bits 64 0) (add2E v8281 v8288)
  let v8290 := joinValue (e 106) (e 107)
  let v8291 := okVal (.bits 64 0) (add2E v8283 v8290)
  let v8292 := joinValue (e 108) (e 109)
  let v8293 := okVal (.bits 64 0) (add2E v8285 v8292)
  let v8294 := joinValue (e 110) (e 111)
  let v8295 := okVal (.bits 64 0) (add2E v8287 v8294)
  let v8296 := joinValue (e 112) (e 113)
  let v8297 := okVal (.bits 64 0) (add2E v8289 v8296)
  let v8298 := joinValue (e 114) (e 115)
  let v8299 := okVal (.bits 64 0) (add2E v8291 v8298)
  let v8300 := joinValue (e 116) (e 117)
  let v8301 := okVal (.bits 64 0) (add2E v8293 v8300)
  let v8302 := joinValue (e 118) (e 119)
  let v8303 := okVal (.bits 64 0) (add2E v8295 v8302)
  let v8304 := joinValue (e 120) (e 121)
  let v8305 := okVal (.bits 64 0) (add2E v8297 v8304)
  let v8306 := joinValue (e 122) (e 123)
  let v8307 := okVal (.bits 64 0) (add2E v8299 v8306)
  let v8308 := joinValue (e 124) (e 125)
  let v8309 := okVal (.bits 64 0) (add2E v8301 v8308)
  let v8310 := joinValue (e 126) (e 127)
  let v8311 := okVal (.bits 64 0) (add2E v8303 v8310)
  let v8312 := okVal (.bits 64 0) (add2E v8305 v8307)
  let v8313 := okVal (.bits 64 0) (add2E v8309 v8311)
  let v8314 := okVal (.bits 64 0) (add2E v8312 v8313)
  okVal (.bits 32 0) (addE (splitValue 64 v8314).1 (splitValue 64 v8314).2)

theorem stFE (W : Nat → Value) :
    runV W (itsOf pcsFE) 7257 = sumT fun n => W (1231 + n) := by
  kernel_rfl

/-- The registers the first round's tables start from after `FA` (the negated scale). -/
theorem vF0_runV (p : Params) (L : Launch) (g : Nat) (v : V) :
    vF0 p L g v = runV (fun r => if r = 1230 then negS p else vFA p L g v r) (itsOf pcsFB) :=
  rfl

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

/-! The first round's exponentials, P words and row sum in closed form (fork F4). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.Assumption PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section
set_option maxRecDepth 100000


theorem fa_frame7132 (s : Nat) (W : Nat → Value) : runV W (itsFA s) 7132 = W 7132 := by
  kernel_rfl

theorem segC_frameMsk (s : Nat) (W : Nat → Value) :
    mskRegsF.map (runV W (segC s)) = mskRegsF.map W := by
  kernel_rfl

theorem vFA_7132 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vFA p L g v 7132 = w32 (paramW p.scaleLog2Bits) := by
  rw [vFA, pcsFA_eq, chainV_run, fa_frame7132]
  simp [inF]

/-- **The masked elements after `FA`**. -/
theorem vFA_msk {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {n : Nat} (hn : n < 128) :
    vFA p L g v (mskRegsF.getD n 0) = erealValue .f32 (xF p L g v (abiFloat p.invScaleBits) n) := by
  have hl : n < mskRegsF.length := by
    have : mskRegsF.length = 128 := by decide
    omega
  have hC := congrArg (fun l => l[n]?) (segC_frameMsk (tidX L g)
    (runV (W1 p L g v) (segB (tidX L g))))
  have hB := congrArg (fun l => l[n]?) (stB (tidX L g) (W1 p L g v))
  simp only [List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some,
    List.getElem?_range hn, Option.some.injEq] at hC hB
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some, vFA_runV]
  change runV (runV (W1 p L g v) _) _ _ = _
  rw [hC, hB, mskB_eq hp g v hn]

/-- The scale `σ` as a real. -/
abbrev sgm (p : Params) : ℝ := abiFloat p.scaleLog2Bits

/-- The first round's exponent offset `-σ · mg` (`mg` the guarded maximum). -/
@[expose] def cF (p : Params) (L : Launch) (g : Nat) (v : V) : ℝ :=
  gBA (maxTR (xF p L g v (abiFloat p.invScaleBits))) * ((-scl p : ℚ) : ℝ)

/-- **The first round's probability of element `n`**: `2 ^ (σ x_n - σ mg)`, `0` if masked. -/
@[expose] def PF (p : Params) (L : Launch) (g : Nat) (v : V) (n : Nat) : ℝ :=
  pw (xF p L g v (abiFloat p.invScaleBits) n * (sgm p : EReal) + (cF p L g v : EReal))

theorem mulE_rrF {va vb : Value} {x y : ℝ} (ha : readEReal .f32 va = some (.ok (x : EReal)))
    (hb : readEReal .f32 vb = some (.ok (y : EReal))) :
    mulE va vb = .ok (.float .f32 (x * y)) := by
  unfold mulE
  simp [idealMul, ha, hb, bindRead, mulEReal, EReal.coe_ne_top, EReal.coe_ne_bot,
    ← EReal.coe_mul, erealValue, pure, Except.pure]

theorem pairRead_join_ee {x y : EReal} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    pairRead (joinValue (erealValue .f32 x) (erealValue .f32 y)) = some (.ok (x, y)) := by
  simp only [pairRead, split_join_ee hx hy, readEReal_ereal, pure, Except.pure]

theorem sgm_eq (p : Params) : sgm p = ((scl p : ℚ) : ℝ) := rfl

/-- The exponentials of the first round (registers 1231 + n). -/
theorem eW_F {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {n : Nat} (hn : n < 128) :
    eW (fun r => if r = 1230 then negS p else vFA p L g v r) n = .float .f32 (PF p L g v n) := by
  obtain ⟨hσw, hσ0⟩ := scale_word hp
  have hι0 := (invScale_pair hp).2
  have hne : ∀ k, xF p L g v (abiFloat p.invScaleBits) k ≠ ⊤ := xF_ne_top p L g v hι0
  have hm1 : mskRegsF.getD (2 * (n / 2)) 0 ≠ 1230 := by
    have : ∀ k < 128, mskRegsF.getD k 0 ≠ 1230 := by decide
    exact this _ (by omega)
  have hm2 : mskRegsF.getD (2 * (n / 2) + 1) 0 ≠ 1230 := by
    have : ∀ k < 128, mskRegsF.getD k 0 ≠ 1230 := by decide
    exact this _ (by omega)
  have hc : cW (fun r => if r = 1230 then negS p else vFA p L g v r) =
      .float .f32 (cF p L g v) := by
    unfold cW cF
    simp only [show (3685 : Nat) ≠ 1230 by decide, show (7132 : Nat) ≠ 1230 by decide,
      ↓reduceIte, vFA_7132, negE_scale hp, okVal_ok]
    rw [mulE_rrF (fa_sel hp g v) (by simp [negS]; rfl), okVal_ok]
    push_cast; rfl
  unfold eW
  rw [hc]
  simp only [hm1, hm2, show (7132 : Nat) ≠ 1230 by decide, ↓reduceIte, vFA_7132,
    vFA_msk hp g v (show 2 * (n / 2) < 128 by omega),
    vFA_msk hp g v (show 2 * (n / 2) + 1 < 128 by omega), join_ff]
  rw [fma2E_ev (pairRead_join_ee (hne _) (hne _)) (scale_pairF hp) (pairRead_ff _ _) rfl
    hσ0.ne' rfl rfl, okVal_ok]
  have hz : ∀ k, xF p L g v (abiFloat p.invScaleBits) k * (sgm p : EReal) +
      (cF p L g v : EReal) ≠ ⊤ := by
    intro k
    have := hne k
    generalize xF p L g v (abiFloat p.invScaleBits) k = x at this ⊢
    induction x using EReal.rec with
    | bot => rw [EReal.bot_mul_of_pos (EReal.coe_pos.mpr hσ0), EReal.bot_add]; exact bot_ne_top
    | coe r => rw [← EReal.coe_mul, ← EReal.coe_add]; exact EReal.coe_ne_top _
    | top => exact absurd rfl this
  unfold lane
  split
  · rename_i h0
    simp only [split_pair]
    rw [show 2 * (n / 2) = n by omega, ex2E_pw (hz n), okVal_ok]; rfl
  · rename_i h0
    simp only [split_pair]
    rw [show 2 * (n / 2) + 1 = n by omega, ex2E_pw (hz n), okVal_ok]; rfl

/-- The registers the first round's exponent stretch starts from. -/
abbrev W0F (p : Params) (L : Launch) (g : Nat) (v : V) : Nat → Value :=
  fun r => if r = 1230 then negS p else vFA p L g v r

theorem cvW_F {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {k : Nat} (hk : k < 64) :
    cvW (W0F p L g v) k =
      .pair (.float .bf16 (PF p L g v (2 * k))) (.float .bf16 (PF p L g v (2 * k + 1))) := by
  unfold cvW
  rw [eW_F hp g v (by omega), eW_F hp g v (by omega), cvtPE_ff, okVal_ok]

theorem pwordW_F {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {q t : Nat} (hq : q < 4) (ht : t < 16) :
    pwordW (W0F p L g v) q t = .pair (.float .bf16 (PF p L g v (2 * kP q t)))
      (.float .bf16 (PF p L g v (2 * kP q t + 1))) := by
  have h1 : kP q (t - t % 2) < 64 := by unfold kP; omega
  have h2 : kP q (t - t % 2) + 1 < 64 := by unfold kP; omega
  unfold pwordW
  rw [cvW_F hp g v h1, cvW_F hp g v h2]
  simp only [join_pp, split_pair]
  split
  · rename_i h0
    rw [show t - t % 2 = t by omega]
  · rename_i h0
    rw [show kP q (t - t % 2) + 1 = kP q t by unfold kP; omega]

/-- **The first round's P words**: word `t` of P store `q` packs the probabilities of elements
`2 kP q t` (low half) and `2 kP q t + 1`. -/
theorem fP0 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {t : Nat} (ht : t < 16) :
    vF0 p L g v (stF0.getD t 0) = .pair (.float .bf16 (PF p L g v (2 * kP 0 t)))
      (.float .bf16 (PF p L g v (2 * kP 0 t + 1))) := by
  have hl : t < stF0.length := by have : stF0.length = 16 := by decide
                                  omega
  have h := congrArg (fun l => l[t]?) (stFB0 (W0F p L g v))
  simp only [List.getElem?_map, List.getElem?_eq_getElem hl, List.getElem?_range ht,
    Option.map_some, Option.some.injEq] at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some, vF0_runV, h,
    pwordW_F hp g v (by decide) ht]

theorem fP1 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {t : Nat} (ht : t < 16) :
    vF1 p L g v (stF1.getD t 0) = .pair (.float .bf16 (PF p L g v (2 * kP 1 t)))
      (.float .bf16 (PF p L g v (2 * kP 1 t + 1))) := by
  have hl : t < stF1.length := by have : stF1.length = 16 := by decide
                                  omega
  have h := congrArg (fun l => l[t]?) (stFB1 (W0F p L g v))
  simp only [List.getElem?_map, List.getElem?_eq_getElem hl, List.getElem?_range ht,
    Option.map_some, Option.some.injEq] at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  change runV (vF0 p L g v) (itsOf pcsFU1) _ = _
  rw [vF0_runV, h, pwordW_F hp g v (by decide) ht]

theorem fP2 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {t : Nat} (ht : t < 16) :
    vF2 p L g v (stF2.getD t 0) = .pair (.float .bf16 (PF p L g v (2 * kP 2 t)))
      (.float .bf16 (PF p L g v (2 * kP 2 t + 1))) := by
  have hl : t < stF2.length := by have : stF2.length = 16 := by decide
                                  omega
  have h := congrArg (fun l => l[t]?) (stFB2 (W0F p L g v))
  simp only [List.getElem?_map, List.getElem?_eq_getElem hl, List.getElem?_range ht,
    Option.map_some, Option.some.injEq] at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  change runV (runV (vF0 p L g v) (itsOf pcsFU1)) (itsOf pcsFU2) _ = _
  rw [vF0_runV, h, pwordW_F hp g v (by decide) ht]

theorem fP3 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {t : Nat} (ht : t < 16) :
    vF3 p L g v (stF3.getD t 0) = .pair (.float .bf16 (PF p L g v (2 * kP 3 t)))
      (.float .bf16 (PF p L g v (2 * kP 3 t + 1))) := by
  have hl : t < stF3.length := by have : stF3.length = 16 := by decide
                                  omega
  have h := congrArg (fun l => l[t]?) (stFB3 (W0F p L g v))
  simp only [List.getElem?_map, List.getElem?_eq_getElem hl, List.getElem?_range ht,
    Option.map_some, Option.some.injEq] at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  change runV (runV (runV (vF0 p L g v) (itsOf pcsFU1)) (itsOf pcsFU2)) (itsOf pcsFU3) _ = _
  rw [vF0_runV, h, pwordW_F hp g v (by decide) ht]

theorem sumT_float (y : Nat → ℝ) :
    sumT (fun n => .float .f32 (y n)) = .float .f32 (∑ n ∈ Finset.range 128, y n) := by
  simp only [sumT, join_ff, add2E_ff_ff, okVal_ok, split_pair, addE_ffB]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  congr 1
  ring

/-- **The first round's row sum** (`%r6197` after `FE`): the sum of the 128 probabilities. -/
theorem fE {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V) :
    vFE p L g v 7257 = .float .f32 (∑ n ∈ Finset.range 128, PF p L g v n) := by
  have he : ∀ n < 128, vF3 p L g v (1231 + n) = .float .f32 (PF p L g v n) := by
    intro n hn
    have h := congrArg (fun l => l[n]?) (stFBe (W0F p L g v))
    simp only [List.getElem?_map, List.getElem?_range hn, Option.map_some,
      Option.some.injEq] at h
    change runV (runV (runV (vF0 p L g v) (itsOf pcsFU1)) (itsOf pcsFU2)) (itsOf pcsFU3) _ = _
    rw [vF0_runV, h, eW_F hp g v hn]
  change runV (vF3 p L g v) (itsOf pcsFE) 7257 = _
  rw [stFE, ← sumT_float]
  have : (fun n => vF3 p L g v (1231 + n)) = (fun n => if n < 128 then
      Value.float .f32 (PF p L g v n) else vF3 p L g v (1231 + n)) := by
    funext n; split
    · exact he n (by assumption)
    · rfl
  rw [this]
  rfl

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

/-! The first round's mask in the round state's terms (fork F4): the code's mask words are
`Softmax.mword` of `Softmax.mcnt`, so the masked elements are `Softmax.mre` (whose key-count form
is `TraceSoft.first_mask`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.Assumption PTX.Kernels.TmlFa4Fwd.Proof.SoftOps PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section
set_option maxRecDepth 100000

/-- A 32-bit word (`truncBits 32`) and a 32-bit immediate. -/
abbrev tbF (x : BitVec 64) : BitVec 64 := truncBits 32 x
abbrev ikF (k : Int) : BitVec 64 := truncBits 32 (BitVec.ofInt 64 k)

/-- `%r2169`: the used keys before the round's block (from the registers `W`). -/
@[expose] def r2169W (W : Nat → Value) : BitVec 64 :=
  ibinVal .sub true (tbF (bitsOf (W 1224))) (tbF (ibinVal .shl false
    (tbF (ibinVal (.max false) true (tbF (bitsOf (W 1229))) (ikF 0))) (ikF 7)))

/-- The mask's key count (`%r3235`). -/
@[expose] def mcW (s : Nat) (W : Nat → Value) : BitVec 64 :=
  ibinVal (.min false) true (tbF (ibinVal .add true (tbF (ibinVal .add true (tbF (ibinVal .add true
    (tbF (ibinVal .or false (tbF (tbF (tbF (BitVec.ofNat 64 s)) &&& ikF 127))
      (tbF (bitsOf (W 2868)))))
    (tbF (bitsOf (W 1223))))) (tbF (r2169W W)))) (ikF 1))) (tbF (r2169W W))

/-- The mask word of load `k`. -/
@[expose] def wordW (s : Nat) (W : Nat → Value) (k : Nat) : BitVec 64 :=
  ibinVal .shr false (tbF (ikF (-1))) (tbF (ibinVal (.max false) true
    (tbF (ibinVal .sub true (ikF (32 * (k + 1))) (tbF (mcW s W)))) (ikF 0)))

theorem stBw (s : Nat) (W : Nat → Value) :
    (List.range 4).map (fun k => bitsOf (runV W (segB s) (wreg k))) =
      (List.range 4).map (wordW s W) := by
  kernel_rfl

theorem segA_frame (s : Nat) (W : Nat → Value) :
    [1223, 1224, 1229, 2868].map (runV W (segA s)) = [1223, 1224, 1229, 2868].map W := by
  kernel_rfl

theorem tb_tb (x : BitVec 64) : truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  omega

theorem W1_ints (p : Params) (L : Launch) (g : Nat) (v : V) :
    W1 p L g v 1223 = w32 (sub32 v.sc.c0 v.sc.c1) ∧ W1 p L g v 1224 = w32 v.ukw ∧
      W1 p L g v 1229 = w32 (Control.r169 p L g v.ctl) ∧
      W1 p L g v 2868 = w32 (Control.r1808 p L g v.ctl) := by
  have h := segA_frame (tidX L g) (inF p L g v)
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [W1, h1]; simp [inF]
  · rw [W1, h2]; simp [inF]
  · rw [W1, h3]; simp [inF]
  · rw [W1, h4]; simp [inF]

theorem mcW_eq (p : Params) (L : Launch) (g : Nat) (v : V) :
    mcW (tidX L g) (W1 p L g v) = mcnt p L g v := by
  obtain ⟨h1, h2, h3, h4⟩ := W1_ints p L g v
  simp only [mcW, r2169W, h1, h2, h3, h4, bitsOf, mcnt, ibinVal, tbF, ikF, tb_tb, ite_true,
    min32, addi, add32, or32, andi, sub32, shl, maxi, max32, r32, i32, tidW, tidX]

theorem wordW_eq (p : Params) (L : Launch) (g : Nat) (v : V) (k : Nat) :
    wordW (tidX L g) (W1 p L g v) k = mword k (mcnt p L g v) := by
  rw [wordW, mcW_eq]
  simp only [mword, mshift, ibinVal, tbF, ikF, tb_tb, sub32, r32, i32,
    Bool.false_eq_true, ↓reduceIte]

theorem wordF_eq (p : Params) (L : Launch) (g : Nat) (v : V) {k : Nat} (hk : k < 4) :
    wordF p L g v k = mword k (mcnt p L g v) := by
  have h := congrArg (fun l => l[k]?) (stBw (tidX L g) (W1 p L g v))
  simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some,
    Option.some.injEq] at h
  rw [wordF, h, wordW_eq]

/-- **The first round's masked elements are the round state's `mre`** (the key-count form is
`TraceSoft.first_mask`). -/
theorem xF_mre (p : Params) (L : Launch) (g : Nat) (v : V) (ι : ℝ) {n : Nat} (hn : n < 128) :
    xF p L g v ι n = mre (n / 32) (mcnt p L g v) (n % 32) (feF v ι n) := by
  unfold xF keepF
  rw [wordF_eq p L g v (by omega)]
  unfold bitPick mre mkeep0 mdrop mdrop31
  simp only [andi, r32, i32]
  by_cases h0 : n % 32 = 0
  · simp only [h0, ↓reduceIte]
  · by_cases h1 : n % 32 < 31
    · simp only [h0, h1, ↓reduceIte]
      split <;> simp_all
    · simp only [h0, h1, ↓reduceIte]
      split <;> simp_all

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

/-! The first round's mask against the key count (fork F4). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data.S9
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The scale-pair word `%r8692`: both halves hold the scale word. -/
abbrev scalePair (p : Params) : Value :=
  joinValue (w32 (paramW p.scaleLog2Bits)) (w32 (paramW p.scaleLog2Bits))

/-- A register-equality site invariant (exposed copy of `RegEq`). -/
@[expose] def FixEq (fixed : List (Nat × Value)) (t : TState) : Prop :=
  ∀ r v, (r, v) ∈ fixed → t.regs r = some v

/-- **A register-equality invariant holds along a typed run** whose writes avoid its registers
(`regEq_along` for `FixEq`). -/
theorem fixEq_along {K : Kernel} {A : List Assumption} {ideal decline : List Assumption.FloatForm}
    {approx : List Assumption.ApproxForm} {rules : List (Nat × TypedLocalRule)}
    {writes : List Nat} {envOut : List (Nat × VTag)} {fixed : List (Nat × Value)}
    {pc : Nat} {env : List (Nat × VTag)} {path : List (Nat × Instr)} {t : TState}
    (hfix : ∀ r v, (r, v) ∈ fixed → r ∉ writes)
    (hc : checkCodeTable K path)
    (hchk : checkTypedIdealGoWith ideal approx pc env writes path envOut rules decline = true)
    (hRules : ∀ p ins rule, (p, ins) ∈ path → rules.lookup p = some rule →
      rule.Sound A L g p ins (FixEq fixed))
    (hOps : ∀ p ins, (p, ins) ∈ path → rules.lookup p = none →
      ∀ s, s.pc = p → TypedOpRules A L g s ins.op ideal decline approx)
    (hpc : t.pc = pc) (hf : t.fault = none) (ht : EnvTyped env t) (h0 : FixEq fixed t) :
    ∀ n u, n < path.length → run K A L g n t = some u → FixEq fixed u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hn hu
    have hcT : checkCodeTable K (path.take n) := by
      unfold checkCodeTable at hc ⊢
      have := congrArg (List.take n) hc
      simpa [List.map_take] using this
    obtain ⟨t', hr', -, -, -, hfr⟩ := runPath_typedIdealGo_rules_sound (K := K) (A := A)
      (L := L) (g := g) (siteInv := FixEq fixed) (envOut := []) hcT (check_take n hchk)
      (fun p ins rule hm hl => hRules p ins rule (List.mem_of_mem_take hm) hl)
      (fun p ins hm hl => hOps p ins (List.mem_of_mem_take hm) hl)
      (fun m v hm hv => by
        rw [List.length_take] at hm
        exact ih m (by omega) v (by omega) hv) hpc hf ht
    have hl : (path.take n).length = n := by simp; omega
    rw [hl, hu] at hr'
    cases hr'
    intro r v hm
    rw [hfr r (hfix r v hm)]
    exact h0 r v hm

/-- The `fma.rn.f32x2` override with the scale pair. -/
@[expose] def ruleFma2S (d a c : Nat) : TypedLocalRule :=
  TypedLocalRule.write [(a, .floatPair .f32), (c, .floatPair .f32)] d (.floatPair .f32)

private theorem typed2 {a c : Nat} {t : TState}
    (h : EnvTyped [(a, .floatPair .f32), (c, .floatPair .f32)] t) (hac : a ≠ c) :
    (∃ x0 x1, t.regs a = some (.pair (.float .f32 x0) (.float .f32 x1))) ∧
      ∃ z0 z1, t.regs c = some (.pair (.float .f32 z0) (.float .f32 z1)) := by
  obtain ⟨va, ha, x0, x1, rfl⟩ := h a (.floatPair .f32) (by simp [List.lookup])
  obtain ⟨vc, hc, z0, z1, rfl⟩ := h c (.floatPair .f32)
    (by simp [List.lookup, beq_false_of_ne (Ne.symm hac)])
  exact ⟨⟨x0, x1, ha⟩, z0, z1, hc⟩

theorem ruleFma2S_sound (hp : Pre p L m) {pc d a c : Nat} (hsw : pc ∉ Assumptions.swExp2Sites)
    (hac : a ≠ c) :
    (ruleFma2S d a c).Sound Assumptions.all L g pc ⟨none, fma2Op d a 8692 c⟩
      (FixEq [(8692, scalePair p)]) := by
  apply TypedLocalRule.sound_write
  intro t ht _ hi htag
  have h92 : t.regs 8692 = some (scalePair p) := by
    exact hi 8692 _ (by simp)
  obtain ⟨⟨x0, x1, ha⟩, z0, z1, hc⟩ := typed2 htag hac
  refine ⟨.pair (.float .f32 (x0 * abiFloat p.scaleLog2Bits + z0))
    (.float .f32 (x1 * abiFloat p.scaleLog2Bits + z1)), ?_, _, _, rfl⟩
  rw [exec_fma2 (by rw [ht]; exact hsw) ha h92 hc, fma2E_sc hp]
  rfl

/-- The `mov.b64 d, {a, b}` override packing two BF16 pair words (`cvt.rn.bf16x2.f32` outputs):
an eight-byte pair of four-byte FP32-width data words. -/
@[expose] def rulePackBf (d a b : Nat) : TypedLocalRule :=
  TypedLocalRule.write [(a, .floatPair .bf16), (b, .floatPair .bf16)] d .floatDataPair

/-- The pack instruction. -/
abbrev packOp (d a b : Nat) : Op := .move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩

private theorem datum_bf (x y : ℝ) :
    FloatDatum .f32 (.pair (.float .bf16 x) (.float .bf16 y)) :=
  .inl ⟨by simp [Value.bytes, FloatFmt.bytes], by simp [Value.bitPattern]⟩

theorem rulePackBf_sound {pc d a b : Nat} (hsw : pc ∉ Assumptions.swExp2Sites) (hab : a ≠ b)
    {siteInv : TState → Prop} :
    (rulePackBf d a b).Sound Assumptions.all L g pc ⟨none, packOp d a b⟩ siteInv := by
  apply TypedLocalRule.sound_write
  intro t ht _ _ htag
  obtain ⟨va, ha, x0, x1, rfl⟩ := htag a (.floatPair .bf16) (by simp [List.lookup])
  obtain ⟨vb, hb, y0, y1, rfl⟩ := htag b (.floatPair .bf16)
    (by simp [List.lookup, beq_false_of_ne (Ne.symm hab)])
  refine ⟨.pair (.pair (.float .bf16 x0) (.float .bf16 x1))
    (.pair (.float .bf16 y0) (.float .bf16 y1)), ?_, _, _, rfl, datum_bf _ _, datum_bf _ _⟩
  rw [exec_pack (by rw [ht]; exact hsw) ha hb]
  simp [Value.bytes, FloatFmt.bytes, joinValue]

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data.S9

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data.S10
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX.Assumption

noncomputable section

variable {L : Launch} {g : Nat}

/-- **The probability packs** (`cvt.rn.bf16x2.f32` at the `bf16Convert` sites) of two FP32
payloads give a BF16 pair (`TypedLocalRule.bf16Pack`). -/
theorem ruleCvtP_sound {pc d a b : Nat} (hsw : pc ∉ Assumptions.swExp2Sites)
    (hpp : Assumptions.probPackSites.contains pc = true) {siteInv : TState → Prop} :
    (TypedLocalRule.bf16Pack d a b).Sound Assumptions.all L g pc
      ⟨none, .cvt (bf16PackInstr d a b)⟩ siteInv :=
  TypedLocalRule.sound_bf16Pack fun t x y hp _ ha hb => by
    subst hp
    have h := exec_cvtP (L := L) (g := g) (t := t) hsw hpp (d := d) ha hb
    change execLocalA Assumptions.all L g t (.cvt (cvtPC d a b)) = _
    rw [h, cvtPE_fin rfl rfl]
    rfl


theorem lookup_const_none {tg : VTag} {r : Nat} : ∀ {l : List Nat}, r ∉ l →
    (l.map (·, tg)).lookup r = none
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.mem_cons, not_or] at h
    have : (r == a) = false := by simpa using h.1
    simp only [List.map_cons, List.lookup_cons, this]
    exact lookup_const_none h.2

/-- The typed rule of a software `exp2` instance `m` starting at `pc`: real-or-`-∞` lane inputs,
FP32 lane outputs, the rest of the instance's registers clobbered. -/
@[expose] def segRule (m : SegMatch CuteSlot) (pc : Nat) : TypedLocalRule where
  length := m.stop - pc
  needs := (m.shape.io.map fun p => segReg m p.1).map (·, .floatOrNegInf)
  outputs := (m.shape.io.map fun p => segReg m p.2).map (·, .float .f32)
  clobbers := segW m

/-- The site invariant a software `exp2` instance needs: a clean sub-step and accumulator, and
the constants of a reusing shape. -/
@[expose] def SegInv (m : SegMatch CuteSlot) (t : TState) : Prop :=
  t.sub = 0 ∧ t.acc = [] ∧
    (m.shape.defines = true ∨ ∀ p ∈ m.shape.consts, t.regs (segReg m p.1) = some p.2)

theorem segRule_sound {pc : Nat} {m : SegMatch CuteSlot} {ins : Instr}
    (hs : Assumptions.swExp2Sites.contains pc = true)
    (hm : cuteExp2.matchAt kernel pc = some m) (hst : pc ≤ m.stop)
    (hno : (m.shape.io.map fun p => segReg m p.2).Nodup) {siteInv : TState → Prop}
    (hsi : ∀ t, t.pc = pc → siteInv t → SegInv m t) :
    (segRule m pc).Sound Assumptions.all L g pc ins siteInv := by
  apply TypedLocalRule.sound_of_segment
  intro t hp hf hi ht
  obtain ⟨hsub, hacc, hdef⟩ := hsi t hp hi
  have hseg := segRule_all (L := L) (g := g) (hp ▸ hs) hsub hacc (hp ▸ hm)
  have hin : ∀ p ∈ m.shape.io, ∃ v, t.regs (segReg m p.1) = some v ∧
      ∃ x, Assumptions.swExp2Lane v = .ok x := by
    intro p hpm
    obtain ⟨v, hv, hsat⟩ := ht (segReg m p.1) .floatOrNegInf
      (lookup_const (List.mem_map.mpr ⟨p, hpm, rfl⟩))
    refine ⟨v, hv, ?_⟩
    rcases hsat with h | ⟨x, rfl⟩
    · exact SoftOps.swExp2Lane_ok (.inr h)
    · exact SoftOps.swExp2Lane_ok (.inl ⟨x, rfl⟩)
  obtain ⟨u, hu⟩ := SoftOps.execSwExp2_ok hdef hin
  refine ⟨u, by rw [hseg, hu], ?_⟩
  let V : Nat → Value := fun r => (t.regs r).getD (.bits 32 0)
  have hV : ∀ p ∈ m.shape.io, t.regs (segReg m p.1) = some (V (segReg m p.1)) := by
    intro p hpm
    obtain ⟨v, hv, -⟩ := hin p hpm
    simp [V, hv]
  unfold Assumptions.execSwExp2 at hu
  simp only [bind, Except.bind, pure, Except.pure] at hu
  split at hu <;> (try (exfalso; rename_i hc; exact hc hdef))
  generalize hO : List.mapM (m := Except Fault) _ m.shape.io = O at hu
  rcases O with f | outs
  · cases hu
  simp only [Except.ok.injEq] at hu
  subst hu
  have hout := sw_outs m.shape.io hV outs hO
  subst hout
  refine ⟨by simp only [segRule]; omega, hf, ?_, ?_⟩
  · intro r tg hl
    simp only [segRule] at hl
    have hr : r ∈ m.shape.io.map fun p => segReg m p.2 := by
      by_contra hn
      rw [lookup_const_none hn] at hl; cases hl
    rw [lookup_const hr] at hl
    cases hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    refine ⟨_, ?_, swLane (V (segReg m x.1)), rfl⟩
    simp only
    rw [List.foldl_map]
    exact foldlF_mem (k := fun p : CuteSlot × CuteSlot => segReg m p.2)
      (val := fun p => some (Value.float .f32 (swLane (V (segReg m p.1))))) _ hno x hx
  · intro r hr
    simp only [TypedLocalRule.writes, segRule, segW, segKeys, List.map_map, List.mem_append,
      not_or] at hr
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hr
    have h1' : r ∉ m.shape.io.map fun p => segReg m p.2 := by
      intro hm'; exact h1 (by simpa [Function.comp_def] using hm')
    simp only
    rw [List.foldl_map]
    refine (foldlF_other (k := fun p : CuteSlot × CuteSlot => segReg m p.2)
      (val := fun p => some (Value.float .f32 (swLane (V (segReg m p.1))))) _ h1').trans ?_
    have hw := foldlF_other (R := t.regs) (k := segReg m) (val := fun _ => none) _ h4
    split
    · rename_i hdef'
      refine (foldlF_other (k := fun p : CuteSlot × Value => segReg m p.1)
        (val := fun p => some p.2) _ (by simpa [hdef'] using h3)).trans hw
    · exact hw

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data.S10


namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data.S10
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX.Assumption PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data.S9

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

/-! ## The plain round's exponent stretch (pcs 6892 to 7416): override tables -/

/-- The `fma.rn.f32x2` sites with the scale pair: (pc, d, a, c). -/
@[expose] def fmaPB : List (Nat × Nat × Nat × Nat) :=
  [(6894, 8693, 8690, 8691), (6896, 8694, 8689, 8691), (6898, 8695, 8688, 8691),
   (6900, 8696, 8687, 8691), (6902, 8697, 7431, 8691), (6904, 8698, 7432, 8691),
   (6906, 8699, 7433, 8691), (6908, 8700, 7434, 8691), (6910, 8701, 7435, 8691),
   (6912, 8702, 7436, 8691), (6914, 8703, 7437, 8691), (6916, 8704, 7438, 8691),
   (6918, 8705, 7439, 8691), (6920, 8706, 7440, 8691), (6922, 8707, 7441, 8691),
   (6924, 8708, 7442, 8691), (6926, 8709, 7443, 8691), (6928, 8710, 7444, 8691),
   (6930, 8711, 7445, 8691), (6932, 8712, 7446, 8691), (6934, 8713, 7447, 8691),
   (6936, 8714, 7448, 8691), (6938, 8715, 7449, 8691), (6940, 8716, 7450, 8691),
   (6942, 8717, 7451, 8691), (6944, 8718, 7452, 8691), (6946, 8719, 7453, 8691),
   (6948, 8720, 7454, 8691), (6950, 8721, 7455, 8691), (6952, 8722, 7456, 8691),
   (6954, 8723, 7457, 8691), (6956, 8724, 7458, 8691), (6958, 8725, 7459, 8691),
   (6960, 8726, 7460, 8691), (6962, 8727, 7461, 8691), (6964, 8728, 7462, 8691),
   (6966, 8729, 7463, 8691), (6968, 8730, 7464, 8691), (6970, 8731, 7465, 8691),
   (6972, 8732, 7466, 8691), (6974, 8733, 7467, 8691), (6976, 8734, 7468, 8691),
   (6978, 8735, 7469, 8691), (6980, 8736, 7470, 8691), (6982, 8737, 7471, 8691),
   (6984, 8738, 7472, 8691), (6986, 8739, 7473, 8691), (6988, 8740, 7474, 8691),
   (6990, 8741, 7475, 8691), (6992, 8742, 7476, 8691), (6994, 8743, 7477, 8691),
   (6996, 8744, 7478, 8691), (6998, 8745, 7479, 8691), (7000, 8746, 7480, 8691),
   (7002, 8747, 7481, 8691), (7004, 8748, 7482, 8691), (7006, 8749, 7483, 8691),
   (7008, 8750, 7484, 8691), (7010, 8751, 7485, 8691), (7012, 8752, 7486, 8691),
   (7014, 8753, 7487, 8691), (7016, 8754, 7488, 8691), (7018, 8755, 7489, 8691),
   (7020, 8756, 7490, 8691)]

/-- The packs of BF16 pair words: (pc, d, a, b). -/
@[expose] def packPB : List (Nat × Nat × Nat × Nat) :=
  [(7056, 8757, 5649, 5648), (7059, 8758, 5651, 5650), (7062, 8759, 5653, 5652),
   (7065, 8760, 5655, 5654), (7068, 8761, 5657, 5656), (7071, 8762, 5659, 5658),
   (7074, 8763, 5661, 5660), (7077, 8764, 5663, 5662), (7198, 8798, 5678, 5677),
   (7201, 8799, 5680, 5679), (7204, 8800, 5682, 5681), (7207, 8801, 5684, 5683),
   (7210, 8802, 5686, 5685), (7213, 8803, 5688, 5687), (7216, 8804, 5690, 5689),
   (7219, 8805, 5692, 5691), (7330, 8834, 5702, 5701), (7333, 8835, 5704, 5703),
   (7336, 8836, 5706, 5705), (7339, 8837, 5708, 5707), (7342, 8838, 5710, 5709),
   (7345, 8839, 5712, 5711), (7348, 8840, 5714, 5713), (7351, 8841, 5716, 5715),
   (7386, 8842, 5718, 5717), (7389, 8843, 5720, 5719), (7392, 8844, 5722, 5721),
   (7395, 8845, 5724, 5723), (7398, 8846, 5726, 5725), (7401, 8847, 5728, 5727),
   (7404, 8848, 5730, 5729), (7407, 8849, 5732, 5731)]

/-- The probability packs `cvt.rn.bf16x2.f32`: (pc, d, a, b). -/
@[expose] def cvtPB : List (Nat × Nat × Nat × Nat) :=
  [(7054, 5648, 1496, 1495), (7055, 5649, 1494, 1493), (7057, 5650, 1500, 1499),
   (7058, 5651, 1498, 1497), (7060, 5652, 1504, 1503), (7061, 5653, 1502, 1501),
   (7063, 5654, 1508, 1507), (7064, 5655, 1506, 1505), (7066, 5656, 1512, 1511),
   (7067, 5657, 1510, 1509), (7069, 5658, 1516, 1515), (7070, 5659, 1514, 1513),
   (7072, 5660, 1520, 1519), (7073, 5661, 1518, 1517), (7075, 5662, 1524, 1523),
   (7076, 5663, 1522, 1521), (7196, 5677, 5137, 5134), (7197, 5678, 5131, 5128),
   (7199, 5679, 5149, 5146), (7200, 5680, 5143, 5140), (7202, 5681, 1528, 1527),
   (7203, 5682, 1526, 1525), (7205, 5683, 1532, 1531), (7206, 5684, 1530, 1529),
   (7208, 5685, 1536, 1535), (7209, 5686, 1534, 1533), (7211, 5687, 1540, 1539),
   (7212, 5688, 1538, 1537), (7214, 5689, 1544, 1543), (7215, 5690, 1542, 1541),
   (7217, 5691, 1548, 1547), (7218, 5692, 1546, 1545), (7328, 5701, 5161, 5158),
   (7329, 5702, 5155, 5152), (7331, 5703, 5173, 5170), (7332, 5704, 5167, 5164),
   (7334, 5705, 1552, 1551), (7335, 5706, 1550, 1549), (7337, 5707, 1556, 1555),
   (7338, 5708, 1554, 1553), (7340, 5709, 1560, 1559), (7341, 5710, 1558, 1557),
   (7343, 5711, 1564, 1563), (7344, 5712, 1562, 1561), (7346, 5713, 1568, 1567),
   (7347, 5714, 1566, 1565), (7349, 5715, 1572, 1571), (7350, 5716, 1570, 1569),
   (7384, 5717, 1576, 1575), (7385, 5718, 1574, 1573), (7387, 5719, 1580, 1579),
   (7388, 5720, 1578, 1577), (7390, 5721, 1584, 1583), (7391, 5722, 1582, 1581),
   (7393, 5723, 1588, 1587), (7394, 5724, 1586, 1585), (7396, 5725, 1592, 1591),
   (7397, 5726, 1590, 1589), (7399, 5727, 1596, 1595), (7400, 5728, 1594, 1593),
   (7402, 5729, 1600, 1599), (7403, 5730, 1598, 1597), (7405, 5731, 1604, 1603),
   (7406, 5732, 1602, 1601)]

/-- The override rules of the stretch. -/
@[expose] def rulesPB : List (Nat × TypedLocalRule) :=
  fmaPB.map (fun e => (e.1, ruleFma2S e.2.1 e.2.2.1 e.2.2.2)) ++
  packPB.map (fun e => (e.1, rulePackBf e.2.1 e.2.2.1 e.2.2.2)) ++
  cvtPB.map (fun e => (e.1, TypedLocalRule.bf16Pack e.2.1 e.2.2.1 e.2.2.2))

theorem fmaPB_code : fmaPB.map (fun e => kernel.code[e.1]?) =
    fmaPB.map (fun e => some ⟨none, fma2Op e.2.1 e.2.2.1 8692 e.2.2.2⟩) := by kernel_rfl
theorem packPB_code : packPB.map (fun e => kernel.code[e.1]?) =
    packPB.map (fun e => some ⟨none, packOp e.2.1 e.2.2.1 e.2.2.2⟩) := by kernel_rfl
theorem cvtPB_code : cvtPB.map (fun e => kernel.code[e.1]?) =
    cvtPB.map (fun e => some ⟨none, .cvt (bf16PackInstr e.2.1 e.2.2.1 e.2.2.2)⟩) := by kernel_rfl

theorem fmaPB_ok : ∀ e ∈ fmaPB, e.1 ∉ Assumptions.swExp2Sites ∧ e.2.2.1 ≠ e.2.2.2 := by
  decide +kernel
theorem packPB_ok : ∀ e ∈ packPB, e.1 ∉ Assumptions.swExp2Sites ∧ e.2.2.1 ≠ e.2.2.2 := by
  decide +kernel
theorem cvtPB_ok : ∀ e ∈ cvtPB, e.1 ∉ Assumptions.swExp2Sites ∧
    Assumptions.probPackSites.contains e.1 = true := by decide +kernel

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data.S10

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data.S10
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX.Assumption PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data.S9

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

/-! ## The first piece of the stretch (pcs 6892 to 7090) -/

/-- Use the certified chunked lookup for the shard containing the exponent stretch. -/
@[expose] def instrK (pc : Nat) : Option Instr :=
  if Cert.Shard5.basePc ≤ pc ∧ pc < Cert.Shard6.basePc then CodeLookup.shard5Instr pc
  else kernel.code[pc]?

private theorem instrK_sound {pc : Nat} {ins : Instr} (h : instrK pc = some ins) :
    kernel.code[pc]? = some ins := by
  unfold instrK at h
  split at h
  · exact shard_code Cert.Shard5.shardCode_ok ((CodeLookup.shard5Instr_eq pc) ▸ h)
  · exact h

/-- The straight path of `n` instructions from `lo`, read from the kernel. -/
@[expose] def pathK (lo n : Nat) : List (Nat × Instr) :=
  (List.range n).filterMap fun i => (instrK (lo + i)).map ((lo + i), ·)

theorem mem_pathK {lo n q : Nat} {ins : Instr} (h : (q, ins) ∈ pathK lo n) :
    kernel.code[q]? = some ins ∧ lo ≤ q ∧ q < lo + n := by
  simp only [pathK, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff,
    Prod.mk.injEq] at h
  obtain ⟨i, hi, x, hx, rfl, rfl⟩ := h
  exact ⟨instrK_sound hx, by omega, by omega⟩

theorem code_pathK (lo n : Nat) : checkCodeTable kernel (pathK lo n) := by
  unfold checkCodeTable
  apply List.map_congr_left
  intro e he
  exact (mem_pathK he).1

/-- The environment the typed checker reaches at the end of a path (`none` if it rejects). -/
@[expose] def absRunE (rules : List (Nat × TypedLocalRule)) (env : List (Nat × VTag)) :
    List (Nat × Instr) → Option (List (Nat × VTag))
  | [] => some env
  | (q, ins) :: rest => match rules.lookup q with
    | some rule => absRunE rules (afterGuard env (rule.after env) rule.writes ins.guard) rest
    | none => match absStepOpIdealWith idealT approxT env ins.op idealT with
      | some (env', ws) => absRunE rules (afterGuard env env' ws ins.guard) rest
      | none => none

/-- The score pairs of the plain round. -/
@[expose] def pairsPB : List Nat := [8690, 8689, 8688, 8687] ++ (List.range 60).map (7431 + ·)

/-- The tags at pc 6892 (`narr .plain`'s successor). -/
@[expose] def envPB : List (Nat × VTag) :=
  pairsPB.map (·, .floatPair .f32) ++
  [(5514, .float .f32), (1230, .float .f32), (7133, .bits 32), (5177, .bits 32),
   (5176, .bits 32), (2535, .bits 32), (7255, .floatOrNegInf), (7256, .floatOrNegInf),
   (7257, .float .f32)]

/-- The tags at pc 7090 (the first software `exp2` instance). -/
@[expose] def envB1 : List (Nat × VTag) := (absRunE rulesPB envPB (pathK 6892 198)).getD []

/-- The registers the first piece writes. -/
@[expose] def writesB1 : List Nat :=
  ((List.range 198).filterMap fun i => instrK (6892 + i)).flatMap fun ins =>
    PTX.Proof.writesRegs ins.op

theorem acceptB1 : checkTypedIdealPathWith idealT approxT envPB (pathK 6892 198) writesB1 envB1
    rulesPB idealT = true := by decide +kernel


theorem lookup_tab {f : Nat → Nat → Nat → TypedLocalRule} {q : Nat} {rule : TypedLocalRule} :
    ∀ {tab : List (Nat × Nat × Nat × Nat)},
      (tab.map fun e => (e.1, f e.2.1 e.2.2.1 e.2.2.2)).lookup q = some rule →
      ∃ e ∈ tab, e.1 = q ∧ rule = f e.2.1 e.2.2.1 e.2.2.2
  | [], h => by cases h
  | e :: tab, h => by
    simp only [List.map_cons, List.lookup_cons] at h
    by_cases hb : q = e.1
    · subst hb
      simp only [beq_self_eq_true, Option.some.injEq] at h
      exact ⟨e, by simp, rfl, h.symm⟩
    · have : (q == e.1) = false := by simpa using hb
      rw [this] at h
      obtain ⟨e', he', h1, h2⟩ := lookup_tab h
      exact ⟨e', by simp [he'], h1, h2⟩

theorem lookup_append_cases {l₂ : List (Nat × TypedLocalRule)} {q : Nat}
    {rule : TypedLocalRule} : ∀ {l₁ : List (Nat × TypedLocalRule)},
    (l₁ ++ l₂).lookup q = some rule → l₁.lookup q = some rule ∨ l₂.lookup q = some rule
  | [], h => .inr h
  | (k, v) :: l, h => by
    simp only [List.cons_append, List.lookup] at h ⊢
    cases hb : (q == k) <;> simp only [hb] at h ⊢
    · exact lookup_append_cases h
    · exact .inl h

theorem map_eq_at {α β : Type} {f g : α → β} {l : List α} (h : l.map f = l.map g) {x : α}
    (hx : x ∈ l) : f x = g x := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 hx

/-- **The override rules of the stretch are sound** under the scale-pair invariant. -/
theorem ruleSoundPB (hp : Pre p L m) {q : Nat} {ins : Instr} {rule : TypedLocalRule}
    (hc : kernel.code[q]? = some ins) (hl : rulesPB.lookup q = some rule) :
    rule.Sound Assumptions.all L g q ins (FixEq [(8692, scalePair p)]) := by
  rcases lookup_append_cases hl with hl | hl
  · rcases lookup_append_cases hl with hl | hl
    · obtain ⟨e, he, rfl, rfl⟩ := lookup_tab hl
      have hcode := map_eq_at fmaPB_code he
      rw [hc, Option.some.injEq] at hcode
      subst hcode
      obtain ⟨hsw, hac⟩ := fmaPB_ok e he
      exact ruleFma2S_sound hp hsw hac
    · obtain ⟨e, he, rfl, rfl⟩ := lookup_tab hl
      have hcode := map_eq_at packPB_code he
      rw [hc, Option.some.injEq] at hcode
      subst hcode
      obtain ⟨hsw, hab⟩ := packPB_ok e he
      exact rulePackBf_sound hsw hab
  · obtain ⟨e, he, rfl, rfl⟩ := lookup_tab hl
    have hcode := map_eq_at cvtPB_code he
    rw [hc, Option.some.injEq] at hcode
    subst hcode
    obtain ⟨hsw, hpp⟩ := cvtPB_ok e he
    exact ruleCvtP_sound hsw hpp

theorem opsB1_ok : ((List.range 198).all fun i => (rulesPB.lookup (6892 + i)).isSome ||
    (!Assumptions.swExp2Sites.contains (6892 + i) &&
      !Assumptions.lg2Sites.contains (6892 + i) &&
      !Assumptions.biasWidenSites.contains (6892 + i) &&
      !Assumptions.probPackSites.contains (6892 + i))) = true := by decide +kernel

theorem opSites {lo n : Nat} {rules : List (Nat × TypedLocalRule)}
    (h : ((List.range n).all fun i => (rules.lookup (lo + i)).isSome ||
      (!Assumptions.swExp2Sites.contains (lo + i) && !Assumptions.lg2Sites.contains (lo + i) &&
        !Assumptions.biasWidenSites.contains (lo + i) &&
        !Assumptions.probPackSites.contains (lo + i))) = true)
    {q : Nat} {ins : Instr} (hm : (q, ins) ∈ pathK lo n) (hn : rules.lookup q = none) :
    q ∉ Assumptions.swExp2Sites ∧ Assumptions.lg2Sites.contains q = false ∧
      Assumptions.biasWidenSites.contains q = false ∧
      Assumptions.probPackSites.contains q = false := by
  obtain ⟨-, h1, h2⟩ := mem_pathK hm
  have := List.all_eq_true.mp h (q - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (q - lo) = q by omega, hn] at this
  simp only [Option.isSome_none, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at this
  obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := this
  exact ⟨by simpa using h3, h4, h5, h6⟩

theorem opSoundB1 {q : Nat} {ins : Instr} (hm : (q, ins) ∈ pathK 6892 198)
    (hn : rulesPB.lookup q = none) (s : TState) (hs : s.pc = q) :
    TypedOpRules Assumptions.all L g s ins.op idealT idealT approxT := by
  obtain ⟨a, b, c, d⟩ := opSites (lo := 6892) (n := 198) (rules := rulesPB) opsB1_ok hm hn
  subst hs
  exact typedOpRules a b c d ins.op

theorem acceptGoB1 : checkTypedIdealGoWith idealT approxT 6892 envPB writesB1 (pathK 6892 198)
    envB1 rulesPB idealT = true := by decide +kernel

theorem startB1 : (pathK 6892 198).head?.map Prod.fst = some 6892 := by decide +kernel

theorem finishB1 : 7090 = 6892 + typedPathSpan rulesPB (pathK 6892 198) := by decide +kernel

/-- **The first piece of the exponent stretch is a strict typed run** (pcs 6892 to 7090). -/
@[expose] def blockB1 (hp : Pre p L m) :
    TypedBlock kernel Assumptions.all L g 6892 7090 envPB envB1 where
  path := pathK 6892 198
  writes := writesB1
  ideal := idealT
  approx := approxT
  decline := idealT
  rules := rulesPB
  siteInv := FixEq [(8692, scalePair p)]
  code := code_pathK 6892 198
  start := .inl startB1
  finish := finishB1
  accept := acceptB1
  ruleSound := fun _ _ _ hm hl => ruleSoundPB hp (mem_pathK hm).1 hl
  opSound := fun _ _ hm hn s hs => opSoundB1 hm hn s hs

theorem keepB1 : writesB1.contains 8692 = false := by decide +kernel

set_option maxRecDepth 16384 in
/-- **The first piece lands strictly** at the first software `exp2` instance (pc 7090), from the
tags of `envPB` and the scale pair in `%r8692`. -/
theorem landsB1 (hp : Pre p L m) {t : TState} (hpc : t.pc = 6892) (hf : t.fault = none)
    (ht : EnvTyped envPB t) (h92 : t.regs 8692 = some (scalePair p)) :
    LandsS kernel Assumptions.all L g t 7090 envB1 writesB1 := by
  refine lands_of_block (blockB1 (L := L) (g := g) hp) hpc hf ht ?_
  exact fixEq_along (fixed := [(8692, scalePair p)]) (writes := writesB1)
    (fun r v hm => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      simpa using keepB1)
    (path := pathK 6892 198) (code_pathK 6892 198) acceptGoB1
    (fun _ _ _ hm hl => ruleSoundPB hp (mem_pathK hm).1 hl)
    (fun _ _ hm hn s hs => opSoundB1 hm hn s hs)
    hpc hf ht (fun r v hm => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact h92)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data.S10


/-! # Round closed forms as fold inputs -/


/-! # The rounds' probabilities in the online-fold vocabulary (fork A6)

The closed forms of the softmax rounds (`PF`, `fE`, `xPB`, `pe_plain`) restated through
`Math.prob`/`Math.scale`/`Math.weight`, the inputs of `Math.fold_of_rounds`. -/
