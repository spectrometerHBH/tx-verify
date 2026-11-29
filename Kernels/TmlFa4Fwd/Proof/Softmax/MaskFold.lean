-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Assumptions
public import Kernels.TmlFa4Fwd.Proof.Softmax.MaskSeg
import Kernels.TmlFa4Fwd.Proof.Cert.Code7
import Kernels.TmlFa4Fwd.Proof.Cert.Code8
import Kernels.TmlFa4Fwd.Proof.Epilogue.Base

public section

/-! # The masked maximum's fold

The `max.f32` tree over the 128 masked elements (pcs 4329 to 4395): from the masked elements,
the row maximum `%r6196` is `erealValue .f32 (foldM m (bpe bf sc))`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false


private def foldE0_0 (e : Nat → EReal) : EReal :=
  let a3620 := max (e 0) (e 1)
  let a3624 := max (max a3620 (e 8)) (e 9)
  let a3628 := max (max a3624 (e 16)) (e 17)
  let a3632 := max (max a3628 (e 24)) (e 25)
  a3632

private def foldE0_1 (e : Nat → EReal) : EReal :=
  let a3621 := max (e 2) (e 3)
  let a3625 := max (max a3621 (e 10)) (e 11)
  let a3629 := max (max a3625 (e 18)) (e 19)
  let a3633 := max (max a3629 (e 26)) (e 27)
  a3633

private def foldE0_2 (e : Nat → EReal) : EReal :=
  let a3622 := max (e 4) (e 5)
  let a3626 := max (max a3622 (e 12)) (e 13)
  let a3630 := max (max a3626 (e 20)) (e 21)
  let a3634 := max (max a3630 (e 28)) (e 29)
  a3634

private def foldE0_3 (e : Nat → EReal) : EReal :=
  let a3623 := max (e 6) (e 7)
  let a3627 := max (max a3623 (e 14)) (e 15)
  let a3631 := max (max a3627 (e 22)) (e 23)
  let a3635 := max (max a3631 (e 30)) (e 31)
  a3635

private def foldE1_0 (e : Nat → EReal) (a3632 : EReal) : EReal :=
  let a3636 := max (max a3632 (e 32)) (e 33)
  let a3640 := max (max a3636 (e 40)) (e 41)
  let a3644 := max (max a3640 (e 48)) (e 49)
  let a3648 := max (max a3644 (e 56)) (e 57)
  a3648

private def foldE1_1 (e : Nat → EReal) (a3633 : EReal) : EReal :=
  let a3637 := max (max a3633 (e 34)) (e 35)
  let a3641 := max (max a3637 (e 42)) (e 43)
  let a3645 := max (max a3641 (e 50)) (e 51)
  let a3649 := max (max a3645 (e 58)) (e 59)
  a3649

private def foldE1_2 (e : Nat → EReal) (a3634 : EReal) : EReal :=
  let a3638 := max (max a3634 (e 36)) (e 37)
  let a3642 := max (max a3638 (e 44)) (e 45)
  let a3646 := max (max a3642 (e 52)) (e 53)
  let a3650 := max (max a3646 (e 60)) (e 61)
  a3650

private def foldE1_3 (e : Nat → EReal) (a3635 : EReal) : EReal :=
  let a3639 := max (max a3635 (e 38)) (e 39)
  let a3643 := max (max a3639 (e 46)) (e 47)
  let a3647 := max (max a3643 (e 54)) (e 55)
  let a3651 := max (max a3647 (e 62)) (e 63)
  a3651

private def foldE2_0 (e : Nat → EReal) (a3648 : EReal) : EReal :=
  let a3652 := max (max a3648 (e 64)) (e 65)
  let a3656 := max (max a3652 (e 72)) (e 73)
  let a3660 := max (max a3656 (e 80)) (e 81)
  let a3664 := max (max a3660 (e 88)) (e 89)
  a3664

private def foldE2_1 (e : Nat → EReal) (a3649 : EReal) : EReal :=
  let a3653 := max (max a3649 (e 66)) (e 67)
  let a3657 := max (max a3653 (e 74)) (e 75)
  let a3661 := max (max a3657 (e 82)) (e 83)
  let a3665 := max (max a3661 (e 90)) (e 91)
  a3665

private def foldE2_2 (e : Nat → EReal) (a3650 : EReal) : EReal :=
  let a3654 := max (max a3650 (e 68)) (e 69)
  let a3658 := max (max a3654 (e 76)) (e 77)
  let a3662 := max (max a3658 (e 84)) (e 85)
  let a3666 := max (max a3662 (e 92)) (e 93)
  a3666

private def foldE2_3 (e : Nat → EReal) (a3651 : EReal) : EReal :=
  let a3655 := max (max a3651 (e 70)) (e 71)
  let a3659 := max (max a3655 (e 78)) (e 79)
  let a3663 := max (max a3659 (e 86)) (e 87)
  let a3667 := max (max a3663 (e 94)) (e 95)
  a3667

private def foldE3a_0 (e : Nat → EReal) (a3664 : EReal) : EReal :=
  let a3668 := max (max a3664 (e 96)) (e 97)
  let a3672 := max (max a3668 (e 104)) (e 105)
  a3672

private def foldE3a_1 (e : Nat → EReal) (a3665 : EReal) : EReal :=
  let a3669 := max (max a3665 (e 98)) (e 99)
  let a3673 := max (max a3669 (e 106)) (e 107)
  a3673

private def foldE3a_2 (e : Nat → EReal) (a3666 : EReal) : EReal :=
  let a3670 := max (max a3666 (e 100)) (e 101)
  let a3674 := max (max a3670 (e 108)) (e 109)
  a3674

private def foldE3a_3 (e : Nat → EReal) (a3667 : EReal) : EReal :=
  let a3671 := max (max a3667 (e 102)) (e 103)
  let a3675 := max (max a3671 (e 110)) (e 111)
  a3675

private def foldE3b (e : Nat → EReal) (a3672 a3673 a3674 a3675 : EReal) : EReal :=
  let a3676 := max (max a3672 (e 112)) (e 113)
  let a3677 := max (max a3673 (e 114)) (e 115)
  let a3678 := max (max a3674 (e 116)) (e 117)
  let a3679 := max (max a3675 (e 118)) (e 119)
  let a3680 := max (max a3676 (e 120)) (e 121)
  let a3681 := max (max a3677 (e 122)) (e 123)
  let a3682 := max (max a3678 (e 124)) (e 125)
  let a3683 := max (max a3679 (e 126)) (e 127)
  let a3684 := max a3680 a3681
  let a7256 := max (max a3684 a3682) a3683
  a7256

private theorem keep0_eq (k : Nat) (m : BitVec 64) (bf : Nat → Bool) (sc : Nat → ℝ) (n : Nat) :
    (if mkeep0 k m = true then bv32 bf sc n else .bits 32 (BitVec.ofNat 64 4286578688)) =
    Assumption.erealValue .f32 (mre k m 0 (bpe bf sc n)) := by
  simp only [mre, ↓reduceIte, bv32, bpe]
  cases mkeep0 k m <;> cases bf n <;> rfl

private theorem drop_eq (k : Nat) (m : BitVec 64) (i : Nat) (h0 : i ≠ 0) (h31 : i < 31)
    (bf : Nat → Bool) (sc : Nat → ℝ) (n : Nat) :
    (if mdrop k m i = true then .bits 32 (BitVec.ofNat 64 4286578688) else bv32 bf sc n) =
    Assumption.erealValue .f32 (mre k m i (bpe bf sc n)) := by
  simp only [mre, h0, h31, ↓reduceIte, bv32, bpe]
  cases mdrop k m i <;> cases bf n <;> rfl

private theorem drop31_eq (k : Nat) (m : BitVec 64) (bf : Nat → Bool) (sc : Nat → ℝ) (n : Nat) :
    (if mdrop31 k m = true then .bits 32 (BitVec.ofNat 64 4286578688) else bv32 bf sc n) =
    Assumption.erealValue .f32 (mre k m 31 (bpe bf sc n)) := by
  simp only [mre, bv32, bpe]
  cases mdrop31 k m <;> cases bf n <;> rfl

private theorem mask_fold_0 (L : Launch) (g : Nat) (e : Nat → EReal) :
    ∃ n, Seg kernel Assumptions.all L g n 4329
    ((3240, Assumption.erealValue .f32 (e 0)) ::
     (3242, Assumption.erealValue .f32 (e 1)) ::
     (3246, Assumption.erealValue .f32 (e 2)) ::
     (3248, Assumption.erealValue .f32 (e 3)) ::
     (3252, Assumption.erealValue .f32 (e 4)) ::
     (3254, Assumption.erealValue .f32 (e 5)) ::
     (3258, Assumption.erealValue .f32 (e 6)) ::
     (3260, Assumption.erealValue .f32 (e 7)) ::
     (3264, Assumption.erealValue .f32 (e 8)) ::
     (3266, Assumption.erealValue .f32 (e 9)) ::
     (3270, Assumption.erealValue .f32 (e 10)) ::
     (3272, Assumption.erealValue .f32 (e 11)) ::
     (3276, Assumption.erealValue .f32 (e 12)) ::
     (3278, Assumption.erealValue .f32 (e 13)) ::
     (3282, Assumption.erealValue .f32 (e 14)) ::
     (3284, Assumption.erealValue .f32 (e 15)) ::
     (3288, Assumption.erealValue .f32 (e 16)) ::
     (3290, Assumption.erealValue .f32 (e 17)) ::
     (3294, Assumption.erealValue .f32 (e 18)) ::
     (3296, Assumption.erealValue .f32 (e 19)) ::
     (3300, Assumption.erealValue .f32 (e 20)) ::
     (3302, Assumption.erealValue .f32 (e 21)) ::
     (3306, Assumption.erealValue .f32 (e 22)) ::
     (3308, Assumption.erealValue .f32 (e 23)) ::
     (3312, Assumption.erealValue .f32 (e 24)) ::
     (3314, Assumption.erealValue .f32 (e 25)) ::
     (3318, Assumption.erealValue .f32 (e 26)) ::
     (3320, Assumption.erealValue .f32 (e 27)) ::
     (3324, Assumption.erealValue .f32 (e 28)) ::
     (3326, Assumption.erealValue .f32 (e 29)) ::
     (3330, Assumption.erealValue .f32 (e 30)) ::
     (3331, Assumption.erealValue .f32 (e 31)) ::
     (3336, Assumption.erealValue .f32 (e 32)) ::
     (3338, Assumption.erealValue .f32 (e 33)) ::
     (3342, Assumption.erealValue .f32 (e 34)) ::
     (3344, Assumption.erealValue .f32 (e 35)) ::
     (3348, Assumption.erealValue .f32 (e 36)) ::
     (3350, Assumption.erealValue .f32 (e 37)) ::
     (3354, Assumption.erealValue .f32 (e 38)) ::
     (3356, Assumption.erealValue .f32 (e 39)) ::
     (3360, Assumption.erealValue .f32 (e 40)) ::
     (3362, Assumption.erealValue .f32 (e 41)) ::
     (3366, Assumption.erealValue .f32 (e 42)) ::
     (3368, Assumption.erealValue .f32 (e 43)) ::
     (3372, Assumption.erealValue .f32 (e 44)) ::
     (3374, Assumption.erealValue .f32 (e 45)) ::
     (3378, Assumption.erealValue .f32 (e 46)) ::
     (3380, Assumption.erealValue .f32 (e 47)) ::
     (3384, Assumption.erealValue .f32 (e 48)) ::
     (3386, Assumption.erealValue .f32 (e 49)) ::
     (3390, Assumption.erealValue .f32 (e 50)) ::
     (3392, Assumption.erealValue .f32 (e 51)) ::
     (3396, Assumption.erealValue .f32 (e 52)) ::
     (3398, Assumption.erealValue .f32 (e 53)) ::
     (3402, Assumption.erealValue .f32 (e 54)) ::
     (3404, Assumption.erealValue .f32 (e 55)) ::
     (3408, Assumption.erealValue .f32 (e 56)) ::
     (3410, Assumption.erealValue .f32 (e 57)) ::
     (3414, Assumption.erealValue .f32 (e 58)) ::
     (3416, Assumption.erealValue .f32 (e 59)) ::
     (3420, Assumption.erealValue .f32 (e 60)) ::
     (3422, Assumption.erealValue .f32 (e 61)) ::
     (3426, Assumption.erealValue .f32 (e 62)) ::
     (3427, Assumption.erealValue .f32 (e 63)) ::
     (3432, Assumption.erealValue .f32 (e 64)) ::
     (3434, Assumption.erealValue .f32 (e 65)) ::
     (3438, Assumption.erealValue .f32 (e 66)) ::
     (3440, Assumption.erealValue .f32 (e 67)) ::
     (3444, Assumption.erealValue .f32 (e 68)) ::
     (3446, Assumption.erealValue .f32 (e 69)) ::
     (3450, Assumption.erealValue .f32 (e 70)) ::
     (3452, Assumption.erealValue .f32 (e 71)) ::
     (3456, Assumption.erealValue .f32 (e 72)) ::
     (3458, Assumption.erealValue .f32 (e 73)) ::
     (3462, Assumption.erealValue .f32 (e 74)) ::
     (3464, Assumption.erealValue .f32 (e 75)) ::
     (3468, Assumption.erealValue .f32 (e 76)) ::
     (3470, Assumption.erealValue .f32 (e 77)) ::
     (3474, Assumption.erealValue .f32 (e 78)) ::
     (3476, Assumption.erealValue .f32 (e 79)) ::
     (3480, Assumption.erealValue .f32 (e 80)) ::
     (3482, Assumption.erealValue .f32 (e 81)) ::
     (3486, Assumption.erealValue .f32 (e 82)) ::
     (3488, Assumption.erealValue .f32 (e 83)) ::
     (3492, Assumption.erealValue .f32 (e 84)) ::
     (3494, Assumption.erealValue .f32 (e 85)) ::
     (3498, Assumption.erealValue .f32 (e 86)) ::
     (3500, Assumption.erealValue .f32 (e 87)) ::
     (3504, Assumption.erealValue .f32 (e 88)) ::
     (3506, Assumption.erealValue .f32 (e 89)) ::
     (3510, Assumption.erealValue .f32 (e 90)) ::
     (3512, Assumption.erealValue .f32 (e 91)) ::
     (3516, Assumption.erealValue .f32 (e 92)) ::
     (3518, Assumption.erealValue .f32 (e 93)) ::
     (3522, Assumption.erealValue .f32 (e 94)) ::
     (3523, Assumption.erealValue .f32 (e 95)) ::
     (3528, Assumption.erealValue .f32 (e 96)) ::
     (3530, Assumption.erealValue .f32 (e 97)) ::
     (3534, Assumption.erealValue .f32 (e 98)) ::
     (3536, Assumption.erealValue .f32 (e 99)) ::
     (3540, Assumption.erealValue .f32 (e 100)) ::
     (3542, Assumption.erealValue .f32 (e 101)) ::
     (3546, Assumption.erealValue .f32 (e 102)) ::
     (3548, Assumption.erealValue .f32 (e 103)) ::
     (3552, Assumption.erealValue .f32 (e 104)) ::
     (3554, Assumption.erealValue .f32 (e 105)) ::
     (3558, Assumption.erealValue .f32 (e 106)) ::
     (3560, Assumption.erealValue .f32 (e 107)) ::
     (3564, Assumption.erealValue .f32 (e 108)) ::
     (3566, Assumption.erealValue .f32 (e 109)) ::
     (3570, Assumption.erealValue .f32 (e 110)) ::
     (3572, Assumption.erealValue .f32 (e 111)) ::
     (3576, Assumption.erealValue .f32 (e 112)) ::
     (3578, Assumption.erealValue .f32 (e 113)) ::
     (3582, Assumption.erealValue .f32 (e 114)) ::
     (3584, Assumption.erealValue .f32 (e 115)) ::
     (3588, Assumption.erealValue .f32 (e 116)) ::
     (3590, Assumption.erealValue .f32 (e 117)) ::
     (3594, Assumption.erealValue .f32 (e 118)) ::
     (3596, Assumption.erealValue .f32 (e 119)) ::
     (3600, Assumption.erealValue .f32 (e 120)) ::
     (3602, Assumption.erealValue .f32 (e 121)) ::
     (3606, Assumption.erealValue .f32 (e 122)) ::
     (3608, Assumption.erealValue .f32 (e 123)) ::
     (3612, Assumption.erealValue .f32 (e 124)) ::
     (3614, Assumption.erealValue .f32 (e 125)) ::
     (3618, Assumption.erealValue .f32 (e 126)) ::
     (3619, Assumption.erealValue .f32 (e 127)) :: [])
    4345
    ((3632, Assumption.erealValue .f32 (foldE0_0 e)) ::
     (3633, Assumption.erealValue .f32 (foldE0_1 e)) ::
     (3634, Assumption.erealValue .f32 (foldE0_2 e)) ::
     (3635, Assumption.erealValue .f32 (foldE0_3 e)) ::
     (3336, Assumption.erealValue .f32 (e 32)) ::
     (3338, Assumption.erealValue .f32 (e 33)) ::
     (3342, Assumption.erealValue .f32 (e 34)) ::
     (3344, Assumption.erealValue .f32 (e 35)) ::
     (3348, Assumption.erealValue .f32 (e 36)) ::
     (3350, Assumption.erealValue .f32 (e 37)) ::
     (3354, Assumption.erealValue .f32 (e 38)) ::
     (3356, Assumption.erealValue .f32 (e 39)) ::
     (3360, Assumption.erealValue .f32 (e 40)) ::
     (3362, Assumption.erealValue .f32 (e 41)) ::
     (3366, Assumption.erealValue .f32 (e 42)) ::
     (3368, Assumption.erealValue .f32 (e 43)) ::
     (3372, Assumption.erealValue .f32 (e 44)) ::
     (3374, Assumption.erealValue .f32 (e 45)) ::
     (3378, Assumption.erealValue .f32 (e 46)) ::
     (3380, Assumption.erealValue .f32 (e 47)) ::
     (3384, Assumption.erealValue .f32 (e 48)) ::
     (3386, Assumption.erealValue .f32 (e 49)) ::
     (3390, Assumption.erealValue .f32 (e 50)) ::
     (3392, Assumption.erealValue .f32 (e 51)) ::
     (3396, Assumption.erealValue .f32 (e 52)) ::
     (3398, Assumption.erealValue .f32 (e 53)) ::
     (3402, Assumption.erealValue .f32 (e 54)) ::
     (3404, Assumption.erealValue .f32 (e 55)) ::
     (3408, Assumption.erealValue .f32 (e 56)) ::
     (3410, Assumption.erealValue .f32 (e 57)) ::
     (3414, Assumption.erealValue .f32 (e 58)) ::
     (3416, Assumption.erealValue .f32 (e 59)) ::
     (3420, Assumption.erealValue .f32 (e 60)) ::
     (3422, Assumption.erealValue .f32 (e 61)) ::
     (3426, Assumption.erealValue .f32 (e 62)) ::
     (3427, Assumption.erealValue .f32 (e 63)) ::
     (3432, Assumption.erealValue .f32 (e 64)) ::
     (3434, Assumption.erealValue .f32 (e 65)) ::
     (3438, Assumption.erealValue .f32 (e 66)) ::
     (3440, Assumption.erealValue .f32 (e 67)) ::
     (3444, Assumption.erealValue .f32 (e 68)) ::
     (3446, Assumption.erealValue .f32 (e 69)) ::
     (3450, Assumption.erealValue .f32 (e 70)) ::
     (3452, Assumption.erealValue .f32 (e 71)) ::
     (3456, Assumption.erealValue .f32 (e 72)) ::
     (3458, Assumption.erealValue .f32 (e 73)) ::
     (3462, Assumption.erealValue .f32 (e 74)) ::
     (3464, Assumption.erealValue .f32 (e 75)) ::
     (3468, Assumption.erealValue .f32 (e 76)) ::
     (3470, Assumption.erealValue .f32 (e 77)) ::
     (3474, Assumption.erealValue .f32 (e 78)) ::
     (3476, Assumption.erealValue .f32 (e 79)) ::
     (3480, Assumption.erealValue .f32 (e 80)) ::
     (3482, Assumption.erealValue .f32 (e 81)) ::
     (3486, Assumption.erealValue .f32 (e 82)) ::
     (3488, Assumption.erealValue .f32 (e 83)) ::
     (3492, Assumption.erealValue .f32 (e 84)) ::
     (3494, Assumption.erealValue .f32 (e 85)) ::
     (3498, Assumption.erealValue .f32 (e 86)) ::
     (3500, Assumption.erealValue .f32 (e 87)) ::
     (3504, Assumption.erealValue .f32 (e 88)) ::
     (3506, Assumption.erealValue .f32 (e 89)) ::
     (3510, Assumption.erealValue .f32 (e 90)) ::
     (3512, Assumption.erealValue .f32 (e 91)) ::
     (3516, Assumption.erealValue .f32 (e 92)) ::
     (3518, Assumption.erealValue .f32 (e 93)) ::
     (3522, Assumption.erealValue .f32 (e 94)) ::
     (3523, Assumption.erealValue .f32 (e 95)) ::
     (3528, Assumption.erealValue .f32 (e 96)) ::
     (3530, Assumption.erealValue .f32 (e 97)) ::
     (3534, Assumption.erealValue .f32 (e 98)) ::
     (3536, Assumption.erealValue .f32 (e 99)) ::
     (3540, Assumption.erealValue .f32 (e 100)) ::
     (3542, Assumption.erealValue .f32 (e 101)) ::
     (3546, Assumption.erealValue .f32 (e 102)) ::
     (3548, Assumption.erealValue .f32 (e 103)) ::
     (3552, Assumption.erealValue .f32 (e 104)) ::
     (3554, Assumption.erealValue .f32 (e 105)) ::
     (3558, Assumption.erealValue .f32 (e 106)) ::
     (3560, Assumption.erealValue .f32 (e 107)) ::
     (3564, Assumption.erealValue .f32 (e 108)) ::
     (3566, Assumption.erealValue .f32 (e 109)) ::
     (3570, Assumption.erealValue .f32 (e 110)) ::
     (3572, Assumption.erealValue .f32 (e 111)) ::
     (3576, Assumption.erealValue .f32 (e 112)) ::
     (3578, Assumption.erealValue .f32 (e 113)) ::
     (3582, Assumption.erealValue .f32 (e 114)) ::
     (3584, Assumption.erealValue .f32 (e 115)) ::
     (3588, Assumption.erealValue .f32 (e 116)) ::
     (3590, Assumption.erealValue .f32 (e 117)) ::
     (3594, Assumption.erealValue .f32 (e 118)) ::
     (3596, Assumption.erealValue .f32 (e 119)) ::
     (3600, Assumption.erealValue .f32 (e 120)) ::
     (3602, Assumption.erealValue .f32 (e 121)) ::
     (3606, Assumption.erealValue .f32 (e 122)) ::
     (3608, Assumption.erealValue .f32 (e 123)) ::
     (3612, Assumption.erealValue .f32 (e 124)) ::
     (3614, Assumption.erealValue .f32 (e 125)) ::
     (3618, Assumption.erealValue .f32 (e 126)) ::
     (3619, Assumption.erealValue .f32 (e 127)) :: []) := by
  seg_sym using (intro t h; seg_fp h using first | rfl | sym_close)

private theorem mask_fold_1 (L : Launch) (g : Nat) (e : Nat → EReal) (a0 a1 a2 a3 : EReal) :
    ∃ n, Seg kernel Assumptions.all L g n 4345
    ((3632, Assumption.erealValue .f32 (a0)) ::
     (3633, Assumption.erealValue .f32 (a1)) ::
     (3634, Assumption.erealValue .f32 (a2)) ::
     (3635, Assumption.erealValue .f32 (a3)) ::
     (3336, Assumption.erealValue .f32 (e 32)) ::
     (3338, Assumption.erealValue .f32 (e 33)) ::
     (3342, Assumption.erealValue .f32 (e 34)) ::
     (3344, Assumption.erealValue .f32 (e 35)) ::
     (3348, Assumption.erealValue .f32 (e 36)) ::
     (3350, Assumption.erealValue .f32 (e 37)) ::
     (3354, Assumption.erealValue .f32 (e 38)) ::
     (3356, Assumption.erealValue .f32 (e 39)) ::
     (3360, Assumption.erealValue .f32 (e 40)) ::
     (3362, Assumption.erealValue .f32 (e 41)) ::
     (3366, Assumption.erealValue .f32 (e 42)) ::
     (3368, Assumption.erealValue .f32 (e 43)) ::
     (3372, Assumption.erealValue .f32 (e 44)) ::
     (3374, Assumption.erealValue .f32 (e 45)) ::
     (3378, Assumption.erealValue .f32 (e 46)) ::
     (3380, Assumption.erealValue .f32 (e 47)) ::
     (3384, Assumption.erealValue .f32 (e 48)) ::
     (3386, Assumption.erealValue .f32 (e 49)) ::
     (3390, Assumption.erealValue .f32 (e 50)) ::
     (3392, Assumption.erealValue .f32 (e 51)) ::
     (3396, Assumption.erealValue .f32 (e 52)) ::
     (3398, Assumption.erealValue .f32 (e 53)) ::
     (3402, Assumption.erealValue .f32 (e 54)) ::
     (3404, Assumption.erealValue .f32 (e 55)) ::
     (3408, Assumption.erealValue .f32 (e 56)) ::
     (3410, Assumption.erealValue .f32 (e 57)) ::
     (3414, Assumption.erealValue .f32 (e 58)) ::
     (3416, Assumption.erealValue .f32 (e 59)) ::
     (3420, Assumption.erealValue .f32 (e 60)) ::
     (3422, Assumption.erealValue .f32 (e 61)) ::
     (3426, Assumption.erealValue .f32 (e 62)) ::
     (3427, Assumption.erealValue .f32 (e 63)) ::
     (3432, Assumption.erealValue .f32 (e 64)) ::
     (3434, Assumption.erealValue .f32 (e 65)) ::
     (3438, Assumption.erealValue .f32 (e 66)) ::
     (3440, Assumption.erealValue .f32 (e 67)) ::
     (3444, Assumption.erealValue .f32 (e 68)) ::
     (3446, Assumption.erealValue .f32 (e 69)) ::
     (3450, Assumption.erealValue .f32 (e 70)) ::
     (3452, Assumption.erealValue .f32 (e 71)) ::
     (3456, Assumption.erealValue .f32 (e 72)) ::
     (3458, Assumption.erealValue .f32 (e 73)) ::
     (3462, Assumption.erealValue .f32 (e 74)) ::
     (3464, Assumption.erealValue .f32 (e 75)) ::
     (3468, Assumption.erealValue .f32 (e 76)) ::
     (3470, Assumption.erealValue .f32 (e 77)) ::
     (3474, Assumption.erealValue .f32 (e 78)) ::
     (3476, Assumption.erealValue .f32 (e 79)) ::
     (3480, Assumption.erealValue .f32 (e 80)) ::
     (3482, Assumption.erealValue .f32 (e 81)) ::
     (3486, Assumption.erealValue .f32 (e 82)) ::
     (3488, Assumption.erealValue .f32 (e 83)) ::
     (3492, Assumption.erealValue .f32 (e 84)) ::
     (3494, Assumption.erealValue .f32 (e 85)) ::
     (3498, Assumption.erealValue .f32 (e 86)) ::
     (3500, Assumption.erealValue .f32 (e 87)) ::
     (3504, Assumption.erealValue .f32 (e 88)) ::
     (3506, Assumption.erealValue .f32 (e 89)) ::
     (3510, Assumption.erealValue .f32 (e 90)) ::
     (3512, Assumption.erealValue .f32 (e 91)) ::
     (3516, Assumption.erealValue .f32 (e 92)) ::
     (3518, Assumption.erealValue .f32 (e 93)) ::
     (3522, Assumption.erealValue .f32 (e 94)) ::
     (3523, Assumption.erealValue .f32 (e 95)) ::
     (3528, Assumption.erealValue .f32 (e 96)) ::
     (3530, Assumption.erealValue .f32 (e 97)) ::
     (3534, Assumption.erealValue .f32 (e 98)) ::
     (3536, Assumption.erealValue .f32 (e 99)) ::
     (3540, Assumption.erealValue .f32 (e 100)) ::
     (3542, Assumption.erealValue .f32 (e 101)) ::
     (3546, Assumption.erealValue .f32 (e 102)) ::
     (3548, Assumption.erealValue .f32 (e 103)) ::
     (3552, Assumption.erealValue .f32 (e 104)) ::
     (3554, Assumption.erealValue .f32 (e 105)) ::
     (3558, Assumption.erealValue .f32 (e 106)) ::
     (3560, Assumption.erealValue .f32 (e 107)) ::
     (3564, Assumption.erealValue .f32 (e 108)) ::
     (3566, Assumption.erealValue .f32 (e 109)) ::
     (3570, Assumption.erealValue .f32 (e 110)) ::
     (3572, Assumption.erealValue .f32 (e 111)) ::
     (3576, Assumption.erealValue .f32 (e 112)) ::
     (3578, Assumption.erealValue .f32 (e 113)) ::
     (3582, Assumption.erealValue .f32 (e 114)) ::
     (3584, Assumption.erealValue .f32 (e 115)) ::
     (3588, Assumption.erealValue .f32 (e 116)) ::
     (3590, Assumption.erealValue .f32 (e 117)) ::
     (3594, Assumption.erealValue .f32 (e 118)) ::
     (3596, Assumption.erealValue .f32 (e 119)) ::
     (3600, Assumption.erealValue .f32 (e 120)) ::
     (3602, Assumption.erealValue .f32 (e 121)) ::
     (3606, Assumption.erealValue .f32 (e 122)) ::
     (3608, Assumption.erealValue .f32 (e 123)) ::
     (3612, Assumption.erealValue .f32 (e 124)) ::
     (3614, Assumption.erealValue .f32 (e 125)) ::
     (3618, Assumption.erealValue .f32 (e 126)) ::
     (3619, Assumption.erealValue .f32 (e 127)) :: [])
    4361
    ((3648, Assumption.erealValue .f32 (foldE1_0 e a0)) ::
     (3649, Assumption.erealValue .f32 (foldE1_1 e a1)) ::
     (3650, Assumption.erealValue .f32 (foldE1_2 e a2)) ::
     (3651, Assumption.erealValue .f32 (foldE1_3 e a3)) ::
     (3432, Assumption.erealValue .f32 (e 64)) ::
     (3434, Assumption.erealValue .f32 (e 65)) ::
     (3438, Assumption.erealValue .f32 (e 66)) ::
     (3440, Assumption.erealValue .f32 (e 67)) ::
     (3444, Assumption.erealValue .f32 (e 68)) ::
     (3446, Assumption.erealValue .f32 (e 69)) ::
     (3450, Assumption.erealValue .f32 (e 70)) ::
     (3452, Assumption.erealValue .f32 (e 71)) ::
     (3456, Assumption.erealValue .f32 (e 72)) ::
     (3458, Assumption.erealValue .f32 (e 73)) ::
     (3462, Assumption.erealValue .f32 (e 74)) ::
     (3464, Assumption.erealValue .f32 (e 75)) ::
     (3468, Assumption.erealValue .f32 (e 76)) ::
     (3470, Assumption.erealValue .f32 (e 77)) ::
     (3474, Assumption.erealValue .f32 (e 78)) ::
     (3476, Assumption.erealValue .f32 (e 79)) ::
     (3480, Assumption.erealValue .f32 (e 80)) ::
     (3482, Assumption.erealValue .f32 (e 81)) ::
     (3486, Assumption.erealValue .f32 (e 82)) ::
     (3488, Assumption.erealValue .f32 (e 83)) ::
     (3492, Assumption.erealValue .f32 (e 84)) ::
     (3494, Assumption.erealValue .f32 (e 85)) ::
     (3498, Assumption.erealValue .f32 (e 86)) ::
     (3500, Assumption.erealValue .f32 (e 87)) ::
     (3504, Assumption.erealValue .f32 (e 88)) ::
     (3506, Assumption.erealValue .f32 (e 89)) ::
     (3510, Assumption.erealValue .f32 (e 90)) ::
     (3512, Assumption.erealValue .f32 (e 91)) ::
     (3516, Assumption.erealValue .f32 (e 92)) ::
     (3518, Assumption.erealValue .f32 (e 93)) ::
     (3522, Assumption.erealValue .f32 (e 94)) ::
     (3523, Assumption.erealValue .f32 (e 95)) ::
     (3528, Assumption.erealValue .f32 (e 96)) ::
     (3530, Assumption.erealValue .f32 (e 97)) ::
     (3534, Assumption.erealValue .f32 (e 98)) ::
     (3536, Assumption.erealValue .f32 (e 99)) ::
     (3540, Assumption.erealValue .f32 (e 100)) ::
     (3542, Assumption.erealValue .f32 (e 101)) ::
     (3546, Assumption.erealValue .f32 (e 102)) ::
     (3548, Assumption.erealValue .f32 (e 103)) ::
     (3552, Assumption.erealValue .f32 (e 104)) ::
     (3554, Assumption.erealValue .f32 (e 105)) ::
     (3558, Assumption.erealValue .f32 (e 106)) ::
     (3560, Assumption.erealValue .f32 (e 107)) ::
     (3564, Assumption.erealValue .f32 (e 108)) ::
     (3566, Assumption.erealValue .f32 (e 109)) ::
     (3570, Assumption.erealValue .f32 (e 110)) ::
     (3572, Assumption.erealValue .f32 (e 111)) ::
     (3576, Assumption.erealValue .f32 (e 112)) ::
     (3578, Assumption.erealValue .f32 (e 113)) ::
     (3582, Assumption.erealValue .f32 (e 114)) ::
     (3584, Assumption.erealValue .f32 (e 115)) ::
     (3588, Assumption.erealValue .f32 (e 116)) ::
     (3590, Assumption.erealValue .f32 (e 117)) ::
     (3594, Assumption.erealValue .f32 (e 118)) ::
     (3596, Assumption.erealValue .f32 (e 119)) ::
     (3600, Assumption.erealValue .f32 (e 120)) ::
     (3602, Assumption.erealValue .f32 (e 121)) ::
     (3606, Assumption.erealValue .f32 (e 122)) ::
     (3608, Assumption.erealValue .f32 (e 123)) ::
     (3612, Assumption.erealValue .f32 (e 124)) ::
     (3614, Assumption.erealValue .f32 (e 125)) ::
     (3618, Assumption.erealValue .f32 (e 126)) ::
     (3619, Assumption.erealValue .f32 (e 127)) :: []) := by
  seg_sym using (intro t h; seg_fp h using first | rfl | sym_close)

private theorem mask_fold_2 (L : Launch) (g : Nat) (e : Nat → EReal) (a0 a1 a2 a3 : EReal) :
    ∃ n, Seg kernel Assumptions.all L g n 4361
    ((3648, Assumption.erealValue .f32 (a0)) ::
     (3649, Assumption.erealValue .f32 (a1)) ::
     (3650, Assumption.erealValue .f32 (a2)) ::
     (3651, Assumption.erealValue .f32 (a3)) ::
     (3432, Assumption.erealValue .f32 (e 64)) ::
     (3434, Assumption.erealValue .f32 (e 65)) ::
     (3438, Assumption.erealValue .f32 (e 66)) ::
     (3440, Assumption.erealValue .f32 (e 67)) ::
     (3444, Assumption.erealValue .f32 (e 68)) ::
     (3446, Assumption.erealValue .f32 (e 69)) ::
     (3450, Assumption.erealValue .f32 (e 70)) ::
     (3452, Assumption.erealValue .f32 (e 71)) ::
     (3456, Assumption.erealValue .f32 (e 72)) ::
     (3458, Assumption.erealValue .f32 (e 73)) ::
     (3462, Assumption.erealValue .f32 (e 74)) ::
     (3464, Assumption.erealValue .f32 (e 75)) ::
     (3468, Assumption.erealValue .f32 (e 76)) ::
     (3470, Assumption.erealValue .f32 (e 77)) ::
     (3474, Assumption.erealValue .f32 (e 78)) ::
     (3476, Assumption.erealValue .f32 (e 79)) ::
     (3480, Assumption.erealValue .f32 (e 80)) ::
     (3482, Assumption.erealValue .f32 (e 81)) ::
     (3486, Assumption.erealValue .f32 (e 82)) ::
     (3488, Assumption.erealValue .f32 (e 83)) ::
     (3492, Assumption.erealValue .f32 (e 84)) ::
     (3494, Assumption.erealValue .f32 (e 85)) ::
     (3498, Assumption.erealValue .f32 (e 86)) ::
     (3500, Assumption.erealValue .f32 (e 87)) ::
     (3504, Assumption.erealValue .f32 (e 88)) ::
     (3506, Assumption.erealValue .f32 (e 89)) ::
     (3510, Assumption.erealValue .f32 (e 90)) ::
     (3512, Assumption.erealValue .f32 (e 91)) ::
     (3516, Assumption.erealValue .f32 (e 92)) ::
     (3518, Assumption.erealValue .f32 (e 93)) ::
     (3522, Assumption.erealValue .f32 (e 94)) ::
     (3523, Assumption.erealValue .f32 (e 95)) ::
     (3528, Assumption.erealValue .f32 (e 96)) ::
     (3530, Assumption.erealValue .f32 (e 97)) ::
     (3534, Assumption.erealValue .f32 (e 98)) ::
     (3536, Assumption.erealValue .f32 (e 99)) ::
     (3540, Assumption.erealValue .f32 (e 100)) ::
     (3542, Assumption.erealValue .f32 (e 101)) ::
     (3546, Assumption.erealValue .f32 (e 102)) ::
     (3548, Assumption.erealValue .f32 (e 103)) ::
     (3552, Assumption.erealValue .f32 (e 104)) ::
     (3554, Assumption.erealValue .f32 (e 105)) ::
     (3558, Assumption.erealValue .f32 (e 106)) ::
     (3560, Assumption.erealValue .f32 (e 107)) ::
     (3564, Assumption.erealValue .f32 (e 108)) ::
     (3566, Assumption.erealValue .f32 (e 109)) ::
     (3570, Assumption.erealValue .f32 (e 110)) ::
     (3572, Assumption.erealValue .f32 (e 111)) ::
     (3576, Assumption.erealValue .f32 (e 112)) ::
     (3578, Assumption.erealValue .f32 (e 113)) ::
     (3582, Assumption.erealValue .f32 (e 114)) ::
     (3584, Assumption.erealValue .f32 (e 115)) ::
     (3588, Assumption.erealValue .f32 (e 116)) ::
     (3590, Assumption.erealValue .f32 (e 117)) ::
     (3594, Assumption.erealValue .f32 (e 118)) ::
     (3596, Assumption.erealValue .f32 (e 119)) ::
     (3600, Assumption.erealValue .f32 (e 120)) ::
     (3602, Assumption.erealValue .f32 (e 121)) ::
     (3606, Assumption.erealValue .f32 (e 122)) ::
     (3608, Assumption.erealValue .f32 (e 123)) ::
     (3612, Assumption.erealValue .f32 (e 124)) ::
     (3614, Assumption.erealValue .f32 (e 125)) ::
     (3618, Assumption.erealValue .f32 (e 126)) ::
     (3619, Assumption.erealValue .f32 (e 127)) :: [])
    4377
    ((3664, Assumption.erealValue .f32 (foldE2_0 e a0)) ::
     (3665, Assumption.erealValue .f32 (foldE2_1 e a1)) ::
     (3666, Assumption.erealValue .f32 (foldE2_2 e a2)) ::
     (3667, Assumption.erealValue .f32 (foldE2_3 e a3)) ::
     (3528, Assumption.erealValue .f32 (e 96)) ::
     (3530, Assumption.erealValue .f32 (e 97)) ::
     (3534, Assumption.erealValue .f32 (e 98)) ::
     (3536, Assumption.erealValue .f32 (e 99)) ::
     (3540, Assumption.erealValue .f32 (e 100)) ::
     (3542, Assumption.erealValue .f32 (e 101)) ::
     (3546, Assumption.erealValue .f32 (e 102)) ::
     (3548, Assumption.erealValue .f32 (e 103)) ::
     (3552, Assumption.erealValue .f32 (e 104)) ::
     (3554, Assumption.erealValue .f32 (e 105)) ::
     (3558, Assumption.erealValue .f32 (e 106)) ::
     (3560, Assumption.erealValue .f32 (e 107)) ::
     (3564, Assumption.erealValue .f32 (e 108)) ::
     (3566, Assumption.erealValue .f32 (e 109)) ::
     (3570, Assumption.erealValue .f32 (e 110)) ::
     (3572, Assumption.erealValue .f32 (e 111)) ::
     (3576, Assumption.erealValue .f32 (e 112)) ::
     (3578, Assumption.erealValue .f32 (e 113)) ::
     (3582, Assumption.erealValue .f32 (e 114)) ::
     (3584, Assumption.erealValue .f32 (e 115)) ::
     (3588, Assumption.erealValue .f32 (e 116)) ::
     (3590, Assumption.erealValue .f32 (e 117)) ::
     (3594, Assumption.erealValue .f32 (e 118)) ::
     (3596, Assumption.erealValue .f32 (e 119)) ::
     (3600, Assumption.erealValue .f32 (e 120)) ::
     (3602, Assumption.erealValue .f32 (e 121)) ::
     (3606, Assumption.erealValue .f32 (e 122)) ::
     (3608, Assumption.erealValue .f32 (e 123)) ::
     (3612, Assumption.erealValue .f32 (e 124)) ::
     (3614, Assumption.erealValue .f32 (e 125)) ::
     (3618, Assumption.erealValue .f32 (e 126)) ::
     (3619, Assumption.erealValue .f32 (e 127)) :: []) := by
  seg_sym using (intro t h; seg_fp h using first | rfl | sym_close)

private theorem mask_fold_3a (L : Launch) (g : Nat) (e : Nat → EReal) (a0 a1 a2 a3 : EReal) :
    ∃ n, Seg kernel Assumptions.all L g n 4377
    ((3664, Assumption.erealValue .f32 (a0)) ::
     (3665, Assumption.erealValue .f32 (a1)) ::
     (3666, Assumption.erealValue .f32 (a2)) ::
     (3667, Assumption.erealValue .f32 (a3)) ::
     (3528, Assumption.erealValue .f32 (e 96)) ::
     (3530, Assumption.erealValue .f32 (e 97)) ::
     (3534, Assumption.erealValue .f32 (e 98)) ::
     (3536, Assumption.erealValue .f32 (e 99)) ::
     (3540, Assumption.erealValue .f32 (e 100)) ::
     (3542, Assumption.erealValue .f32 (e 101)) ::
     (3546, Assumption.erealValue .f32 (e 102)) ::
     (3548, Assumption.erealValue .f32 (e 103)) ::
     (3552, Assumption.erealValue .f32 (e 104)) ::
     (3554, Assumption.erealValue .f32 (e 105)) ::
     (3558, Assumption.erealValue .f32 (e 106)) ::
     (3560, Assumption.erealValue .f32 (e 107)) ::
     (3564, Assumption.erealValue .f32 (e 108)) ::
     (3566, Assumption.erealValue .f32 (e 109)) ::
     (3570, Assumption.erealValue .f32 (e 110)) ::
     (3572, Assumption.erealValue .f32 (e 111)) ::
     (3576, Assumption.erealValue .f32 (e 112)) ::
     (3578, Assumption.erealValue .f32 (e 113)) ::
     (3582, Assumption.erealValue .f32 (e 114)) ::
     (3584, Assumption.erealValue .f32 (e 115)) ::
     (3588, Assumption.erealValue .f32 (e 116)) ::
     (3590, Assumption.erealValue .f32 (e 117)) ::
     (3594, Assumption.erealValue .f32 (e 118)) ::
     (3596, Assumption.erealValue .f32 (e 119)) ::
     (3600, Assumption.erealValue .f32 (e 120)) ::
     (3602, Assumption.erealValue .f32 (e 121)) ::
     (3606, Assumption.erealValue .f32 (e 122)) ::
     (3608, Assumption.erealValue .f32 (e 123)) ::
     (3612, Assumption.erealValue .f32 (e 124)) ::
     (3614, Assumption.erealValue .f32 (e 125)) ::
     (3618, Assumption.erealValue .f32 (e 126)) ::
     (3619, Assumption.erealValue .f32 (e 127)) :: [])
    4385
    ((3672, Assumption.erealValue .f32 (foldE3a_0 e a0)) ::
     (3673, Assumption.erealValue .f32 (foldE3a_1 e a1)) ::
     (3674, Assumption.erealValue .f32 (foldE3a_2 e a2)) ::
     (3675, Assumption.erealValue .f32 (foldE3a_3 e a3)) ::
     (3576, Assumption.erealValue .f32 (e 112)) ::
     (3578, Assumption.erealValue .f32 (e 113)) ::
     (3582, Assumption.erealValue .f32 (e 114)) ::
     (3584, Assumption.erealValue .f32 (e 115)) ::
     (3588, Assumption.erealValue .f32 (e 116)) ::
     (3590, Assumption.erealValue .f32 (e 117)) ::
     (3594, Assumption.erealValue .f32 (e 118)) ::
     (3596, Assumption.erealValue .f32 (e 119)) ::
     (3600, Assumption.erealValue .f32 (e 120)) ::
     (3602, Assumption.erealValue .f32 (e 121)) ::
     (3606, Assumption.erealValue .f32 (e 122)) ::
     (3608, Assumption.erealValue .f32 (e 123)) ::
     (3612, Assumption.erealValue .f32 (e 124)) ::
     (3614, Assumption.erealValue .f32 (e 125)) ::
     (3618, Assumption.erealValue .f32 (e 126)) ::
     (3619, Assumption.erealValue .f32 (e 127)) :: []) := by
  seg_sym using (intro t h; seg_fp h using first | rfl | sym_close)

private theorem mask_fold_3b (L : Launch) (g : Nat) (e : Nat → EReal) (a0 a1 a2 a3 : EReal) :
    ∃ n, Seg kernel Assumptions.all L g n 4385
    ((3672, Assumption.erealValue .f32 (a0)) ::
     (3673, Assumption.erealValue .f32 (a1)) ::
     (3674, Assumption.erealValue .f32 (a2)) ::
     (3675, Assumption.erealValue .f32 (a3)) ::
     (3576, Assumption.erealValue .f32 (e 112)) ::
     (3578, Assumption.erealValue .f32 (e 113)) ::
     (3582, Assumption.erealValue .f32 (e 114)) ::
     (3584, Assumption.erealValue .f32 (e 115)) ::
     (3588, Assumption.erealValue .f32 (e 116)) ::
     (3590, Assumption.erealValue .f32 (e 117)) ::
     (3594, Assumption.erealValue .f32 (e 118)) ::
     (3596, Assumption.erealValue .f32 (e 119)) ::
     (3600, Assumption.erealValue .f32 (e 120)) ::
     (3602, Assumption.erealValue .f32 (e 121)) ::
     (3606, Assumption.erealValue .f32 (e 122)) ::
     (3608, Assumption.erealValue .f32 (e 123)) ::
     (3612, Assumption.erealValue .f32 (e 124)) ::
     (3614, Assumption.erealValue .f32 (e 125)) ::
     (3618, Assumption.erealValue .f32 (e 126)) ::
     (3619, Assumption.erealValue .f32 (e 127)) :: [])
    4395 [(7256, Assumption.erealValue .f32 (foldE3b e a0 a1 a2 a3))] := by
  seg_sym using (intro t h; seg_fp h using first | rfl | sym_close)

private theorem foldE_eq (m : BitVec 64) (sc : Nat → EReal) :
    let e : Nat → EReal := fun i => mre (i / 32) m (i % 32) (sc i)
    foldE3b e
      (foldE3a_0 e (foldE2_0 e (foldE1_0 e (foldE0_0 e))))
      (foldE3a_1 e (foldE2_1 e (foldE1_1 e (foldE0_1 e))))
      (foldE3a_2 e (foldE2_2 e (foldE1_2 e (foldE0_2 e))))
      (foldE3a_3 e (foldE2_3 e (foldE1_3 e (foldE0_3 e)))) =
    foldM m sc := rfl

/-- **The fold of the masked elements.** -/
theorem mask_fold (L : Launch) (g : Nat) (m : BitVec 64) (sc : Nat → ℝ) (bf : Nat → Bool) :
    ∃ n, Seg kernel Assumptions.all L g n 4329
    ((3240, if mkeep0 0 m = true then bv32 bf sc 0
         else .bits 32 (BitVec.ofNat 64 4286578688)) ::
     (3242, if mdrop 0 m 1 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 1) ::
     (3246, if mdrop 0 m 2 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 2) ::
     (3248, if mdrop 0 m 3 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 3) ::
     (3252, if mdrop 0 m 4 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 4) ::
     (3254, if mdrop 0 m 5 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 5) ::
     (3258, if mdrop 0 m 6 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 6) ::
     (3260, if mdrop 0 m 7 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 7) ::
     (3264, if mdrop 0 m 8 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 8) ::
     (3266, if mdrop 0 m 9 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 9) ::
     (3270, if mdrop 0 m 10 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 10) ::
     (3272, if mdrop 0 m 11 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 11) ::
     (3276, if mdrop 0 m 12 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 12) ::
     (3278, if mdrop 0 m 13 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 13) ::
     (3282, if mdrop 0 m 14 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 14) ::
     (3284, if mdrop 0 m 15 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 15) ::
     (3288, if mdrop 0 m 16 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 16) ::
     (3290, if mdrop 0 m 17 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 17) ::
     (3294, if mdrop 0 m 18 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 18) ::
     (3296, if mdrop 0 m 19 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 19) ::
     (3300, if mdrop 0 m 20 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 20) ::
     (3302, if mdrop 0 m 21 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 21) ::
     (3306, if mdrop 0 m 22 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 22) ::
     (3308, if mdrop 0 m 23 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 23) ::
     (3312, if mdrop 0 m 24 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 24) ::
     (3314, if mdrop 0 m 25 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 25) ::
     (3318, if mdrop 0 m 26 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 26) ::
     (3320, if mdrop 0 m 27 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 27) ::
     (3324, if mdrop 0 m 28 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 28) ::
     (3326, if mdrop 0 m 29 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 29) ::
     (3330, if mdrop 0 m 30 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 30) ::
     (3331, if mdrop31 0 m = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 31) ::
     (3336, if mkeep0 1 m = true then bv32 bf sc 32
         else .bits 32 (BitVec.ofNat 64 4286578688)) ::
     (3338, if mdrop 1 m 1 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 33) ::
     (3342, if mdrop 1 m 2 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 34) ::
     (3344, if mdrop 1 m 3 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 35) ::
     (3348, if mdrop 1 m 4 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 36) ::
     (3350, if mdrop 1 m 5 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 37) ::
     (3354, if mdrop 1 m 6 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 38) ::
     (3356, if mdrop 1 m 7 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 39) ::
     (3360, if mdrop 1 m 8 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 40) ::
     (3362, if mdrop 1 m 9 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 41) ::
     (3366, if mdrop 1 m 10 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 42) ::
     (3368, if mdrop 1 m 11 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 43) ::
     (3372, if mdrop 1 m 12 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 44) ::
     (3374, if mdrop 1 m 13 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 45) ::
     (3378, if mdrop 1 m 14 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 46) ::
     (3380, if mdrop 1 m 15 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 47) ::
     (3384, if mdrop 1 m 16 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 48) ::
     (3386, if mdrop 1 m 17 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 49) ::
     (3390, if mdrop 1 m 18 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 50) ::
     (3392, if mdrop 1 m 19 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 51) ::
     (3396, if mdrop 1 m 20 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 52) ::
     (3398, if mdrop 1 m 21 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 53) ::
     (3402, if mdrop 1 m 22 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 54) ::
     (3404, if mdrop 1 m 23 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 55) ::
     (3408, if mdrop 1 m 24 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 56) ::
     (3410, if mdrop 1 m 25 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 57) ::
     (3414, if mdrop 1 m 26 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 58) ::
     (3416, if mdrop 1 m 27 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 59) ::
     (3420, if mdrop 1 m 28 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 60) ::
     (3422, if mdrop 1 m 29 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 61) ::
     (3426, if mdrop 1 m 30 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 62) ::
     (3427, if mdrop31 1 m = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 63) ::
     (3432, if mkeep0 2 m = true then bv32 bf sc 64
         else .bits 32 (BitVec.ofNat 64 4286578688)) ::
     (3434, if mdrop 2 m 1 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 65) ::
     (3438, if mdrop 2 m 2 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 66) ::
     (3440, if mdrop 2 m 3 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 67) ::
     (3444, if mdrop 2 m 4 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 68) ::
     (3446, if mdrop 2 m 5 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 69) ::
     (3450, if mdrop 2 m 6 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 70) ::
     (3452, if mdrop 2 m 7 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 71) ::
     (3456, if mdrop 2 m 8 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 72) ::
     (3458, if mdrop 2 m 9 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 73) ::
     (3462, if mdrop 2 m 10 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 74) ::
     (3464, if mdrop 2 m 11 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 75) ::
     (3468, if mdrop 2 m 12 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 76) ::
     (3470, if mdrop 2 m 13 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 77) ::
     (3474, if mdrop 2 m 14 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 78) ::
     (3476, if mdrop 2 m 15 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 79) ::
     (3480, if mdrop 2 m 16 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 80) ::
     (3482, if mdrop 2 m 17 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 81) ::
     (3486, if mdrop 2 m 18 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 82) ::
     (3488, if mdrop 2 m 19 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 83) ::
     (3492, if mdrop 2 m 20 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 84) ::
     (3494, if mdrop 2 m 21 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 85) ::
     (3498, if mdrop 2 m 22 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 86) ::
     (3500, if mdrop 2 m 23 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 87) ::
     (3504, if mdrop 2 m 24 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 88) ::
     (3506, if mdrop 2 m 25 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 89) ::
     (3510, if mdrop 2 m 26 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 90) ::
     (3512, if mdrop 2 m 27 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 91) ::
     (3516, if mdrop 2 m 28 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 92) ::
     (3518, if mdrop 2 m 29 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 93) ::
     (3522, if mdrop 2 m 30 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 94) ::
     (3523, if mdrop31 2 m = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 95) ::
     (3528, if mkeep0 3 m = true then bv32 bf sc 96
         else .bits 32 (BitVec.ofNat 64 4286578688)) ::
     (3530, if mdrop 3 m 1 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 97) ::
     (3534, if mdrop 3 m 2 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 98) ::
     (3536, if mdrop 3 m 3 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 99) ::
     (3540, if mdrop 3 m 4 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 100) ::
     (3542, if mdrop 3 m 5 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 101) ::
     (3546, if mdrop 3 m 6 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 102) ::
     (3548, if mdrop 3 m 7 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 103) ::
     (3552, if mdrop 3 m 8 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 104) ::
     (3554, if mdrop 3 m 9 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 105) ::
     (3558, if mdrop 3 m 10 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 106) ::
     (3560, if mdrop 3 m 11 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 107) ::
     (3564, if mdrop 3 m 12 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 108) ::
     (3566, if mdrop 3 m 13 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 109) ::
     (3570, if mdrop 3 m 14 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 110) ::
     (3572, if mdrop 3 m 15 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 111) ::
     (3576, if mdrop 3 m 16 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 112) ::
     (3578, if mdrop 3 m 17 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 113) ::
     (3582, if mdrop 3 m 18 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 114) ::
     (3584, if mdrop 3 m 19 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 115) ::
     (3588, if mdrop 3 m 20 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 116) ::
     (3590, if mdrop 3 m 21 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 117) ::
     (3594, if mdrop 3 m 22 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 118) ::
     (3596, if mdrop 3 m 23 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 119) ::
     (3600, if mdrop 3 m 24 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 120) ::
     (3602, if mdrop 3 m 25 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 121) ::
     (3606, if mdrop 3 m 26 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 122) ::
     (3608, if mdrop 3 m 27 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 123) ::
     (3612, if mdrop 3 m 28 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 124) ::
     (3614, if mdrop 3 m 29 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 125) ::
     (3618, if mdrop 3 m 30 = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 126) ::
     (3619, if mdrop31 3 m = true then .bits 32 (BitVec.ofNat 64 4286578688)
         else bv32 bf sc 127) :: [])
    4395 [(7256, Assumption.erealValue .f32 (foldM m (bpe bf sc)))] := by
  let e : Nat → EReal := fun i => mre (i / 32) m (i % 32) (bpe bf sc i)
  have hSeg := Seg.comp_ex (mask_fold_0 L g e) <|
    Seg.comp_ex (mask_fold_1 L g e (foldE0_0 e) (foldE0_1 e) (foldE0_2 e) (foldE0_3 e)) <|
    Seg.comp_ex (mask_fold_2 L g e
      (foldE1_0 e (foldE0_0 e)) (foldE1_1 e (foldE0_1 e))
      (foldE1_2 e (foldE0_2 e)) (foldE1_3 e (foldE0_3 e))) <|
    Seg.comp_ex (mask_fold_3a L g e
      (foldE2_0 e (foldE1_0 e (foldE0_0 e)))
      (foldE2_1 e (foldE1_1 e (foldE0_1 e)))
      (foldE2_2 e (foldE1_2 e (foldE0_2 e)))
      (foldE2_3 e (foldE1_3 e (foldE0_3 e)))) <|
    mask_fold_3b L g e
      (foldE3a_0 e (foldE2_0 e (foldE1_0 e (foldE0_0 e))))
      (foldE3a_1 e (foldE2_1 e (foldE1_1 e (foldE0_1 e))))
      (foldE3a_2 e (foldE2_2 e (foldE1_2 e (foldE0_2 e))))
      (foldE3a_3 e (foldE2_3 e (foldE1_3 e (foldE0_3 e))))
  rw [foldE_eq m (bpe bf sc)] at hSeg
  refine Eq.mp ?_ hSeg
  congr 1; funext n; refine congrArg (fun F => Seg kernel Assumptions.all L g n 4329 F 4395 _) ?_
  have cons_eq : ∀ {a b : Nat × Value} {l₁ l₂ : List (Nat × Value)},
      a.1 = b.1 → a.2 = b.2 → l₁ = l₂ → a :: l₁ = b :: l₂ := by
    intro ⟨r1, v1⟩ ⟨r2, v2⟩ l1 l2 h1 h2 h3; subst h1 h2 h3; rfl
  repeat (first
    | (apply cons_eq
       · rfl
       · first
           | rw [keep0_eq]
           | rw [drop31_eq]
           | (rw [drop_eq] <;> decide))
    | exact rfl)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax
