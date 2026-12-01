-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.Thread_DataLib

/-! # FirstCarry scalar run conditions and values -/

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
open PTX PTX.Flow

noncomputable section

/-! ## `r766`: pcs 766–769 -/

@[expose]
def r766_v766 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 32800 [V 2250])
@[expose]
def r766_v767 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r766_v766 V])
@[expose]
def r766_v768 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r766_v767 V])
@[expose]
def r766_v769 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r766_v768 V, r766_v766 V])

/-- The facts at pc 766. -/
@[expose]
def r766_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 770. -/
@[expose]
def r766_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2366, r766_v769 V)
]

/-- The condition of `r766`: each piece's outcomes are no fault. -/
@[expose]
def r766_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 32800 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r766_v766 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r766_v767 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r766_v768 V, r766_v766 V] = .ok w) ∧ True

/-! ## `r771`: pcs 771–774 -/

@[expose]
def r771_v771 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 36864 [V 2250])
@[expose]
def r771_v772 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r771_v771 V])
@[expose]
def r771_v773 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r771_v772 V])
@[expose]
def r771_v774 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r771_v773 V, r771_v771 V])

/-- The facts at pc 771. -/
@[expose]
def r771_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 775. -/
@[expose]
def r771_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2370, r771_v774 V)
]

/-- The condition of `r771`: each piece's outcomes are no fault. -/
@[expose]
def r771_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 36864 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r771_v771 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r771_v772 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r771_v773 V, r771_v771 V] = .ok w) ∧ True

/-! ## `r776`: pcs 776–779 -/

@[expose]
def r776_v776 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 36896 [V 2250])
@[expose]
def r776_v777 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r776_v776 V])
@[expose]
def r776_v778 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r776_v777 V])
@[expose]
def r776_v779 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r776_v778 V, r776_v776 V])

/-- The facts at pc 776. -/
@[expose]
def r776_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 780. -/
@[expose]
def r776_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2374, r776_v779 V)
]

/-- The condition of `r776`: each piece's outcomes are no fault. -/
@[expose]
def r776_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 36896 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r776_v776 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r776_v777 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r776_v778 V, r776_v776 V] = .ok w) ∧ True

/-! ## `r781`: pcs 781–784 -/

@[expose]
def r781_v781 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 33024 [V 2250])
@[expose]
def r781_v782 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r781_v781 V])
@[expose]
def r781_v783 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r781_v782 V])
@[expose]
def r781_v784 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r781_v783 V, r781_v781 V])

/-- The facts at pc 781. -/
@[expose]
def r781_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 785. -/
@[expose]
def r781_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2378, r781_v784 V)
]

/-- The condition of `r781`: each piece's outcomes are no fault. -/
@[expose]
def r781_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 33024 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r781_v781 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r781_v782 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r781_v783 V, r781_v781 V] = .ok w) ∧ True

/-! ## `r786`: pcs 786–789 -/

@[expose]
def r786_v786 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 33056 [V 2250])
@[expose]
def r786_v787 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r786_v786 V])
@[expose]
def r786_v788 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r786_v787 V])
@[expose]
def r786_v789 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r786_v788 V, r786_v786 V])

/-- The facts at pc 786. -/
@[expose]
def r786_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 790. -/
@[expose]
def r786_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2382, r786_v789 V)
]

/-- The condition of `r786`: each piece's outcomes are no fault. -/
@[expose]
def r786_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 33056 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r786_v786 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r786_v787 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r786_v788 V, r786_v786 V] = .ok w) ∧ True

/-! ## `r791`: pcs 791–794 -/

@[expose]
def r791_v791 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 37120 [V 2250])
@[expose]
def r791_v792 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r791_v791 V])
@[expose]
def r791_v793 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r791_v792 V])
@[expose]
def r791_v794 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r791_v793 V, r791_v791 V])

/-- The facts at pc 791. -/
@[expose]
def r791_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 795. -/
@[expose]
def r791_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2386, r791_v794 V)
]

/-- The condition of `r791`: each piece's outcomes are no fault. -/
@[expose]
def r791_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 37120 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r791_v791 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r791_v792 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r791_v793 V, r791_v791 V] = .ok w) ∧ True

/-! ## `r796`: pcs 796–799 -/

@[expose]
def r796_v796 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 37152 [V 2250])
@[expose]
def r796_v797 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r796_v796 V])
@[expose]
def r796_v798 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r796_v797 V])
@[expose]
def r796_v799 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r796_v798 V, r796_v796 V])

/-- The facts at pc 796. -/
@[expose]
def r796_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 800. -/
@[expose]
def r796_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2390, r796_v799 V)
]

/-- The condition of `r796`: each piece's outcomes are no fault. -/
@[expose]
def r796_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 37152 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r796_v796 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r796_v797 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r796_v798 V, r796_v796 V] = .ok w) ∧ True

/-! ## `r801`: pcs 801–804 -/

@[expose]
def r801_v801 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 33280 [V 2250])
@[expose]
def r801_v802 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r801_v801 V])
@[expose]
def r801_v803 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r801_v802 V])
@[expose]
def r801_v804 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r801_v803 V, r801_v801 V])

/-- The facts at pc 801. -/
@[expose]
def r801_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 805. -/
@[expose]
def r801_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2394, r801_v804 V)
]

/-- The condition of `r801`: each piece's outcomes are no fault. -/
@[expose]
def r801_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 33280 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r801_v801 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r801_v802 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r801_v803 V, r801_v801 V] = .ok w) ∧ True

/-! ## `r806`: pcs 806–809 -/

@[expose]
def r806_v806 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 33312 [V 2250])
@[expose]
def r806_v807 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r806_v806 V])
@[expose]
def r806_v808 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r806_v807 V])
@[expose]
def r806_v809 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r806_v808 V, r806_v806 V])

/-- The facts at pc 806. -/
@[expose]
def r806_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 810. -/
@[expose]
def r806_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2398, r806_v809 V)
]

/-- The condition of `r806`: each piece's outcomes are no fault. -/
@[expose]
def r806_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 33312 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r806_v806 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r806_v807 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r806_v808 V, r806_v806 V] = .ok w) ∧ True

/-! ## `r811`: pcs 811–814 -/

@[expose]
def r811_v811 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 37376 [V 2250])
@[expose]
def r811_v812 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r811_v811 V])
@[expose]
def r811_v813 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r811_v812 V])
@[expose]
def r811_v814 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r811_v813 V, r811_v811 V])

/-- The facts at pc 811. -/
@[expose]
def r811_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 815. -/
@[expose]
def r811_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2402, r811_v814 V)
]

/-- The condition of `r811`: each piece's outcomes are no fault. -/
@[expose]
def r811_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 37376 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r811_v811 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r811_v812 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r811_v813 V, r811_v811 V] = .ok w) ∧ True

/-! ## `r816`: pcs 816–819 -/

@[expose]
def r816_v816 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 37408 [V 2250])
@[expose]
def r816_v817 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r816_v816 V])
@[expose]
def r816_v818 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r816_v817 V])
@[expose]
def r816_v819 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r816_v818 V, r816_v816 V])

/-- The facts at pc 816. -/
@[expose]
def r816_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 820. -/
@[expose]
def r816_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2406, r816_v819 V)
]

/-- The condition of `r816`: each piece's outcomes are no fault. -/
@[expose]
def r816_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 37408 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r816_v816 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r816_v817 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r816_v818 V, r816_v816 V] = .ok w) ∧ True

/-! ## `r821`: pcs 821–824 -/

@[expose]
def r821_v821 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 33536 [V 2250])
@[expose]
def r821_v822 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r821_v821 V])
@[expose]
def r821_v823 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r821_v822 V])
@[expose]
def r821_v824 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r821_v823 V, r821_v821 V])

/-- The facts at pc 821. -/
@[expose]
def r821_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 825. -/
@[expose]
def r821_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2410, r821_v824 V)
]

/-- The condition of `r821`: each piece's outcomes are no fault. -/
@[expose]
def r821_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 33536 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r821_v821 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r821_v822 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r821_v823 V, r821_v821 V] = .ok w) ∧ True

/-! ## `r826`: pcs 826–829 -/

@[expose]
def r826_v826 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 33568 [V 2250])
@[expose]
def r826_v827 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r826_v826 V])
@[expose]
def r826_v828 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r826_v827 V])
@[expose]
def r826_v829 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r826_v828 V, r826_v826 V])

/-- The facts at pc 826. -/
@[expose]
def r826_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 830. -/
@[expose]
def r826_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2414, r826_v829 V)
]

/-- The condition of `r826`: each piece's outcomes are no fault. -/
@[expose]
def r826_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 33568 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r826_v826 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r826_v827 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r826_v828 V, r826_v826 V] = .ok w) ∧ True

/-! ## `r831`: pcs 831–834 -/

@[expose]
def r831_v831 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 37632 [V 2250])
@[expose]
def r831_v832 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r831_v831 V])
@[expose]
def r831_v833 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r831_v832 V])
@[expose]
def r831_v834 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r831_v833 V, r831_v831 V])

/-- The facts at pc 831. -/
@[expose]
def r831_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 835. -/
@[expose]
def r831_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2418, r831_v834 V)
]

/-- The condition of `r831`: each piece's outcomes are no fault. -/
@[expose]
def r831_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 37632 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r831_v831 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r831_v832 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r831_v833 V, r831_v831 V] = .ok w) ∧ True

/-! ## `r836`: pcs 836–839 -/

@[expose]
def r836_v836 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 37664 [V 2250])
@[expose]
def r836_v837 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r836_v836 V])
@[expose]
def r836_v838 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r836_v837 V])
@[expose]
def r836_v839 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r836_v838 V, r836_v836 V])

/-- The facts at pc 836. -/
@[expose]
def r836_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 840. -/
@[expose]
def r836_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2422, r836_v839 V)
]

/-- The condition of `r836`: each piece's outcomes are no fault. -/
@[expose]
def r836_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 37664 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r836_v836 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r836_v837 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r836_v838 V, r836_v836 V] = .ok w) ∧ True

/-! ## `r841`: pcs 841–844 -/

@[expose]
def r841_v841 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 40960 [V 2250])
@[expose]
def r841_v842 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r841_v841 V])
@[expose]
def r841_v843 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r841_v842 V])
@[expose]
def r841_v844 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r841_v843 V, r841_v841 V])

/-- The facts at pc 841. -/
@[expose]
def r841_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 845. -/
@[expose]
def r841_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2426, r841_v844 V)
]

/-- The condition of `r841`: each piece's outcomes are no fault. -/
@[expose]
def r841_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 40960 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r841_v841 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r841_v842 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r841_v843 V, r841_v841 V] = .ok w) ∧ True

/-! ## `r846`: pcs 846–849 -/

@[expose]
def r846_v846 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 40992 [V 2250])
@[expose]
def r846_v847 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r846_v846 V])
@[expose]
def r846_v848 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r846_v847 V])
@[expose]
def r846_v849 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r846_v848 V, r846_v846 V])

/-- The facts at pc 846. -/
@[expose]
def r846_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 850. -/
@[expose]
def r846_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2430, r846_v849 V)
]

/-- The condition of `r846`: each piece's outcomes are no fault. -/
@[expose]
def r846_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 40992 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r846_v846 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r846_v847 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r846_v848 V, r846_v846 V] = .ok w) ∧ True

/-! ## `r851`: pcs 851–854 -/

@[expose]
def r851_v851 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 45056 [V 2250])
@[expose]
def r851_v852 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r851_v851 V])
@[expose]
def r851_v853 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r851_v852 V])
@[expose]
def r851_v854 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r851_v853 V, r851_v851 V])

/-- The facts at pc 851. -/
@[expose]
def r851_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 855. -/
@[expose]
def r851_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2434, r851_v854 V)
]

/-- The condition of `r851`: each piece's outcomes are no fault. -/
@[expose]
def r851_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 45056 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r851_v851 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r851_v852 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r851_v853 V, r851_v851 V] = .ok w) ∧ True

/-! ## `r856`: pcs 856–859 -/

@[expose]
def r856_v856 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 45088 [V 2250])
@[expose]
def r856_v857 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r856_v856 V])
@[expose]
def r856_v858 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r856_v857 V])
@[expose]
def r856_v859 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r856_v858 V, r856_v856 V])

/-- The facts at pc 856. -/
@[expose]
def r856_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 860. -/
@[expose]
def r856_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2438, r856_v859 V)
]

/-- The condition of `r856`: each piece's outcomes are no fault. -/
@[expose]
def r856_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 45088 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r856_v856 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r856_v857 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r856_v858 V, r856_v856 V] = .ok w) ∧ True

/-! ## `r861`: pcs 861–864 -/

@[expose]
def r861_v861 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 41216 [V 2250])
@[expose]
def r861_v862 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r861_v861 V])
@[expose]
def r861_v863 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r861_v862 V])
@[expose]
def r861_v864 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r861_v863 V, r861_v861 V])

/-- The facts at pc 861. -/
@[expose]
def r861_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 865. -/
@[expose]
def r861_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2442, r861_v864 V)
]

/-- The condition of `r861`: each piece's outcomes are no fault. -/
@[expose]
def r861_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 41216 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r861_v861 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r861_v862 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r861_v863 V, r861_v861 V] = .ok w) ∧ True

/-! ## `r866`: pcs 866–869 -/

@[expose]
def r866_v866 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 41248 [V 2250])
@[expose]
def r866_v867 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r866_v866 V])
@[expose]
def r866_v868 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r866_v867 V])
@[expose]
def r866_v869 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r866_v868 V, r866_v866 V])

/-- The facts at pc 866. -/
@[expose]
def r866_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 870. -/
@[expose]
def r866_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2446, r866_v869 V)
]

/-- The condition of `r866`: each piece's outcomes are no fault. -/
@[expose]
def r866_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 41248 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r866_v866 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r866_v867 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r866_v868 V, r866_v866 V] = .ok w) ∧ True

/-! ## `r871`: pcs 871–874 -/

@[expose]
def r871_v871 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 45312 [V 2250])
@[expose]
def r871_v872 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r871_v871 V])
@[expose]
def r871_v873 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r871_v872 V])
@[expose]
def r871_v874 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r871_v873 V, r871_v871 V])

/-- The facts at pc 871. -/
@[expose]
def r871_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 875. -/
@[expose]
def r871_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2450, r871_v874 V)
]

/-- The condition of `r871`: each piece's outcomes are no fault. -/
@[expose]
def r871_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 45312 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r871_v871 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r871_v872 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r871_v873 V, r871_v871 V] = .ok w) ∧ True

/-! ## `r876`: pcs 876–879 -/

@[expose]
def r876_v876 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 45344 [V 2250])
@[expose]
def r876_v877 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r876_v876 V])
@[expose]
def r876_v878 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r876_v877 V])
@[expose]
def r876_v879 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r876_v878 V, r876_v876 V])

/-- The facts at pc 876. -/
@[expose]
def r876_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 880. -/
@[expose]
def r876_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2454, r876_v879 V)
]

/-- The condition of `r876`: each piece's outcomes are no fault. -/
@[expose]
def r876_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 45344 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r876_v876 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r876_v877 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r876_v878 V, r876_v876 V] = .ok w) ∧ True

/-! ## `r881`: pcs 881–884 -/

@[expose]
def r881_v881 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 41472 [V 2250])
@[expose]
def r881_v882 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r881_v881 V])
@[expose]
def r881_v883 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r881_v882 V])
@[expose]
def r881_v884 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r881_v883 V, r881_v881 V])

/-- The facts at pc 881. -/
@[expose]
def r881_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 885. -/
@[expose]
def r881_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2458, r881_v884 V)
]

/-- The condition of `r881`: each piece's outcomes are no fault. -/
@[expose]
def r881_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 41472 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r881_v881 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r881_v882 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r881_v883 V, r881_v881 V] = .ok w) ∧ True

/-! ## `r886`: pcs 886–889 -/

@[expose]
def r886_v886 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 41504 [V 2250])
@[expose]
def r886_v887 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r886_v886 V])
@[expose]
def r886_v888 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r886_v887 V])
@[expose]
def r886_v889 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r886_v888 V, r886_v886 V])

/-- The facts at pc 886. -/
@[expose]
def r886_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 890. -/
@[expose]
def r886_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2462, r886_v889 V)
]

/-- The condition of `r886`: each piece's outcomes are no fault. -/
@[expose]
def r886_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 41504 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r886_v886 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r886_v887 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r886_v888 V, r886_v886 V] = .ok w) ∧ True

/-! ## `r891`: pcs 891–894 -/

@[expose]
def r891_v891 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 45568 [V 2250])
@[expose]
def r891_v892 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r891_v891 V])
@[expose]
def r891_v893 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r891_v892 V])
@[expose]
def r891_v894 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r891_v893 V, r891_v891 V])

/-- The facts at pc 891. -/
@[expose]
def r891_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 895. -/
@[expose]
def r891_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2466, r891_v894 V)
]

/-- The condition of `r891`: each piece's outcomes are no fault. -/
@[expose]
def r891_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 45568 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r891_v891 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r891_v892 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r891_v893 V, r891_v891 V] = .ok w) ∧ True

/-! ## `r896`: pcs 896–899 -/

@[expose]
def r896_v896 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 45600 [V 2250])
@[expose]
def r896_v897 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r896_v896 V])
@[expose]
def r896_v898 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r896_v897 V])
@[expose]
def r896_v899 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r896_v898 V, r896_v896 V])

/-- The facts at pc 896. -/
@[expose]
def r896_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 900. -/
@[expose]
def r896_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2470, r896_v899 V)
]

/-- The condition of `r896`: each piece's outcomes are no fault. -/
@[expose]
def r896_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 45600 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r896_v896 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r896_v897 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r896_v898 V, r896_v896 V] = .ok w) ∧ True

/-! ## `r901`: pcs 901–904 -/

@[expose]
def r901_v901 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 41728 [V 2250])
@[expose]
def r901_v902 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r901_v901 V])
@[expose]
def r901_v903 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r901_v902 V])
@[expose]
def r901_v904 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r901_v903 V, r901_v901 V])

/-- The facts at pc 901. -/
@[expose]
def r901_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 905. -/
@[expose]
def r901_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2474, r901_v904 V)
]

/-- The condition of `r901`: each piece's outcomes are no fault. -/
@[expose]
def r901_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 41728 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r901_v901 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r901_v902 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r901_v903 V, r901_v901 V] = .ok w) ∧ True

/-! ## `r906`: pcs 906–909 -/

@[expose]
def r906_v906 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 41760 [V 2250])
@[expose]
def r906_v907 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r906_v906 V])
@[expose]
def r906_v908 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r906_v907 V])
@[expose]
def r906_v909 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r906_v908 V, r906_v906 V])

/-- The facts at pc 906. -/
@[expose]
def r906_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 910. -/
@[expose]
def r906_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2478, r906_v909 V)
]

/-- The condition of `r906`: each piece's outcomes are no fault. -/
@[expose]
def r906_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 41760 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r906_v906 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r906_v907 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r906_v908 V, r906_v906 V] = .ok w) ∧ True

/-! ## `r911`: pcs 911–914 -/

@[expose]
def r911_v911 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 45824 [V 2250])
@[expose]
def r911_v912 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r911_v911 V])
@[expose]
def r911_v913 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r911_v912 V])
@[expose]
def r911_v914 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r911_v913 V, r911_v911 V])

/-- The facts at pc 911. -/
@[expose]
def r911_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 915. -/
@[expose]
def r911_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2482, r911_v914 V)
]

/-- The condition of `r911`: each piece's outcomes are no fault. -/
@[expose]
def r911_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 45824 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r911_v911 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r911_v912 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r911_v913 V, r911_v911 V] = .ok w) ∧ True

/-! ## `r916`: pcs 916–919 -/

@[expose]
def r916_v916 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 45856 [V 2250])
@[expose]
def r916_v917 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r916_v916 V])
@[expose]
def r916_v918 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r916_v917 V])
@[expose]
def r916_v919 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r916_v918 V, r916_v916 V])

/-- The facts at pc 916. -/
@[expose]
def r916_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 920. -/
@[expose]
def r916_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2486, r916_v919 V)
]

/-- The condition of `r916`: each piece's outcomes are no fault. -/
@[expose]
def r916_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 45856 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r916_v916 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r916_v917 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r916_v918 V, r916_v916 V] = .ok w) ∧ True

/-! ## `r921`: pcs 921–924 -/

@[expose]
def r921_v921 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 49152 [V 2250])
@[expose]
def r921_v922 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r921_v921 V])
@[expose]
def r921_v923 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r921_v922 V])
@[expose]
def r921_v924 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r921_v923 V, r921_v921 V])

/-- The facts at pc 921. -/
@[expose]
def r921_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 925. -/
@[expose]
def r921_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2490, r921_v924 V)
]

/-- The condition of `r921`: each piece's outcomes are no fault. -/
@[expose]
def r921_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 49152 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r921_v921 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r921_v922 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r921_v923 V, r921_v921 V] = .ok w) ∧ True


end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
open PTX PTX.Flow

noncomputable section

set_option maxRecDepth 4096

/-! ## `r926`: pcs 926–929 -/

@[expose]
def r926_v926 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 49184 [V 2250])
@[expose]
def r926_v927 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r926_v926 V])
@[expose]
def r926_v928 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r926_v927 V])
@[expose]
def r926_v929 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r926_v928 V, r926_v926 V])

/-- The facts at pc 926. -/
@[expose]
def r926_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 930. -/
@[expose]
def r926_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2494, r926_v929 V)
]

/-- The condition of `r926`: each piece's outcomes are no fault. -/
@[expose]
def r926_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 49184 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r926_v926 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r926_v927 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r926_v928 V, r926_v926 V] = .ok w) ∧ True

/-! ## `r931`: pcs 931–934 -/

@[expose]
def r931_v931 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 53248 [V 2250])
@[expose]
def r931_v932 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r931_v931 V])
@[expose]
def r931_v933 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r931_v932 V])
@[expose]
def r931_v934 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r931_v933 V, r931_v931 V])

/-- The facts at pc 931. -/
@[expose]
def r931_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 935. -/
@[expose]
def r931_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2498, r931_v934 V)
]

/-- The condition of `r931`: each piece's outcomes are no fault. -/
@[expose]
def r931_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 53248 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r931_v931 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r931_v932 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r931_v933 V, r931_v931 V] = .ok w) ∧ True

/-! ## `r936`: pcs 936–939 -/

@[expose]
def r936_v936 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 53280 [V 2250])
@[expose]
def r936_v937 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r936_v936 V])
@[expose]
def r936_v938 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r936_v937 V])
@[expose]
def r936_v939 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r936_v938 V, r936_v936 V])

/-- The facts at pc 936. -/
@[expose]
def r936_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 940. -/
@[expose]
def r936_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2502, r936_v939 V)
]

/-- The condition of `r936`: each piece's outcomes are no fault. -/
@[expose]
def r936_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 53280 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r936_v936 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r936_v937 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r936_v938 V, r936_v936 V] = .ok w) ∧ True

/-! ## `r941`: pcs 941–944 -/

@[expose]
def r941_v941 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 49408 [V 2250])
@[expose]
def r941_v942 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r941_v941 V])
@[expose]
def r941_v943 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r941_v942 V])
@[expose]
def r941_v944 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r941_v943 V, r941_v941 V])

/-- The facts at pc 941. -/
@[expose]
def r941_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 945. -/
@[expose]
def r941_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2506, r941_v944 V)
]

/-- The condition of `r941`: each piece's outcomes are no fault. -/
@[expose]
def r941_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 49408 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r941_v941 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r941_v942 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r941_v943 V, r941_v941 V] = .ok w) ∧ True

/-! ## `r946`: pcs 946–949 -/

@[expose]
def r946_v946 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 49440 [V 2250])
@[expose]
def r946_v947 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r946_v946 V])
@[expose]
def r946_v948 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r946_v947 V])
@[expose]
def r946_v949 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r946_v948 V, r946_v946 V])

/-- The facts at pc 946. -/
@[expose]
def r946_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 950. -/
@[expose]
def r946_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2510, r946_v949 V)
]

/-- The condition of `r946`: each piece's outcomes are no fault. -/
@[expose]
def r946_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 49440 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r946_v946 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r946_v947 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r946_v948 V, r946_v946 V] = .ok w) ∧ True

/-! ## `r951`: pcs 951–954 -/

@[expose]
def r951_v951 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 53504 [V 2250])
@[expose]
def r951_v952 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r951_v951 V])
@[expose]
def r951_v953 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r951_v952 V])
@[expose]
def r951_v954 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r951_v953 V, r951_v951 V])

/-- The facts at pc 951. -/
@[expose]
def r951_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 955. -/
@[expose]
def r951_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2514, r951_v954 V)
]

/-- The condition of `r951`: each piece's outcomes are no fault. -/
@[expose]
def r951_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 53504 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r951_v951 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r951_v952 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r951_v953 V, r951_v951 V] = .ok w) ∧ True

/-! ## `r956`: pcs 956–959 -/

@[expose]
def r956_v956 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 53536 [V 2250])
@[expose]
def r956_v957 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r956_v956 V])
@[expose]
def r956_v958 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r956_v957 V])
@[expose]
def r956_v959 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r956_v958 V, r956_v956 V])

/-- The facts at pc 956. -/
@[expose]
def r956_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 960. -/
@[expose]
def r956_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2518, r956_v959 V)
]

/-- The condition of `r956`: each piece's outcomes are no fault. -/
@[expose]
def r956_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 53536 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r956_v956 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r956_v957 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r956_v958 V, r956_v956 V] = .ok w) ∧ True

/-! ## `r961`: pcs 961–964 -/

@[expose]
def r961_v961 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 49664 [V 2250])
@[expose]
def r961_v962 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r961_v961 V])
@[expose]
def r961_v963 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r961_v962 V])
@[expose]
def r961_v964 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r961_v963 V, r961_v961 V])

/-- The facts at pc 961. -/
@[expose]
def r961_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 965. -/
@[expose]
def r961_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2522, r961_v964 V)
]

/-- The condition of `r961`: each piece's outcomes are no fault. -/
@[expose]
def r961_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 49664 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r961_v961 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r961_v962 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r961_v963 V, r961_v961 V] = .ok w) ∧ True

/-! ## `r966`: pcs 966–969 -/

@[expose]
def r966_v966 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 49696 [V 2250])
@[expose]
def r966_v967 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r966_v966 V])
@[expose]
def r966_v968 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r966_v967 V])
@[expose]
def r966_v969 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r966_v968 V, r966_v966 V])

/-- The facts at pc 966. -/
@[expose]
def r966_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 970. -/
@[expose]
def r966_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2526, r966_v969 V)
]

/-- The condition of `r966`: each piece's outcomes are no fault. -/
@[expose]
def r966_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 49696 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r966_v966 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r966_v967 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r966_v968 V, r966_v966 V] = .ok w) ∧ True

/-! ## `r971`: pcs 971–974 -/

@[expose]
def r971_v971 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 53760 [V 2250])
@[expose]
def r971_v972 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r971_v971 V])
@[expose]
def r971_v973 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r971_v972 V])
@[expose]
def r971_v974 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r971_v973 V, r971_v971 V])

/-- The facts at pc 971. -/
@[expose]
def r971_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 975. -/
@[expose]
def r971_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2530, r971_v974 V)
]

/-- The condition of `r971`: each piece's outcomes are no fault. -/
@[expose]
def r971_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 53760 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r971_v971 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r971_v972 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r971_v973 V, r971_v971 V] = .ok w) ∧ True

/-! ## `r976`: pcs 976–979 -/

@[expose]
def r976_v976 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 53792 [V 2250])
@[expose]
def r976_v977 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r976_v976 V])
@[expose]
def r976_v978 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r976_v977 V])
@[expose]
def r976_v979 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r976_v978 V, r976_v976 V])

/-- The facts at pc 976. -/
@[expose]
def r976_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 980. -/
@[expose]
def r976_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2534, r976_v979 V)
]

/-- The condition of `r976`: each piece's outcomes are no fault. -/
@[expose]
def r976_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 53792 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r976_v976 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r976_v977 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r976_v978 V, r976_v976 V] = .ok w) ∧ True

/-! ## `r981`: pcs 981–984 -/

@[expose]
def r981_v981 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 49920 [V 2250])
@[expose]
def r981_v982 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r981_v981 V])
@[expose]
def r981_v983 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r981_v982 V])
@[expose]
def r981_v984 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r981_v983 V, r981_v981 V])

/-- The facts at pc 981. -/
@[expose]
def r981_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 985. -/
@[expose]
def r981_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2538, r981_v984 V)
]

/-- The condition of `r981`: each piece's outcomes are no fault. -/
@[expose]
def r981_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 49920 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r981_v981 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r981_v982 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r981_v983 V, r981_v981 V] = .ok w) ∧ True

/-! ## `r986`: pcs 986–989 -/

@[expose]
def r986_v986 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 49952 [V 2250])
@[expose]
def r986_v987 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r986_v986 V])
@[expose]
def r986_v988 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r986_v987 V])
@[expose]
def r986_v989 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r986_v988 V, r986_v986 V])

/-- The facts at pc 986. -/
@[expose]
def r986_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 990. -/
@[expose]
def r986_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2542, r986_v989 V)
]

/-- The condition of `r986`: each piece's outcomes are no fault. -/
@[expose]
def r986_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 49952 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r986_v986 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r986_v987 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r986_v988 V, r986_v986 V] = .ok w) ∧ True

/-! ## `r991`: pcs 991–994 -/

@[expose]
def r991_v991 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 54016 [V 2250])
@[expose]
def r991_v992 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r991_v991 V])
@[expose]
def r991_v993 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r991_v992 V])
@[expose]
def r991_v994 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r991_v993 V, r991_v991 V])

/-- The facts at pc 991. -/
@[expose]
def r991_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 995. -/
@[expose]
def r991_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2546, r991_v994 V)
]

/-- The condition of `r991`: each piece's outcomes are no fault. -/
@[expose]
def r991_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 54016 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r991_v991 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r991_v992 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r991_v993 V, r991_v991 V] = .ok w) ∧ True

/-! ## `r996`: pcs 996–999 -/

@[expose]
def r996_v996 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 54048 [V 2250])
@[expose]
def r996_v997 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r996_v996 V])
@[expose]
def r996_v998 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r996_v997 V])
@[expose]
def r996_v999 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r996_v998 V, r996_v996 V])

/-- The facts at pc 996. -/
@[expose]
def r996_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1000. -/
@[expose]
def r996_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2550, r996_v999 V)
]

/-- The condition of `r996`: each piece's outcomes are no fault. -/
@[expose]
def r996_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 54048 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r996_v996 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r996_v997 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r996_v998 V, r996_v996 V] = .ok w) ∧ True

/-! ## `r1001`: pcs 1001–1004 -/

@[expose]
def r1001_v1001 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 57344 [V 2250])
@[expose]
def r1001_v1002 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1001_v1001 V])
@[expose]
def r1001_v1003 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1001_v1002 V])
@[expose]
def r1001_v1004 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1001_v1003 V, r1001_v1001 V])

/-- The facts at pc 1001. -/
@[expose]
def r1001_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1005. -/
@[expose]
def r1001_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2554, r1001_v1004 V)
]

/-- The condition of `r1001`: each piece's outcomes are no fault. -/
@[expose]
def r1001_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 57344 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1001_v1001 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1001_v1002 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1001_v1003 V, r1001_v1001 V] = .ok w) ∧ True

/-! ## `r1006`: pcs 1006–1009 -/

@[expose]
def r1006_v1006 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 57376 [V 2250])
@[expose]
def r1006_v1007 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1006_v1006 V])
@[expose]
def r1006_v1008 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1006_v1007 V])
@[expose]
def r1006_v1009 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1006_v1008 V, r1006_v1006 V])

/-- The facts at pc 1006. -/
@[expose]
def r1006_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1010. -/
@[expose]
def r1006_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2558, r1006_v1009 V)
]

/-- The condition of `r1006`: each piece's outcomes are no fault. -/
@[expose]
def r1006_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 57376 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1006_v1006 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1006_v1007 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1006_v1008 V, r1006_v1006 V] = .ok w) ∧ True

/-! ## `r1011`: pcs 1011–1014 -/

@[expose]
def r1011_v1011 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 61440 [V 2250])
@[expose]
def r1011_v1012 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1011_v1011 V])
@[expose]
def r1011_v1013 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1011_v1012 V])
@[expose]
def r1011_v1014 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1011_v1013 V, r1011_v1011 V])

/-- The facts at pc 1011. -/
@[expose]
def r1011_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1015. -/
@[expose]
def r1011_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2562, r1011_v1014 V)
]

/-- The condition of `r1011`: each piece's outcomes are no fault. -/
@[expose]
def r1011_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 61440 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1011_v1011 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1011_v1012 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1011_v1013 V, r1011_v1011 V] = .ok w) ∧ True

/-! ## `r1016`: pcs 1016–1019 -/

@[expose]
def r1016_v1016 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 61472 [V 2250])
@[expose]
def r1016_v1017 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1016_v1016 V])
@[expose]
def r1016_v1018 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1016_v1017 V])
@[expose]
def r1016_v1019 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1016_v1018 V, r1016_v1016 V])

/-- The facts at pc 1016. -/
@[expose]
def r1016_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1020. -/
@[expose]
def r1016_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2566, r1016_v1019 V)
]

/-- The condition of `r1016`: each piece's outcomes are no fault. -/
@[expose]
def r1016_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 61472 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1016_v1016 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1016_v1017 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1016_v1018 V, r1016_v1016 V] = .ok w) ∧ True

/-! ## `r1021`: pcs 1021–1024 -/

@[expose]
def r1021_v1021 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 57600 [V 2250])
@[expose]
def r1021_v1022 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1021_v1021 V])
@[expose]
def r1021_v1023 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1021_v1022 V])
@[expose]
def r1021_v1024 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1021_v1023 V, r1021_v1021 V])

/-- The facts at pc 1021. -/
@[expose]
def r1021_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1025. -/
@[expose]
def r1021_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2570, r1021_v1024 V)
]

/-- The condition of `r1021`: each piece's outcomes are no fault. -/
@[expose]
def r1021_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 57600 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1021_v1021 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1021_v1022 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1021_v1023 V, r1021_v1021 V] = .ok w) ∧ True

/-! ## `r1026`: pcs 1026–1029 -/

@[expose]
def r1026_v1026 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 57632 [V 2250])
@[expose]
def r1026_v1027 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1026_v1026 V])
@[expose]
def r1026_v1028 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1026_v1027 V])
@[expose]
def r1026_v1029 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1026_v1028 V, r1026_v1026 V])

/-- The facts at pc 1026. -/
@[expose]
def r1026_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1030. -/
@[expose]
def r1026_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2574, r1026_v1029 V)
]

/-- The condition of `r1026`: each piece's outcomes are no fault. -/
@[expose]
def r1026_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 57632 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1026_v1026 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1026_v1027 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1026_v1028 V, r1026_v1026 V] = .ok w) ∧ True

/-! ## `r1031`: pcs 1031–1034 -/

@[expose]
def r1031_v1031 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 61696 [V 2250])
@[expose]
def r1031_v1032 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1031_v1031 V])
@[expose]
def r1031_v1033 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1031_v1032 V])
@[expose]
def r1031_v1034 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1031_v1033 V, r1031_v1031 V])

/-- The facts at pc 1031. -/
@[expose]
def r1031_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1035. -/
@[expose]
def r1031_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2578, r1031_v1034 V)
]

/-- The condition of `r1031`: each piece's outcomes are no fault. -/
@[expose]
def r1031_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 61696 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1031_v1031 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1031_v1032 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1031_v1033 V, r1031_v1031 V] = .ok w) ∧ True

/-! ## `r1036`: pcs 1036–1039 -/

@[expose]
def r1036_v1036 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 61728 [V 2250])
@[expose]
def r1036_v1037 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1036_v1036 V])
@[expose]
def r1036_v1038 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1036_v1037 V])
@[expose]
def r1036_v1039 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1036_v1038 V, r1036_v1036 V])

/-- The facts at pc 1036. -/
@[expose]
def r1036_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1040. -/
@[expose]
def r1036_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2582, r1036_v1039 V)
]

/-- The condition of `r1036`: each piece's outcomes are no fault. -/
@[expose]
def r1036_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 61728 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1036_v1036 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1036_v1037 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1036_v1038 V, r1036_v1036 V] = .ok w) ∧ True

/-! ## `r1041`: pcs 1041–1044 -/

@[expose]
def r1041_v1041 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 57856 [V 2250])
@[expose]
def r1041_v1042 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1041_v1041 V])
@[expose]
def r1041_v1043 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1041_v1042 V])
@[expose]
def r1041_v1044 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1041_v1043 V, r1041_v1041 V])

/-- The facts at pc 1041. -/
@[expose]
def r1041_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1045. -/
@[expose]
def r1041_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2586, r1041_v1044 V)
]

/-- The condition of `r1041`: each piece's outcomes are no fault. -/
@[expose]
def r1041_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 57856 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1041_v1041 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1041_v1042 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1041_v1043 V, r1041_v1041 V] = .ok w) ∧ True

/-! ## `r1046`: pcs 1046–1049 -/

@[expose]
def r1046_v1046 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 57888 [V 2250])
@[expose]
def r1046_v1047 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1046_v1046 V])
@[expose]
def r1046_v1048 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1046_v1047 V])
@[expose]
def r1046_v1049 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1046_v1048 V, r1046_v1046 V])

/-- The facts at pc 1046. -/
@[expose]
def r1046_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1050. -/
@[expose]
def r1046_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2590, r1046_v1049 V)
]

/-- The condition of `r1046`: each piece's outcomes are no fault. -/
@[expose]
def r1046_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 57888 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1046_v1046 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1046_v1047 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1046_v1048 V, r1046_v1046 V] = .ok w) ∧ True

/-! ## `r1051`: pcs 1051–1054 -/

@[expose]
def r1051_v1051 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 61952 [V 2250])
@[expose]
def r1051_v1052 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1051_v1051 V])
@[expose]
def r1051_v1053 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1051_v1052 V])
@[expose]
def r1051_v1054 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1051_v1053 V, r1051_v1051 V])

/-- The facts at pc 1051. -/
@[expose]
def r1051_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1055. -/
@[expose]
def r1051_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2594, r1051_v1054 V)
]

/-- The condition of `r1051`: each piece's outcomes are no fault. -/
@[expose]
def r1051_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 61952 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1051_v1051 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1051_v1052 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1051_v1053 V, r1051_v1051 V] = .ok w) ∧ True

/-! ## `r1056`: pcs 1056–1059 -/

@[expose]
def r1056_v1056 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 61984 [V 2250])
@[expose]
def r1056_v1057 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1056_v1056 V])
@[expose]
def r1056_v1058 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1056_v1057 V])
@[expose]
def r1056_v1059 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1056_v1058 V, r1056_v1056 V])

/-- The facts at pc 1056. -/
@[expose]
def r1056_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1060. -/
@[expose]
def r1056_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2598, r1056_v1059 V)
]

/-- The condition of `r1056`: each piece's outcomes are no fault. -/
@[expose]
def r1056_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 61984 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1056_v1056 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1056_v1057 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1056_v1058 V, r1056_v1056 V] = .ok w) ∧ True

/-! ## `r1061`: pcs 1061–1064 -/

@[expose]
def r1061_v1061 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 58112 [V 2250])
@[expose]
def r1061_v1062 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1061_v1061 V])
@[expose]
def r1061_v1063 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1061_v1062 V])
@[expose]
def r1061_v1064 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1061_v1063 V, r1061_v1061 V])

/-- The facts at pc 1061. -/
@[expose]
def r1061_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1065. -/
@[expose]
def r1061_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2602, r1061_v1064 V)
]

/-- The condition of `r1061`: each piece's outcomes are no fault. -/
@[expose]
def r1061_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 58112 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1061_v1061 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1061_v1062 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1061_v1063 V, r1061_v1061 V] = .ok w) ∧ True

/-! ## `r1066`: pcs 1066–1069 -/

@[expose]
def r1066_v1066 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 58144 [V 2250])
@[expose]
def r1066_v1067 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1066_v1066 V])
@[expose]
def r1066_v1068 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1066_v1067 V])
@[expose]
def r1066_v1069 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1066_v1068 V, r1066_v1066 V])

/-- The facts at pc 1066. -/
@[expose]
def r1066_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1070. -/
@[expose]
def r1066_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2606, r1066_v1069 V)
]

/-- The condition of `r1066`: each piece's outcomes are no fault. -/
@[expose]
def r1066_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 58144 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1066_v1066 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1066_v1067 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1066_v1068 V, r1066_v1066 V] = .ok w) ∧ True

/-! ## `r1071`: pcs 1071–1074 -/

@[expose]
def r1071_v1071 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 62208 [V 2250])
@[expose]
def r1071_v1072 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1071_v1071 V])
@[expose]
def r1071_v1073 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1071_v1072 V])
@[expose]
def r1071_v1074 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1071_v1073 V, r1071_v1071 V])

/-- The facts at pc 1071. -/
@[expose]
def r1071_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1075. -/
@[expose]
def r1071_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2610, r1071_v1074 V)
]

/-- The condition of `r1071`: each piece's outcomes are no fault. -/
@[expose]
def r1071_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 62208 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1071_v1071 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1071_v1072 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1071_v1073 V, r1071_v1071 V] = .ok w) ∧ True

/-! ## `r1076`: pcs 1076–1079 -/

@[expose]
def r1076_v1076 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 62240 [V 2250])
@[expose]
def r1076_v1077 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1076_v1076 V])
@[expose]
def r1076_v1078 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1076_v1077 V])
@[expose]
def r1076_v1079 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1076_v1078 V, r1076_v1076 V])

/-- The facts at pc 1076. -/
@[expose]
def r1076_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1080. -/
@[expose]
def r1076_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2614, r1076_v1079 V)
]

/-- The condition of `r1076`: each piece's outcomes are no fault. -/
@[expose]
def r1076_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 62240 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1076_v1076 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1076_v1077 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1076_v1078 V, r1076_v1076 V] = .ok w) ∧ True

/-! ## `r1081`: pcs 1081–1084 -/

@[expose]
def r1081_v1081 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 65536 [V 2250])
@[expose]
def r1081_v1082 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1081_v1081 V])
@[expose]
def r1081_v1083 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1081_v1082 V])
@[expose]
def r1081_v1084 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1081_v1083 V, r1081_v1081 V])

/-- The facts at pc 1081. -/
@[expose]
def r1081_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1085. -/
@[expose]
def r1081_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2618, r1081_v1084 V)
]

/-- The condition of `r1081`: each piece's outcomes are no fault. -/
@[expose]
def r1081_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 65536 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1081_v1081 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1081_v1082 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1081_v1083 V, r1081_v1081 V] = .ok w) ∧ True


end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
open PTX PTX.Flow

noncomputable section

/-! ## `r1086`: pcs 1086–1089 -/

@[expose]
def r1086_v1086 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 65568 [V 2250])
@[expose]
def r1086_v1087 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1086_v1086 V])
@[expose]
def r1086_v1088 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1086_v1087 V])
@[expose]
def r1086_v1089 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1086_v1088 V, r1086_v1086 V])

/-- The facts at pc 1086. -/
@[expose]
def r1086_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1090. -/
@[expose]
def r1086_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2622, r1086_v1089 V)
]

/-- The condition of `r1086`: each piece's outcomes are no fault. -/
@[expose]
def r1086_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 65568 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1086_v1086 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1086_v1087 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1086_v1088 V, r1086_v1086 V] = .ok w) ∧ True

/-! ## `r1091`: pcs 1091–1094 -/

@[expose]
def r1091_v1091 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 69632 [V 2250])
@[expose]
def r1091_v1092 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1091_v1091 V])
@[expose]
def r1091_v1093 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1091_v1092 V])
@[expose]
def r1091_v1094 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1091_v1093 V, r1091_v1091 V])

/-- The facts at pc 1091. -/
@[expose]
def r1091_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1095. -/
@[expose]
def r1091_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2626, r1091_v1094 V)
]

/-- The condition of `r1091`: each piece's outcomes are no fault. -/
@[expose]
def r1091_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 69632 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1091_v1091 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1091_v1092 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1091_v1093 V, r1091_v1091 V] = .ok w) ∧ True

/-! ## `r1096`: pcs 1096–1099 -/

@[expose]
def r1096_v1096 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 69664 [V 2250])
@[expose]
def r1096_v1097 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1096_v1096 V])
@[expose]
def r1096_v1098 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1096_v1097 V])
@[expose]
def r1096_v1099 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1096_v1098 V, r1096_v1096 V])

/-- The facts at pc 1096. -/
@[expose]
def r1096_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1100. -/
@[expose]
def r1096_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2630, r1096_v1099 V)
]

/-- The condition of `r1096`: each piece's outcomes are no fault. -/
@[expose]
def r1096_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 69664 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1096_v1096 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1096_v1097 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1096_v1098 V, r1096_v1096 V] = .ok w) ∧ True

/-! ## `r1101`: pcs 1101–1104 -/

@[expose]
def r1101_v1101 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 65792 [V 2250])
@[expose]
def r1101_v1102 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1101_v1101 V])
@[expose]
def r1101_v1103 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1101_v1102 V])
@[expose]
def r1101_v1104 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1101_v1103 V, r1101_v1101 V])

/-- The facts at pc 1101. -/
@[expose]
def r1101_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1105. -/
@[expose]
def r1101_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2634, r1101_v1104 V)
]

/-- The condition of `r1101`: each piece's outcomes are no fault. -/
@[expose]
def r1101_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 65792 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1101_v1101 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1101_v1102 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1101_v1103 V, r1101_v1101 V] = .ok w) ∧ True

/-! ## `r1106`: pcs 1106–1109 -/

@[expose]
def r1106_v1106 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 65824 [V 2250])
@[expose]
def r1106_v1107 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1106_v1106 V])
@[expose]
def r1106_v1108 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1106_v1107 V])
@[expose]
def r1106_v1109 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1106_v1108 V, r1106_v1106 V])

/-- The facts at pc 1106. -/
@[expose]
def r1106_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1110. -/
@[expose]
def r1106_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2638, r1106_v1109 V)
]

/-- The condition of `r1106`: each piece's outcomes are no fault. -/
@[expose]
def r1106_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 65824 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1106_v1106 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1106_v1107 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1106_v1108 V, r1106_v1106 V] = .ok w) ∧ True

/-! ## `r1111`: pcs 1111–1114 -/

@[expose]
def r1111_v1111 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 69888 [V 2250])
@[expose]
def r1111_v1112 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1111_v1111 V])
@[expose]
def r1111_v1113 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1111_v1112 V])
@[expose]
def r1111_v1114 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1111_v1113 V, r1111_v1111 V])

/-- The facts at pc 1111. -/
@[expose]
def r1111_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1115. -/
@[expose]
def r1111_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2642, r1111_v1114 V)
]

/-- The condition of `r1111`: each piece's outcomes are no fault. -/
@[expose]
def r1111_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 69888 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1111_v1111 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1111_v1112 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1111_v1113 V, r1111_v1111 V] = .ok w) ∧ True

/-! ## `r1116`: pcs 1116–1119 -/

@[expose]
def r1116_v1116 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 69920 [V 2250])
@[expose]
def r1116_v1117 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1116_v1116 V])
@[expose]
def r1116_v1118 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1116_v1117 V])
@[expose]
def r1116_v1119 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1116_v1118 V, r1116_v1116 V])

/-- The facts at pc 1116. -/
@[expose]
def r1116_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1120. -/
@[expose]
def r1116_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2646, r1116_v1119 V)
]

/-- The condition of `r1116`: each piece's outcomes are no fault. -/
@[expose]
def r1116_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 69920 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1116_v1116 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1116_v1117 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1116_v1118 V, r1116_v1116 V] = .ok w) ∧ True

/-! ## `r1121`: pcs 1121–1124 -/

@[expose]
def r1121_v1121 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 66048 [V 2250])
@[expose]
def r1121_v1122 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1121_v1121 V])
@[expose]
def r1121_v1123 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1121_v1122 V])
@[expose]
def r1121_v1124 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1121_v1123 V, r1121_v1121 V])

/-- The facts at pc 1121. -/
@[expose]
def r1121_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1125. -/
@[expose]
def r1121_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2650, r1121_v1124 V)
]

/-- The condition of `r1121`: each piece's outcomes are no fault. -/
@[expose]
def r1121_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 66048 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1121_v1121 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1121_v1122 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1121_v1123 V, r1121_v1121 V] = .ok w) ∧ True

/-! ## `r1126`: pcs 1126–1129 -/

@[expose]
def r1126_v1126 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 66080 [V 2250])
@[expose]
def r1126_v1127 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1126_v1126 V])
@[expose]
def r1126_v1128 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1126_v1127 V])
@[expose]
def r1126_v1129 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1126_v1128 V, r1126_v1126 V])

/-- The facts at pc 1126. -/
@[expose]
def r1126_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1130. -/
@[expose]
def r1126_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2654, r1126_v1129 V)
]

/-- The condition of `r1126`: each piece's outcomes are no fault. -/
@[expose]
def r1126_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 66080 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1126_v1126 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1126_v1127 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1126_v1128 V, r1126_v1126 V] = .ok w) ∧ True

/-! ## `r1131`: pcs 1131–1134 -/

@[expose]
def r1131_v1131 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 70144 [V 2250])
@[expose]
def r1131_v1132 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1131_v1131 V])
@[expose]
def r1131_v1133 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1131_v1132 V])
@[expose]
def r1131_v1134 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1131_v1133 V, r1131_v1131 V])

/-- The facts at pc 1131. -/
@[expose]
def r1131_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1135. -/
@[expose]
def r1131_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2658, r1131_v1134 V)
]

/-- The condition of `r1131`: each piece's outcomes are no fault. -/
@[expose]
def r1131_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 70144 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1131_v1131 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1131_v1132 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1131_v1133 V, r1131_v1131 V] = .ok w) ∧ True

/-! ## `r1136`: pcs 1136–1139 -/

@[expose]
def r1136_v1136 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 70176 [V 2250])
@[expose]
def r1136_v1137 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1136_v1136 V])
@[expose]
def r1136_v1138 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1136_v1137 V])
@[expose]
def r1136_v1139 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1136_v1138 V, r1136_v1136 V])

/-- The facts at pc 1136. -/
@[expose]
def r1136_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1140. -/
@[expose]
def r1136_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2662, r1136_v1139 V)
]

/-- The condition of `r1136`: each piece's outcomes are no fault. -/
@[expose]
def r1136_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 70176 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1136_v1136 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1136_v1137 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1136_v1138 V, r1136_v1136 V] = .ok w) ∧ True

/-! ## `r1141`: pcs 1141–1144 -/

@[expose]
def r1141_v1141 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 66304 [V 2250])
@[expose]
def r1141_v1142 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1141_v1141 V])
@[expose]
def r1141_v1143 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1141_v1142 V])
@[expose]
def r1141_v1144 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1141_v1143 V, r1141_v1141 V])

/-- The facts at pc 1141. -/
@[expose]
def r1141_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1145. -/
@[expose]
def r1141_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2666, r1141_v1144 V)
]

/-- The condition of `r1141`: each piece's outcomes are no fault. -/
@[expose]
def r1141_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 66304 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1141_v1141 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1141_v1142 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1141_v1143 V, r1141_v1141 V] = .ok w) ∧ True

/-! ## `r1146`: pcs 1146–1149 -/

@[expose]
def r1146_v1146 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 66336 [V 2250])
@[expose]
def r1146_v1147 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1146_v1146 V])
@[expose]
def r1146_v1148 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1146_v1147 V])
@[expose]
def r1146_v1149 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1146_v1148 V, r1146_v1146 V])

/-- The facts at pc 1146. -/
@[expose]
def r1146_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1150. -/
@[expose]
def r1146_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2670, r1146_v1149 V)
]

/-- The condition of `r1146`: each piece's outcomes are no fault. -/
@[expose]
def r1146_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 66336 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1146_v1146 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1146_v1147 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1146_v1148 V, r1146_v1146 V] = .ok w) ∧ True

/-! ## `r1151`: pcs 1151–1154 -/

@[expose]
def r1151_v1151 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 70400 [V 2250])
@[expose]
def r1151_v1152 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1151_v1151 V])
@[expose]
def r1151_v1153 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1151_v1152 V])
@[expose]
def r1151_v1154 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1151_v1153 V, r1151_v1151 V])

/-- The facts at pc 1151. -/
@[expose]
def r1151_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1155. -/
@[expose]
def r1151_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2674, r1151_v1154 V)
]

/-- The condition of `r1151`: each piece's outcomes are no fault. -/
@[expose]
def r1151_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 70400 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1151_v1151 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1151_v1152 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1151_v1153 V, r1151_v1151 V] = .ok w) ∧ True

/-! ## `r1156`: pcs 1156–1159 -/

@[expose]
def r1156_v1156 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 70432 [V 2250])
@[expose]
def r1156_v1157 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1156_v1156 V])
@[expose]
def r1156_v1158 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1156_v1157 V])
@[expose]
def r1156_v1159 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1156_v1158 V, r1156_v1156 V])

/-- The facts at pc 1156. -/
@[expose]
def r1156_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1160. -/
@[expose]
def r1156_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2678, r1156_v1159 V)
]

/-- The condition of `r1156`: each piece's outcomes are no fault. -/
@[expose]
def r1156_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 70432 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1156_v1156 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1156_v1157 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1156_v1158 V, r1156_v1156 V] = .ok w) ∧ True

/-! ## `r1161`: pcs 1161–1164 -/

@[expose]
def r1161_v1161 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 73728 [V 2250])
@[expose]
def r1161_v1162 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1161_v1161 V])
@[expose]
def r1161_v1163 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1161_v1162 V])
@[expose]
def r1161_v1164 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1161_v1163 V, r1161_v1161 V])

/-- The facts at pc 1161. -/
@[expose]
def r1161_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1165. -/
@[expose]
def r1161_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2682, r1161_v1164 V)
]

/-- The condition of `r1161`: each piece's outcomes are no fault. -/
@[expose]
def r1161_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 73728 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1161_v1161 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1161_v1162 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1161_v1163 V, r1161_v1161 V] = .ok w) ∧ True

/-! ## `r1166`: pcs 1166–1169 -/

@[expose]
def r1166_v1166 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 73760 [V 2250])
@[expose]
def r1166_v1167 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1166_v1166 V])
@[expose]
def r1166_v1168 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1166_v1167 V])
@[expose]
def r1166_v1169 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1166_v1168 V, r1166_v1166 V])

/-- The facts at pc 1166. -/
@[expose]
def r1166_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1170. -/
@[expose]
def r1166_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2686, r1166_v1169 V)
]

/-- The condition of `r1166`: each piece's outcomes are no fault. -/
@[expose]
def r1166_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 73760 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1166_v1166 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1166_v1167 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1166_v1168 V, r1166_v1166 V] = .ok w) ∧ True

/-! ## `r1171`: pcs 1171–1174 -/

@[expose]
def r1171_v1171 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 77824 [V 2250])
@[expose]
def r1171_v1172 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1171_v1171 V])
@[expose]
def r1171_v1173 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1171_v1172 V])
@[expose]
def r1171_v1174 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1171_v1173 V, r1171_v1171 V])

/-- The facts at pc 1171. -/
@[expose]
def r1171_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1175. -/
@[expose]
def r1171_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2690, r1171_v1174 V)
]

/-- The condition of `r1171`: each piece's outcomes are no fault. -/
@[expose]
def r1171_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 77824 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1171_v1171 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1171_v1172 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1171_v1173 V, r1171_v1171 V] = .ok w) ∧ True

/-! ## `r1176`: pcs 1176–1179 -/

@[expose]
def r1176_v1176 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 77856 [V 2250])
@[expose]
def r1176_v1177 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1176_v1176 V])
@[expose]
def r1176_v1178 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1176_v1177 V])
@[expose]
def r1176_v1179 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1176_v1178 V, r1176_v1176 V])

/-- The facts at pc 1176. -/
@[expose]
def r1176_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1180. -/
@[expose]
def r1176_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2694, r1176_v1179 V)
]

/-- The condition of `r1176`: each piece's outcomes are no fault. -/
@[expose]
def r1176_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 77856 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1176_v1176 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1176_v1177 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1176_v1178 V, r1176_v1176 V] = .ok w) ∧ True

/-! ## `r1181`: pcs 1181–1184 -/

@[expose]
def r1181_v1181 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 73984 [V 2250])
@[expose]
def r1181_v1182 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1181_v1181 V])
@[expose]
def r1181_v1183 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1181_v1182 V])
@[expose]
def r1181_v1184 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1181_v1183 V, r1181_v1181 V])

/-- The facts at pc 1181. -/
@[expose]
def r1181_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1185. -/
@[expose]
def r1181_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2698, r1181_v1184 V)
]

/-- The condition of `r1181`: each piece's outcomes are no fault. -/
@[expose]
def r1181_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 73984 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1181_v1181 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1181_v1182 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1181_v1183 V, r1181_v1181 V] = .ok w) ∧ True

/-! ## `r1186`: pcs 1186–1189 -/

@[expose]
def r1186_v1186 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 74016 [V 2250])
@[expose]
def r1186_v1187 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1186_v1186 V])
@[expose]
def r1186_v1188 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1186_v1187 V])
@[expose]
def r1186_v1189 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1186_v1188 V, r1186_v1186 V])

/-- The facts at pc 1186. -/
@[expose]
def r1186_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1190. -/
@[expose]
def r1186_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2702, r1186_v1189 V)
]

/-- The condition of `r1186`: each piece's outcomes are no fault. -/
@[expose]
def r1186_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 74016 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1186_v1186 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1186_v1187 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1186_v1188 V, r1186_v1186 V] = .ok w) ∧ True

/-! ## `r1191`: pcs 1191–1194 -/

@[expose]
def r1191_v1191 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 78080 [V 2250])
@[expose]
def r1191_v1192 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1191_v1191 V])
@[expose]
def r1191_v1193 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1191_v1192 V])
@[expose]
def r1191_v1194 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1191_v1193 V, r1191_v1191 V])

/-- The facts at pc 1191. -/
@[expose]
def r1191_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1195. -/
@[expose]
def r1191_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2706, r1191_v1194 V)
]

/-- The condition of `r1191`: each piece's outcomes are no fault. -/
@[expose]
def r1191_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 78080 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1191_v1191 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1191_v1192 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1191_v1193 V, r1191_v1191 V] = .ok w) ∧ True

/-! ## `r1196`: pcs 1196–1199 -/

@[expose]
def r1196_v1196 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 78112 [V 2250])
@[expose]
def r1196_v1197 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1196_v1196 V])
@[expose]
def r1196_v1198 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1196_v1197 V])
@[expose]
def r1196_v1199 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1196_v1198 V, r1196_v1196 V])

/-- The facts at pc 1196. -/
@[expose]
def r1196_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1200. -/
@[expose]
def r1196_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2710, r1196_v1199 V)
]

/-- The condition of `r1196`: each piece's outcomes are no fault. -/
@[expose]
def r1196_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 78112 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1196_v1196 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1196_v1197 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1196_v1198 V, r1196_v1196 V] = .ok w) ∧ True

/-! ## `r1201`: pcs 1201–1204 -/

@[expose]
def r1201_v1201 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 74240 [V 2250])
@[expose]
def r1201_v1202 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1201_v1201 V])
@[expose]
def r1201_v1203 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1201_v1202 V])
@[expose]
def r1201_v1204 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1201_v1203 V, r1201_v1201 V])

/-- The facts at pc 1201. -/
@[expose]
def r1201_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1205. -/
@[expose]
def r1201_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2714, r1201_v1204 V)
]

/-- The condition of `r1201`: each piece's outcomes are no fault. -/
@[expose]
def r1201_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 74240 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1201_v1201 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1201_v1202 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1201_v1203 V, r1201_v1201 V] = .ok w) ∧ True

/-! ## `r1206`: pcs 1206–1209 -/

@[expose]
def r1206_v1206 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 74272 [V 2250])
@[expose]
def r1206_v1207 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1206_v1206 V])
@[expose]
def r1206_v1208 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1206_v1207 V])
@[expose]
def r1206_v1209 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1206_v1208 V, r1206_v1206 V])

/-- The facts at pc 1206. -/
@[expose]
def r1206_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1210. -/
@[expose]
def r1206_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2718, r1206_v1209 V)
]

/-- The condition of `r1206`: each piece's outcomes are no fault. -/
@[expose]
def r1206_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 74272 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1206_v1206 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1206_v1207 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1206_v1208 V, r1206_v1206 V] = .ok w) ∧ True

/-! ## `r1211`: pcs 1211–1214 -/

@[expose]
def r1211_v1211 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 78336 [V 2250])
@[expose]
def r1211_v1212 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1211_v1211 V])
@[expose]
def r1211_v1213 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1211_v1212 V])
@[expose]
def r1211_v1214 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1211_v1213 V, r1211_v1211 V])

/-- The facts at pc 1211. -/
@[expose]
def r1211_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1215. -/
@[expose]
def r1211_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2722, r1211_v1214 V)
]

/-- The condition of `r1211`: each piece's outcomes are no fault. -/
@[expose]
def r1211_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 78336 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1211_v1211 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1211_v1212 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1211_v1213 V, r1211_v1211 V] = .ok w) ∧ True

/-! ## `r1216`: pcs 1216–1219 -/

@[expose]
def r1216_v1216 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 78368 [V 2250])
@[expose]
def r1216_v1217 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1216_v1216 V])
@[expose]
def r1216_v1218 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1216_v1217 V])
@[expose]
def r1216_v1219 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1216_v1218 V, r1216_v1216 V])

/-- The facts at pc 1216. -/
@[expose]
def r1216_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1220. -/
@[expose]
def r1216_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2726, r1216_v1219 V)
]

/-- The condition of `r1216`: each piece's outcomes are no fault. -/
@[expose]
def r1216_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 78368 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1216_v1216 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1216_v1217 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1216_v1218 V, r1216_v1216 V] = .ok w) ∧ True

/-! ## `r1221`: pcs 1221–1224 -/

@[expose]
def r1221_v1221 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 74496 [V 2250])
@[expose]
def r1221_v1222 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1221_v1221 V])
@[expose]
def r1221_v1223 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1221_v1222 V])
@[expose]
def r1221_v1224 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1221_v1223 V, r1221_v1221 V])

/-- The facts at pc 1221. -/
@[expose]
def r1221_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1225. -/
@[expose]
def r1221_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2730, r1221_v1224 V)
]

/-- The condition of `r1221`: each piece's outcomes are no fault. -/
@[expose]
def r1221_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 74496 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1221_v1221 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1221_v1222 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1221_v1223 V, r1221_v1221 V] = .ok w) ∧ True

/-! ## `r1226`: pcs 1226–1229 -/

@[expose]
def r1226_v1226 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 74528 [V 2250])
@[expose]
def r1226_v1227 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1226_v1226 V])
@[expose]
def r1226_v1228 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1226_v1227 V])
@[expose]
def r1226_v1229 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1226_v1228 V, r1226_v1226 V])

/-- The facts at pc 1226. -/
@[expose]
def r1226_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1230. -/
@[expose]
def r1226_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2734, r1226_v1229 V)
]

/-- The condition of `r1226`: each piece's outcomes are no fault. -/
@[expose]
def r1226_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 74528 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1226_v1226 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1226_v1227 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1226_v1228 V, r1226_v1226 V] = .ok w) ∧ True

/-! ## `r1231`: pcs 1231–1234 -/

@[expose]
def r1231_v1231 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 78592 [V 2250])
@[expose]
def r1231_v1232 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1231_v1231 V])
@[expose]
def r1231_v1233 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1231_v1232 V])
@[expose]
def r1231_v1234 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1231_v1233 V, r1231_v1231 V])

/-- The facts at pc 1231. -/
@[expose]
def r1231_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1235. -/
@[expose]
def r1231_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2738, r1231_v1234 V)
]

/-- The condition of `r1231`: each piece's outcomes are no fault. -/
@[expose]
def r1231_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 78592 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1231_v1231 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1231_v1232 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1231_v1233 V, r1231_v1231 V] = .ok w) ∧ True

/-! ## `r1236`: pcs 1236–1239 -/

@[expose]
def r1236_v1236 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 78624 [V 2250])
@[expose]
def r1236_v1237 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1236_v1236 V])
@[expose]
def r1236_v1238 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1236_v1237 V])
@[expose]
def r1236_v1239 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1236_v1238 V, r1236_v1236 V])

/-- The facts at pc 1236. -/
@[expose]
def r1236_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1240. -/
@[expose]
def r1236_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2742, r1236_v1239 V)
]

/-- The condition of `r1236`: each piece's outcomes are no fault. -/
@[expose]
def r1236_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 78624 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1236_v1236 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1236_v1237 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1236_v1238 V, r1236_v1236 V] = .ok w) ∧ True

/-! ## `r1241`: pcs 1241–1244 -/

@[expose]
def r1241_v1241 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 81920 [V 2250])
@[expose]
def r1241_v1242 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1241_v1241 V])
@[expose]
def r1241_v1243 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1241_v1242 V])
@[expose]
def r1241_v1244 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1241_v1243 V, r1241_v1241 V])

/-- The facts at pc 1241. -/
@[expose]
def r1241_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1245. -/
@[expose]
def r1241_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2746, r1241_v1244 V)
]

/-- The condition of `r1241`: each piece's outcomes are no fault. -/
@[expose]
def r1241_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 81920 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1241_v1241 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1241_v1242 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1241_v1243 V, r1241_v1241 V] = .ok w) ∧ True


end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

end
end
