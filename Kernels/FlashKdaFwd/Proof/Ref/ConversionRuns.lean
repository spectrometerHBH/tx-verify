-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.Thread_DataLib

/-! # Conversion scalar run conditions and values -/

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
open PTX PTX.Flow

noncomputable section

/-! ## `r427`: pcs 427–427 -/

@[expose]
def r427_v427 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Rules.narrowV (V 539))

/-- The facts at pc 427. -/
@[expose]
def r427_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (539, V 539)
]

/-- The facts at pc 428. -/
@[expose]
def r427_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (96, r427_v427 V)
]

/-- The conversion at PC 427 succeeds. -/
@[expose]
def r427_cond (V : Nat → Value) : Prop :=
  (∃ v, Rules.narrowV (V 539) = .ok v) ∧ True

/-! ## `r444`: pcs 444–444 -/

@[expose]
def r444_v444 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Rules.narrowV (V 540))

/-- The facts at pc 444. -/
@[expose]
def r444_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (540, V 540)
]

/-- The facts at pc 445. -/
@[expose]
def r444_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (97, r444_v444 V)
]

/-- The conversion at PC 444 succeeds. -/
@[expose]
def r444_cond (V : Nat → Value) : Prop :=
  (∃ v, Rules.narrowV (V 540) = .ok v) ∧ True

/-! ## `r474`: pcs 474–474 -/

@[expose]
def r474_v474 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Rules.narrowV (V 564))

/-- The facts at pc 474. -/
@[expose]
def r474_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (564, V 564)
]

/-- The facts at pc 475. -/
@[expose]
def r474_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (98, r474_v474 V)
]

/-- The conversion at PC 474 succeeds. -/
@[expose]
def r474_cond (V : Nat → Value) : Prop :=
  (∃ v, Rules.narrowV (V 564) = .ok v) ∧ True

/-! ## `r491`: pcs 491–491 -/

@[expose]
def r491_v491 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Rules.narrowV (V 565))

/-- The facts at pc 491. -/
@[expose]
def r491_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (565, V 565)
]

/-- The facts at pc 492. -/
@[expose]
def r491_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (99, r491_v491 V)
]

/-- The conversion at PC 491 succeeds. -/
@[expose]
def r491_cond (V : Nat → Value) : Prop :=
  (∃ v, Rules.narrowV (V 565) = .ok v) ∧ True

/-! ## `r514`: pcs 514–514 -/

@[expose]
def r514_v514 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Rules.narrowV (V 566))

/-- The facts at pc 514. -/
@[expose]
def r514_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (566, V 566)
]

/-- The facts at pc 515. -/
@[expose]
def r514_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (100, r514_v514 V)
]

/-- The conversion at PC 514 succeeds. -/
@[expose]
def r514_cond (V : Nat → Value) : Prop :=
  (∃ v, Rules.narrowV (V 566) = .ok v) ∧ True

/-! ## `r531`: pcs 531–531 -/

@[expose]
def r531_v531 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Rules.narrowV (V 567))

/-- The facts at pc 531. -/
@[expose]
def r531_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (567, V 567)
]

/-- The facts at pc 532. -/
@[expose]
def r531_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (101, r531_v531 V)
]

/-- The conversion at PC 531 succeeds. -/
@[expose]
def r531_cond (V : Nat → Value) : Prop :=
  (∃ v, Rules.narrowV (V 567) = .ok v) ∧ True


end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

end
end
