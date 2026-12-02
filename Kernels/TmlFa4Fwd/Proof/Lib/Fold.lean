-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Tactics.KernelRfl

public section

/-! # The softmax rounds' code folds (`Lib/Fold.lean`, Flow-free)

The code's reduction trees of a softmax round, as terms mirroring the code (so a walk's values
close by `rfl`):

* `foldB x0 e`: the `max.f32` tree of a bias round (pcs 5536 to 5665) over the row maximum
  before the round `x0` and the readings `e` of the round's 128 products (a real, or `-∞` for a
  masked bias half), with four accumulators (a three-operand `max` is the maximum of the first
  two, then the third).
* `foldPT mr x` / `foldPF x`: the `max.f32` tree of a plain round (pcs 6748 to 6876) over the
  round's 128 scores `x`, from the finite maximum `mr` or from `-∞`.
* `rowSumT x0 w`: a plain round's row sum as the code adds it (pcs 7466 to 7598).

and their basic facts: `le_foldB`, `foldB_lt_top`, `foldB_real`, `foldB_coe`, `foldB_bot_coe`,
`foldB_eq_bot` (a fold at `-∞` masks every reading), `le_foldPT`, `rowSumT_eq` (the row sum is the
seed plus the 128 weights). Merged from the old `Softmax/BiasFold.lean` and
`Softmax/PlainFold.lean`; the definitions keep their names and namespace. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax

noncomputable section

/-- The code's tree of the bias round's maximum. -/
@[expose] def foldB (x0 : EReal) (e : Nat → EReal) : EReal :=
  let m5537 := max (max (x0) (e 0)) (e 1)
  let m5539 := max (e 2) (e 3)
  let m5541 := max (e 4) (e 5)
  let m5543 := max (e 6) (e 7)
  let m5545 := max (max (m5537) (e 8)) (e 9)
  let m5547 := max (max (m5539) (e 10)) (e 11)
  let m5549 := max (max (m5541) (e 12)) (e 13)
  let m5551 := max (max (m5543) (e 14)) (e 15)
  let m5553 := max (max (m5545) (e 16)) (e 17)
  let m5555 := max (max (m5547) (e 18)) (e 19)
  let m5557 := max (max (m5549) (e 20)) (e 21)
  let m5559 := max (max (m5551) (e 22)) (e 23)
  let m5561 := max (max (m5553) (e 24)) (e 25)
  let m5563 := max (max (m5555) (e 26)) (e 27)
  let m5565 := max (max (m5557) (e 28)) (e 29)
  let m5567 := max (max (m5559) (e 30)) (e 31)
  let m5569 := max (max (m5561) (e 32)) (e 33)
  let m5571 := max (max (m5563) (e 34)) (e 35)
  let m5573 := max (max (m5565) (e 36)) (e 37)
  let m5575 := max (max (m5567) (e 38)) (e 39)
  let m5577 := max (max (m5569) (e 40)) (e 41)
  let m5579 := max (max (m5571) (e 42)) (e 43)
  let m5581 := max (max (m5573) (e 44)) (e 45)
  let m5583 := max (max (m5575) (e 46)) (e 47)
  let m5585 := max (max (m5577) (e 48)) (e 49)
  let m5587 := max (max (m5579) (e 50)) (e 51)
  let m5589 := max (max (m5581) (e 52)) (e 53)
  let m5591 := max (max (m5583) (e 54)) (e 55)
  let m5593 := max (max (m5585) (e 56)) (e 57)
  let m5595 := max (max (m5587) (e 58)) (e 59)
  let m5597 := max (max (m5589) (e 60)) (e 61)
  let m5599 := max (max (m5591) (e 62)) (e 63)
  let m5601 := max (max (m5593) (e 64)) (e 65)
  let m5603 := max (max (m5595) (e 66)) (e 67)
  let m5605 := max (max (m5597) (e 68)) (e 69)
  let m5607 := max (max (m5599) (e 70)) (e 71)
  let m5609 := max (max (m5601) (e 72)) (e 73)
  let m5611 := max (max (m5603) (e 74)) (e 75)
  let m5613 := max (max (m5605) (e 76)) (e 77)
  let m5615 := max (max (m5607) (e 78)) (e 79)
  let m5617 := max (max (m5609) (e 80)) (e 81)
  let m5619 := max (max (m5611) (e 82)) (e 83)
  let m5621 := max (max (m5613) (e 84)) (e 85)
  let m5623 := max (max (m5615) (e 86)) (e 87)
  let m5625 := max (max (m5617) (e 88)) (e 89)
  let m5627 := max (max (m5619) (e 90)) (e 91)
  let m5629 := max (max (m5621) (e 92)) (e 93)
  let m5631 := max (max (m5623) (e 94)) (e 95)
  let m5633 := max (max (m5625) (e 96)) (e 97)
  let m5635 := max (max (m5627) (e 98)) (e 99)
  let m5637 := max (max (m5629) (e 100)) (e 101)
  let m5639 := max (max (m5631) (e 102)) (e 103)
  let m5641 := max (max (m5633) (e 104)) (e 105)
  let m5643 := max (max (m5635) (e 106)) (e 107)
  let m5645 := max (max (m5637) (e 108)) (e 109)
  let m5647 := max (max (m5639) (e 110)) (e 111)
  let m5649 := max (max (m5641) (e 112)) (e 113)
  let m5651 := max (max (m5643) (e 114)) (e 115)
  let m5653 := max (max (m5645) (e 116)) (e 117)
  let m5655 := max (max (m5647) (e 118)) (e 119)
  let m5657 := max (max (m5649) (e 120)) (e 121)
  let m5659 := max (max (m5651) (e 122)) (e 123)
  let m5661 := max (max (m5653) (e 124)) (e 125)
  let m5663 := max (max (m5655) (e 126)) (e 127)
  let m5664 := max (m5657) (m5659)
  let m5665 := max (max (m5664) (m5661)) (m5663)
  m5665

/-- The fold from the finite maximum `mr`. -/
@[expose] def foldPT (mr : ℝ) (x : Nat → ℝ) : ℝ :=
  let a5318 := max (max mr (x 0)) (x 1)
  let a5321 := max (x 2) (x 3)
  let a5324 := max (x 4) (x 5)
  let a5327 := max (x 6) (x 7)
  let a5330 := max (max a5318 (x 8)) (x 9)
  let a5333 := max (max a5321 (x 10)) (x 11)
  let a5336 := max (max a5324 (x 12)) (x 13)
  let a5339 := max (max a5327 (x 14)) (x 15)
  let a5342 := max (max a5330 (x 16)) (x 17)
  let a5345 := max (max a5333 (x 18)) (x 19)
  let a5348 := max (max a5336 (x 20)) (x 21)
  let a5351 := max (max a5339 (x 22)) (x 23)
  let a5354 := max (max a5342 (x 24)) (x 25)
  let a5357 := max (max a5345 (x 26)) (x 27)
  let a5360 := max (max a5348 (x 28)) (x 29)
  let a5363 := max (max a5351 (x 30)) (x 31)
  let a5366 := max (max a5354 (x 32)) (x 33)
  let a5369 := max (max a5357 (x 34)) (x 35)
  let a5372 := max (max a5360 (x 36)) (x 37)
  let a5375 := max (max a5363 (x 38)) (x 39)
  let a5378 := max (max a5366 (x 40)) (x 41)
  let a5381 := max (max a5369 (x 42)) (x 43)
  let a5384 := max (max a5372 (x 44)) (x 45)
  let a5387 := max (max a5375 (x 46)) (x 47)
  let a5390 := max (max a5378 (x 48)) (x 49)
  let a5393 := max (max a5381 (x 50)) (x 51)
  let a5396 := max (max a5384 (x 52)) (x 53)
  let a5399 := max (max a5387 (x 54)) (x 55)
  let a5402 := max (max a5390 (x 56)) (x 57)
  let a5405 := max (max a5393 (x 58)) (x 59)
  let a5408 := max (max a5396 (x 60)) (x 61)
  let a5411 := max (max a5399 (x 62)) (x 63)
  let a5414 := max (max a5402 (x 64)) (x 65)
  let a5417 := max (max a5405 (x 66)) (x 67)
  let a5420 := max (max a5408 (x 68)) (x 69)
  let a5423 := max (max a5411 (x 70)) (x 71)
  let a5426 := max (max a5414 (x 72)) (x 73)
  let a5429 := max (max a5417 (x 74)) (x 75)
  let a5432 := max (max a5420 (x 76)) (x 77)
  let a5435 := max (max a5423 (x 78)) (x 79)
  let a5438 := max (max a5426 (x 80)) (x 81)
  let a5441 := max (max a5429 (x 82)) (x 83)
  let a5444 := max (max a5432 (x 84)) (x 85)
  let a5447 := max (max a5435 (x 86)) (x 87)
  let a5450 := max (max a5438 (x 88)) (x 89)
  let a5453 := max (max a5441 (x 90)) (x 91)
  let a5456 := max (max a5444 (x 92)) (x 93)
  let a5459 := max (max a5447 (x 94)) (x 95)
  let a5462 := max (max a5450 (x 96)) (x 97)
  let a5465 := max (max a5453 (x 98)) (x 99)
  let a5468 := max (max a5456 (x 100)) (x 101)
  let a5471 := max (max a5459 (x 102)) (x 103)
  let a5474 := max (max a5462 (x 104)) (x 105)
  let a5477 := max (max a5465 (x 106)) (x 107)
  let a5480 := max (max a5468 (x 108)) (x 109)
  let a5483 := max (max a5471 (x 110)) (x 111)
  let a5486 := max (max a5474 (x 112)) (x 113)
  let a5489 := max (max a5477 (x 114)) (x 115)
  let a5492 := max (max a5480 (x 116)) (x 117)
  let a5495 := max (max a5483 (x 118)) (x 119)
  let a5498 := max (max a5486 (x 120)) (x 121)
  let a5501 := max (max a5489 (x 122)) (x 123)
  let a5504 := max (max a5492 (x 124)) (x 125)
  let a5507 := max (max a5495 (x 126)) (x 127)
  let a5508 := max a5498 a5501
  let a5509 := max (max a5508 a5504) a5507
  a5509

/-- The fold from `-∞`. -/
@[expose] def foldPF (x : Nat → ℝ) : ℝ :=
  let a5318 := max (x 0) (x 1)
  let a5321 := max (x 2) (x 3)
  let a5324 := max (x 4) (x 5)
  let a5327 := max (x 6) (x 7)
  let a5330 := max (max a5318 (x 8)) (x 9)
  let a5333 := max (max a5321 (x 10)) (x 11)
  let a5336 := max (max a5324 (x 12)) (x 13)
  let a5339 := max (max a5327 (x 14)) (x 15)
  let a5342 := max (max a5330 (x 16)) (x 17)
  let a5345 := max (max a5333 (x 18)) (x 19)
  let a5348 := max (max a5336 (x 20)) (x 21)
  let a5351 := max (max a5339 (x 22)) (x 23)
  let a5354 := max (max a5342 (x 24)) (x 25)
  let a5357 := max (max a5345 (x 26)) (x 27)
  let a5360 := max (max a5348 (x 28)) (x 29)
  let a5363 := max (max a5351 (x 30)) (x 31)
  let a5366 := max (max a5354 (x 32)) (x 33)
  let a5369 := max (max a5357 (x 34)) (x 35)
  let a5372 := max (max a5360 (x 36)) (x 37)
  let a5375 := max (max a5363 (x 38)) (x 39)
  let a5378 := max (max a5366 (x 40)) (x 41)
  let a5381 := max (max a5369 (x 42)) (x 43)
  let a5384 := max (max a5372 (x 44)) (x 45)
  let a5387 := max (max a5375 (x 46)) (x 47)
  let a5390 := max (max a5378 (x 48)) (x 49)
  let a5393 := max (max a5381 (x 50)) (x 51)
  let a5396 := max (max a5384 (x 52)) (x 53)
  let a5399 := max (max a5387 (x 54)) (x 55)
  let a5402 := max (max a5390 (x 56)) (x 57)
  let a5405 := max (max a5393 (x 58)) (x 59)
  let a5408 := max (max a5396 (x 60)) (x 61)
  let a5411 := max (max a5399 (x 62)) (x 63)
  let a5414 := max (max a5402 (x 64)) (x 65)
  let a5417 := max (max a5405 (x 66)) (x 67)
  let a5420 := max (max a5408 (x 68)) (x 69)
  let a5423 := max (max a5411 (x 70)) (x 71)
  let a5426 := max (max a5414 (x 72)) (x 73)
  let a5429 := max (max a5417 (x 74)) (x 75)
  let a5432 := max (max a5420 (x 76)) (x 77)
  let a5435 := max (max a5423 (x 78)) (x 79)
  let a5438 := max (max a5426 (x 80)) (x 81)
  let a5441 := max (max a5429 (x 82)) (x 83)
  let a5444 := max (max a5432 (x 84)) (x 85)
  let a5447 := max (max a5435 (x 86)) (x 87)
  let a5450 := max (max a5438 (x 88)) (x 89)
  let a5453 := max (max a5441 (x 90)) (x 91)
  let a5456 := max (max a5444 (x 92)) (x 93)
  let a5459 := max (max a5447 (x 94)) (x 95)
  let a5462 := max (max a5450 (x 96)) (x 97)
  let a5465 := max (max a5453 (x 98)) (x 99)
  let a5468 := max (max a5456 (x 100)) (x 101)
  let a5471 := max (max a5459 (x 102)) (x 103)
  let a5474 := max (max a5462 (x 104)) (x 105)
  let a5477 := max (max a5465 (x 106)) (x 107)
  let a5480 := max (max a5468 (x 108)) (x 109)
  let a5483 := max (max a5471 (x 110)) (x 111)
  let a5486 := max (max a5474 (x 112)) (x 113)
  let a5489 := max (max a5477 (x 114)) (x 115)
  let a5492 := max (max a5480 (x 116)) (x 117)
  let a5495 := max (max a5483 (x 118)) (x 119)
  let a5498 := max (max a5486 (x 120)) (x 121)
  let a5501 := max (max a5489 (x 122)) (x 123)
  let a5504 := max (max a5492 (x 124)) (x 125)
  let a5507 := max (max a5495 (x 126)) (x 127)
  let a5508 := max a5498 a5501
  let a5509 := max (max a5508 a5504) a5507
  a5509
/-- A plain round's row sum as the code adds it (pcs 7466 to 7598): two lanes, the first from
`x0` (the rescaled sum before the round), the second from 0, each with four accumulators over
the 128 weights `w` in the reduction's order, then the two lanes. -/
@[expose] def rowSumT (x0 : ℝ) (w : Nat → ℝ) : ℝ :=
  x0 + (w 0) + (w 8) + (w 16) + (w 24) + (w 32) + (w 40) + (w 48) + (w 56) + (w 64) + (w 72) +
    (w 80) + (w 88) + (w 96) + (w 104) + (w 112) + (w 120) + (w 2 + (w 10) + (w 18) + (w 26) +
    (w 34) + (w 42) + (w 50) + (w 58) + (w 66) + (w 74) + (w 82) + (w 90) + (w 98) + (w 106) +
    (w 114) + (w 122)) + (w 4 + (w 12) + (w 20) + (w 28) + (w 36) + (w 44) + (w 52) + (w 60) +
    (w 68) + (w 76) + (w 84) + (w 92) + (w 100) + (w 108) + (w 116) + (w 124) + (w 6 + (w 14) +
    (w 22) + (w 30) + (w 38) + (w 46) + (w 54) + (w 62) + (w 70) + (w 78) + (w 86) + (w 94) + (w
    102) + (w 110) + (w 118) + (w 126))) + (0 + (w 1) + (w 9) + (w 17) + (w 25) + (w 33) + (w
    41) + (w 49) + (w 57) + (w 65) + (w 73) + (w 81) + (w 89) + (w 97) + (w 105) + (w 113) + (w
    121) + (w 3 + (w 11) + (w 19) + (w 27) + (w 35) + (w 43) + (w 51) + (w 59) + (w 67) + (w 75)
    + (w 83) + (w 91) + (w 99) + (w 107) + (w 115) + (w 123)) + (w 5 + (w 13) + (w 21) + (w 29)
    + (w 37) + (w 45) + (w 53) + (w 61) + (w 69) + (w 77) + (w 85) + (w 93) + (w 101) + (w 109)
    + (w 117) + (w 125) + (w 7 + (w 15) + (w 23) + (w 31) + (w 39) + (w 47) + (w 55) + (w 63) +
    (w 71) + (w 79) + (w 87) + (w 95) + (w 103) + (w 111) + (w 119) + (w 127))))

/-! ### Facts -/

/-- A maximum of two numbers as extended reals is the maximum of the numbers. -/
theorem ereal_coe_max (x y : ℝ) : max (x : EReal) (y : EReal) = ((max x y : ℝ) : EReal) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe h)]

theorem le_foldB (x0 : EReal) (e : Nat → EReal) : x0 ≤ foldB x0 e := by
  simp only [foldB, le_max_iff, le_refl, true_or]

theorem foldB_lt_top {x0 : EReal} {e : Nat → EReal} (h0 : x0 < ⊤) (he : ∀ n, e n < ⊤) :
    foldB x0 e < ⊤ := by
  simp only [foldB, max_lt_iff, h0, he, and_self]

/-- From a finite maximum before the round, the bias fold is a real number. -/
theorem foldB_real {x0 : ℝ} {e : Nat → EReal} (he : ∀ n, e n < ⊤) :
    foldB (x0 : EReal) e = (((foldB (x0 : EReal) e).toReal : ℝ) : EReal) :=
  (EReal.coe_toReal (foldB_lt_top (EReal.coe_lt_top _) he).ne
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_foldB _ e))).symm

/-- The bias fold over real readings from a finite maximum is the plain fold. -/
theorem foldB_coe (mr : ℝ) (x : Nat → ℝ) :
    foldB (mr : EReal) (fun i => (x i : EReal)) = ((foldPT mr x : ℝ) : EReal) := by
  simp only [foldB, foldPT, ereal_coe_max]

/-- The bias fold over real readings from `-∞` is the plain fold from `-∞`. -/
theorem foldB_bot_coe (x : Nat → ℝ) :
    foldB ⊥ (fun i => (x i : EReal)) = ((foldPF x : ℝ) : EReal) := by
  simp only [foldB, foldPF, ereal_coe_max, max_eq_right (bot_le : (⊥ : EReal) ≤ _)]

theorem le_foldPT (mr : ℝ) (x : Nat → ℝ) : mr ≤ foldPT mr x := by
  simp only [foldPT, le_max_iff, le_refl, true_or]

/-- The four accumulators of the bias tree, stripe by stripe. -/
private def maxima (seed : EReal) (w : Nat → EReal) (a : Nat) : Nat → EReal
  | 0 =>
    let x := w (2*a)
    let initial := if a = 0 then max seed x else x
    max initial (w (2*a+1))
  | n+1 => max (max (maxima seed w a n) (w (8*(n+1)+2*a))) (w (8*(n+1)+2*a+1))

private def tree (seed : EReal) (w : Nat → EReal) :=
  let m a := maxima seed w a 15
  max (max (max (m 0) (m 1)) (m 2)) (m 3)

private theorem foldB_tree (seed : EReal) (e : Nat → EReal) : foldB seed e = tree seed e := by
  kernel_rfl

private theorem masked_stripe (seed : EReal) (w : Nat → EReal) (a n : Nat)
    (h : maxima seed w a n = ⊥) (u : Nat) (hu : u ≤ n) :
    w (8*u+2*a) = ⊥ ∧ w (8*u+2*a+1) = ⊥ := by
  induction n with
  | zero =>
    have eu : u = 0 := by omega
    subst u
    simp only [maxima, max_eq_bot] at h
    simp only [Nat.mul_zero, Nat.zero_add]
    refine ⟨?_, h.2⟩
    by_cases ha : a = 0 <;> simp_all
  | succ n ih =>
    simp only [maxima, max_eq_bot] at h
    rcases Nat.eq_or_lt_of_le hu with rfl | hlt
    · exact ⟨h.1.2, h.2⟩
    · exact ih h.1.1 (by omega)

/-- A bias fold at `-∞` masks every one of the 128 readings. -/
theorem foldB_eq_bot {seed : EReal} {e : Nat → EReal} (h : foldB seed e = ⊥) {i : Nat}
    (hi : i < 128) : e i = ⊥ := by
  rw [foldB_tree] at h
  simp only [tree, max_eq_bot] at h
  have ha : i%8/2 < 4 := by omega
  have hs : maxima seed e (i%8/2) 15 = ⊥ := by
    generalize i%8/2 = a at ha ⊢
    interval_cases a <;> first | exact h.1.1.1 | exact h.1.1.2 | exact h.1.2 | exact h.2
  have t := masked_stripe seed e (i%8/2) 15 hs (i/8) (by omega)
  by_cases he : i%2 = 0
  · exact (show 8*(i/8)+2*(i%8/2) = i by omega) ▸ t.1
  · exact (show 8*(i/8)+2*(i%8/2)+1 = i by omega) ▸ t.2

/-- A bias fold at `-∞` had `-∞` before the round. -/
theorem foldB_eq_bot_seed {seed : EReal} {e : Nat → EReal} (h : foldB seed e = ⊥) :
    seed = ⊥ :=
  le_bot_iff.mp (h ▸ le_foldB seed e)

/-- The code's two-lane reduction adds its seed and each of the 128 columns exactly once. -/
theorem rowSumT_eq (seed : ℝ) (w : Nat → ℝ) :
    rowSumT seed w = seed + ∑ k ∈ Finset.range 128, w k := by
  have sumList (n : Nat) : ∑ k ∈ Finset.range n, w k = ((List.range n).map w).sum := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ]; simp
  rw [sumList]
  unfold rowSumT
  conv_rhs => dsimp only [List.range, List.range.loop, List.map, List.sum_cons, List.sum_nil]
  abel

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax
