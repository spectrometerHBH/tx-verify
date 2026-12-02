-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Thread.Local
public import Mathlib.Data.Int.ModEq

/-! # Signed wide products for address calculations -/

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue
open PTX

/-- The sign extension of a 32-bit word to 64 bits, as a natural number. -/
@[expose] def sx (n : Nat) : Nat := n % 2^32 + n % 2^32 / 2^31 * (2^64 - 2^32)

theorem toSigned32_ofNat (a : Nat) :
    toSigned 32 (truncBits 32 (BitVec.ofNat 64 a)) =
      if a % 2 ^ 32 < 2 ^ 31 then ((a % 2 ^ 32 : Nat) : Int)
      else ((a % 2 ^ 32 : Nat) : Int) - 2 ^ 32 := by
  simp only [toSigned, truncBits, BitVec.toNat_ofNat]
  have h1 : a % 2 ^ 64 % 2 ^ 32 = a % 2 ^ 32 := Nat.mod_mod_of_dvd a (by decide)
  have h2 : a % 2 ^ 32 % 2 ^ 64 = a % 2 ^ 32 := Nat.mod_eq_of_lt (by
    have := Nat.mod_lt a (show 0 < 2 ^ 32 by decide); omega)
  have h3 : a % 2 ^ 32 % 2 ^ 32 = a % 2 ^ 32 := Nat.mod_mod _ _
  simp only [h1, h2, h3]

theorem toSigned64_ofNat (c : Nat) :
    toSigned 64 (truncBits 64 (BitVec.ofNat 64 c)) =
      if c % 2 ^ 64 < 2 ^ 63 then ((c % 2 ^ 64 : Nat) : Int)
      else ((c % 2 ^ 64 : Nat) : Int) - 2 ^ 64 := by
  simp only [toSigned, truncBits, BitVec.toNat_ofNat]
  have h1 : c % 2 ^ 64 % 2 ^ 64 = c % 2 ^ 64 := Nat.mod_mod _ _
  simp only [h1]

theorem madwide_s32 (a b c : Nat) :
    intBits 64 (intOf IType.s 32 (truncBits 32 (BitVec.ofNat 64 a)) *
      intOf IType.s 32 (truncBits 32 (BitVec.ofNat 64 b)) +
      intOf IType.s 64 (truncBits 64 (BitVec.ofNat 64 c))) =
      BitVec.ofNat 64 ((sx a * sx b + c) % 2 ^ 64) := by
  simp only [intBits, intOf, ite_true]
  rw [toSigned32_ofNat, toSigned32_ofNat, toSigned64_ofNat]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  have ha : ((sx a : Nat) : Int) % 2 ^ 64 =
      (if a % 2 ^ 32 < 2 ^ 31 then ((a % 2 ^ 32 : Nat) : Int)
        else ((a % 2 ^ 32 : Nat) : Int) - 2 ^ 32) % 2 ^ 64 := by
    unfold sx
    split_ifs <;> push_cast <;> omega
  have hb : ((sx b : Nat) : Int) % 2 ^ 64 =
      (if b % 2 ^ 32 < 2 ^ 31 then ((b % 2 ^ 32 : Nat) : Int)
        else ((b % 2 ^ 32 : Nat) : Int) - 2 ^ 32) % 2 ^ 64 := by
    unfold sx
    split_ifs <;> push_cast <;> omega
  have hc : (c : Int) % 2 ^ 64 =
      (if c % 2 ^ 64 < 2 ^ 63 then ((c % 2 ^ 64 : Nat) : Int)
        else ((c % 2 ^ 64 : Nat) : Int) - 2 ^ 64) % 2 ^ 64 := by
    split_ifs <;> omega
  generalize (if a % 2 ^ 32 < 2 ^ 31 then ((a % 2 ^ 32 : Nat) : Int)
      else ((a % 2 ^ 32 : Nat) : Int) - 2 ^ 32) = sa at *
  generalize (if b % 2 ^ 32 < 2 ^ 31 then ((b % 2 ^ 32 : Nat) : Int)
      else ((b % 2 ^ 32 : Nat) : Int) - 2 ^ 32) = sb at *
  generalize (if c % 2 ^ 64 < 2 ^ 63 then ((c % 2 ^ 64 : Nat) : Int)
      else ((c % 2 ^ 64 : Nat) : Int) - 2 ^ 64) = sc at *
  have h : Int.ModEq (2 ^ 64) (sa * sb + sc) ((sx a : Int) * (sx b : Int) + (c : Int)) :=
    Int.ModEq.add (Int.ModEq.mul ha.symm hb.symm) hc.symm
  have h' : (sa * sb + sc) % ((2 ^ 64 : Nat) : Int) =
      (((sx a * sx b + c) % 2 ^ 64 : Nat) : Int) := by
    push_cast
    exact h
  rw [h', Int.toNat_natCast]
  simp

set_option linter.unusedSimpArgs false in
theorem mulwide_s32 (a b : Nat) :
    truncBits 64 (BitVec.ofInt 64 (toSigned 32 (truncBits 32 (BitVec.ofNat 64 a)) *
      toSigned 32 (truncBits 32 (BitVec.ofNat 64 b)))) =
      BitVec.ofNat 64 ((sx a * sx b) % 2 ^ 64) := by
  have h := madwide_s32 a b 0
  have z : intOf IType.s 64 (truncBits 64 (BitVec.ofNat 64 0)) = 0 := by
    simp [intOf, toSigned, truncBits]
  rw [z] at h
  simpa [intBits, intOf] using h

end PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue
