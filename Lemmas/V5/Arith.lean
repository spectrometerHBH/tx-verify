-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Thread.Local
public import Lemmas.Arith.FastDivmod
public import Lemmas.V5.Core.Exec

@[expose] public section

/-! # Canonical `@[pcc_arith]` word arithmetic

One shared normal form for the integer words that symbolic execution of PTX produces, replacing
the per-kernel copies of `trunc32_ofNat_lt`, `trunc64_idem`, `add_b32_lt`, `sregValue` and
`compare` lemmas. The normal form of a word is `BitVec.ofNat 64 n` with `n : Nat`:

* `truncBits w` of `BitVec.ofNat` / `BitVec.ofInt` becomes `BitVec.ofNat 64 (n % 2 ^ w)`, and
  `n % m` drops when `n < m` (side condition for the discharger, e.g. `simp (disch := omega)`);
* `+`, `*`, `<<<` are unconditional; `-`, `>>>`, `&&&`, `|||`, `^^^` need `< 2 ^ 64` operands;
* `PTX.compare` becomes `decide` of a `Nat` (unsigned, `.b`) or `Int` (signed) relation;
* `offsetPointer` on a shared / local / const pointer becomes the moved `.ptr`;
* `sregValue` in a one-dimensional (clustered) launch becomes the linear-index formula;
* `Value.bits` / word equality reduces to `Nat` equality below `2 ^ 64`.

Use as `simp (disch := omega) only [pcc_arith]` or `simp [pcc_arith, hOneDim]`. -/

namespace PTX.V5.Arith
open PTX

/-! ## 0. Logic glue -/

attribute [pcc_arith] eq_self_iff_true true_and and_true

/-! ## 1. `BitVec.ofNat` / `BitVec.ofInt` basics -/

@[pcc_arith] theorem toNat_ofNat_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

@[pcc_arith] theorem mod_of_lt {n m : Nat} (h : n < m) : n % m = n := Nat.mod_eq_of_lt h

/-- A mask keeps a word below the mask's bound (`x &&& 255 < 2 ^ 32`). -/
@[pcc_arith] theorem and_mod_of_lt {a b m : Nat} (h : b < m) : (a &&& b) % m = a &&& b :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right h)

/-- An `Int` literal immediate is the `Nat` word (`.imm 128` reads as `BitVec.ofInt 64 128`). -/
@[pcc_arith] theorem ofInt_ofNat (n : Nat) :
    BitVec.ofInt 64 (no_index (OfNat.ofNat n : Int)) = BitVec.ofNat 64 (OfNat.ofNat n) := rfl

@[pcc_arith] theorem toNat_natCast_add (a b : Nat) : ((a : Int) + (b : Int)).toNat = a + b := by
  omega

@[pcc_arith] theorem toNat_natCast_add_ofNat (a n : Nat) :
    ((a : Int) + (no_index (OfNat.ofNat n : Int))).toNat = a + OfNat.ofNat n := by
  show ((a : Int) + (n : Int)).toNat = a + n
  omega

attribute [pcc_arith] BitVec.ofInt_natCast BitVec.ofNat_add_ofNat BitVec.ofNat_mul_ofNat
  Value.bits.injEq Value.ptr.injEq

theorem ofNat_eq_ofNat_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
    exact h'
  · rintro rfl; rfl

/-- Word equality below `2 ^ 64` is `Nat` equality. -/
@[pcc_arith] theorem ofNat_eq_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a = BitVec.ofNat 64 b) = (a = b) := propext (ofNat_eq_ofNat_iff ha hb)

/-! ## 2. `truncBits` -/

@[pcc_arith] theorem truncBits_toNat (w : Nat) (x : BitVec 64) :
    (truncBits w x).toNat = x.toNat % 2 ^ w := by
  have : x.toNat % 2 ^ w < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt
  simp only [truncBits, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt this

theorem truncBits_lt (w : Nat) (x : BitVec 64) : (truncBits w x).toNat < 2 ^ w := by
  rw [truncBits_toNat]; exact Nat.mod_lt _ (Nat.two_pow_pos w)

@[pcc_arith] theorem truncBits_64 (x : BitVec 64) : truncBits 64 x = x := by
  apply BitVec.eq_of_toNat_eq; simp [truncBits_toNat, Nat.mod_eq_of_lt x.isLt]

@[pcc_arith] theorem truncBits_ofNat {w : Nat} (hw : w ≤ 64) (n : Nat) :
    truncBits w (BitVec.ofNat 64 n) = BitVec.ofNat 64 (n % 2 ^ w) := by
  apply BitVec.eq_of_toNat_eq
  rw [truncBits_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w))
    (Nat.pow_le_pow_right (by decide) hw))).symm

theorem truncBits_ofNat_of_lt {w n : Nat} (hw : w ≤ 64) (h : n < 2 ^ w) :
    truncBits w (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  rw [truncBits_ofNat hw, Nat.mod_eq_of_lt h]

/-- `truncBits 32 (BitVec.ofNat 64 n)` for `n < 2 ^ 32` (the most common side condition). -/
theorem trunc32_ofNat_lt {n : Nat} (h : n < 2 ^ 32) :
    truncBits 32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := truncBits_ofNat_of_lt (by decide) h

@[pcc_arith low] theorem truncBits_ofInt {w : Nat} (hw : w ≤ 64) (z : Int) :
    truncBits w (BitVec.ofInt 64 z) = BitVec.ofNat 64 (z % (2 ^ w : Nat)).toNat := by
  apply BitVec.eq_of_toNat_eq
  have hd : ((2 ^ w : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int) :=
    Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 hw)
  have hpos : (0 : Int) < ((2 ^ w : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos w
  have h0 : 0 ≤ z % ((2 ^ w : Nat) : Int) := Int.emod_nonneg _ (by omega)
  have hlt : (z % ((2 ^ w : Nat) : Int)).toNat < 2 ^ 64 := by
    have := Int.emod_lt_of_pos z hpos
    have := Nat.pow_le_pow_right (n := 2) (by decide) hw
    omega
  have h64 : (0 : Int) ≤ z % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg _ (by decide)
  rw [truncBits_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mod, Int.toNat_of_nonneg h64, Int.toNat_of_nonneg h0,
    Int.emod_emod_of_dvd _ hd]

/-- A negative immediate `-n` (`.imm (-1)`, `.imm (-128)`) at width `w`. -/
@[pcc_arith] theorem truncBits_ofInt_neg {w n : Nat} (hw : w ≤ 64) (h0 : 0 < n)
    (hn : n ≤ 2 ^ w) :
    truncBits w (BitVec.ofInt 64 (-(n : Int))) = BitVec.ofNat 64 (2 ^ w - n) := by
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  rw [truncBits_ofInt hw]
  congr 1
  have : -(n : Int) % ((2 ^ w : Nat) : Int) = ((2 ^ w - n : Nat) : Int) := by
    rw [Int.emod_eq_iff (by omega)]
    · refine ⟨by omega, ?_, ⟨1, by push_cast [Nat.cast_sub hn]; ring⟩⟩
      have : (2 ^ w - n : Nat) < 2 ^ w := by omega
      exact_mod_cast this
  rw [this, Int.toNat_natCast]

@[pcc_arith] theorem truncBits_ofInt_neg_ofNat {w n : Nat} (hw : w ≤ 64)
    (h0 : 0 < (OfNat.ofNat n : Nat)) (hn : (OfNat.ofNat n : Nat) ≤ 2 ^ w) :
    truncBits w (BitVec.ofInt 64 (-(no_index (OfNat.ofNat n : Int)))) =
      BitVec.ofNat 64 (2 ^ w - OfNat.ofNat n) :=
  truncBits_ofInt_neg hw h0 hn

/-- Width-32 truncation of a `Nat` word, with no side condition (for the default discharger). -/
@[pcc_arith] theorem truncBits_32_ofNat (n : Nat) :
    truncBits 32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 (n % 2 ^ 32) := truncBits_ofNat (by decide) n

@[pcc_arith] theorem truncBits_truncBits {v w : Nat} (h : w ≤ v) (x : BitVec 64) :
    truncBits w (truncBits v x) = truncBits w x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits_toNat, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]

@[pcc_arith] theorem intBits_eq (w : Nat) (z : Int) :
    intBits w z = truncBits w (BitVec.ofInt 64 z) := rfl

/-! ## 3. Word operations on `BitVec.ofNat` -/

@[pcc_arith] theorem ofNat_sub_ofNat {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

/-- A wrapping subtraction at width `w ≤ 64` (operands already reduced below `2 ^ w`). -/
@[pcc_arith] theorem truncBits_sub_ofNat {w a b : Nat} (hw : w ≤ 64) (ha : a < 2 ^ w)
    (hb : b < 2 ^ w) :
    truncBits w (BitVec.ofNat 64 a - BitVec.ofNat 64 b) =
      BitVec.ofNat 64 ((a + (2 ^ w - b)) % 2 ^ w) := by
  have hwp : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hw
  have hd : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hw
  rw [truncBits, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_mod_of_dvd _ hd]
  congr 1
  obtain ⟨k, hk⟩ := hd
  rw [show 2 ^ 64 - b + a = (a + (2 ^ w - b)) + 2 ^ w * (k - 1) by
    have : 1 ≤ k := by
      rcases k with _ | k
      · simp at hk
      · omega
    rw [Nat.mul_sub, Nat.mul_one, ← hk]; omega, Nat.add_mul_mod_self_left]

@[pcc_arith] theorem ofNat_shiftLeft (a s : Nat) :
    BitVec.ofNat 64 a <<< s = BitVec.ofNat 64 (a * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

@[pcc_arith] theorem ofNat_ushiftRight {a : Nat} (h : a < 2 ^ 64) (s : Nat) :
    BitVec.ofNat 64 a >>> s = BitVec.ofNat 64 (a / 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  have : a / 2 ^ s < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt this]

@[pcc_arith] theorem ofNat_and (a b : Nat) :
    BitVec.ofNat 64 a &&& BitVec.ofNat 64 b = BitVec.ofNat 64 (a &&& b) := by
  apply BitVec.eq_of_toNat_eq; simp

@[pcc_arith] theorem ofNat_or (a b : Nat) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a ||| b) := by
  apply BitVec.eq_of_toNat_eq; simp

@[pcc_arith] theorem ofNat_xor (a b : Nat) :
    BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b = BitVec.ofNat 64 (a ^^^ b) := by
  apply BitVec.eq_of_toNat_eq; simp

/-- `add.u32` / `add.s32` without wrap. -/
theorem add_b32_lt {a b : Nat} (h : a + b < 2 ^ 32) :
    truncBits 32 (BitVec.ofNat 64 a + BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add_ofNat, trunc32_ofNat_lt h]

/-- `shl.b32` without wrap. -/
theorem shl_b32_lt {a s : Nat} (h : a * 2 ^ s < 2 ^ 32) :
    truncBits 32 (BitVec.ofNat 64 a <<< s) = BitVec.ofNat 64 (a * 2 ^ s) := by
  rw [ofNat_shiftLeft, trunc32_ofNat_lt h]

/-- `mul.lo.u32` / `mad.lo.u32` without wrap. -/
theorem mad_b32_lt {a b c : Nat} (h : a * b + c < 2 ^ 32) :
    truncBits 32 (BitVec.ofNat 64 a * BitVec.ofNat 64 b + BitVec.ofNat 64 c) =
      BitVec.ofNat 64 (a * b + c) := by
  rw [BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat, trunc32_ofNat_lt h]

/-- `mul.wide.u32`: the product of two 32-bit words is exact. -/
theorem mulWide_u32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    a * b < 2 ^ 64 := by
  calc a * b < 2 ^ 32 * 2 ^ 32 :=
        Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (by decide)
    _ = 2 ^ 64 := by decide

/-- The unsigned 16-bit product fits in its 32-bit destination. -/
theorem mulWide_u16 {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) :
    a * b < 2 ^ 32 := by
  calc a * b < 2 ^ 16 * 2 ^ 16 :=
        Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (by decide)
    _ = 2 ^ 32 := by decide

@[pcc_arith] theorem mulWide_u16_bits (a b : Nat) :
    BitVec.ofNat 64 ((truncBits 16 (BitVec.ofNat 64 a)).toNat *
      (truncBits 16 (BitVec.ofNat 64 b)).toNat) =
      BitVec.ofNat 64 (a % 2 ^ 16 * (b % 2 ^ 16)) := by
  rw [truncBits_ofNat (by decide), truncBits_ofNat (by decide),
    toNat_ofNat_of_lt (by omega), toNat_ofNat_of_lt (by omega)]

/-- Bridge to `FastDivmod`'s 32-bit word operations. -/
theorem truncBits_add_eq_add32 (a b : Nat) :
    truncBits 32 (BitVec.ofNat 64 a + BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (FastDivmod.add32 a b) := by
  rw [BitVec.ofNat_add_ofNat, truncBits_ofNat (by decide)]; rfl

theorem truncBits_sub_eq_sub32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    truncBits 32 (BitVec.ofNat 64 a - BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (FastDivmod.sub32 a b) := by
  rw [truncBits_sub_ofNat (by decide) ha hb, FastDivmod.sub32, FastDivmod.W,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  congr 2; omega

/-! ## 4. `PTX.compare` -/

/-- The unsigned (and untyped) relation of a comparison. -/
def cmpNat : Cmp → Nat → Nat → Prop
  | .eq, x, y => x = y | .ne, x, y => x ≠ y
  | .lt, x, y | .lo, x, y => x < y | .le, x, y | .ls, x, y => x ≤ y
  | .gt, x, y | .hi, x, y => y < x | .ge, x, y | .hs, x, y => y ≤ x

/-- The signed relation of a comparison. -/
def cmpInt : Cmp → Int → Int → Prop
  | .eq, x, y => x = y | .ne, x, y => x ≠ y
  | .lt, x, y | .lo, x, y => x < y | .le, x, y | .ls, x, y => x ≤ y
  | .gt, x, y | .hi, x, y => y < x | .ge, x, y | .hs, x, y => y ≤ x

instance (c : Cmp) (x y : Nat) : Decidable (cmpNat c x y) := by cases c <;> unfold cmpNat <;>
  infer_instance
instance (c : Cmp) (x y : Int) : Decidable (cmpInt c x y) := by cases c <;> unfold cmpInt <;>
  infer_instance

attribute [pcc_arith] cmpNat cmpInt

theorem compare_unsigned {c : Cmp} {k : IType} (hk : k ≠ .s) (w : Nat) (a b : BitVec 64) :
    compare c k w a b = decide (cmpNat c a.toNat b.toNat) := by
  cases k
  all_goals first | exact absurd rfl hk | (cases c <;> simp [compare, cmpNat])

@[pcc_arith] theorem compare_u (c : Cmp) (w : Nat) (a b : BitVec 64) :
    compare c .u w a b = decide (cmpNat c a.toNat b.toNat) := compare_unsigned (by decide) w a b

@[pcc_arith] theorem compare_b (c : Cmp) (w : Nat) (a b : BitVec 64) :
    compare c .b w a b = decide (cmpNat c a.toNat b.toNat) := compare_unsigned (by decide) w a b

@[pcc_arith] theorem compare_s (c : Cmp) (w : Nat) (a b : BitVec 64) :
    compare c .s w a b = decide (cmpInt c (toSigned w a) (toSigned w b)) := by
  cases c <;> simp [compare, cmpInt]

/-- A word below `2 ^ (w - 1)` is non-negative when read signed. -/
@[pcc_arith] theorem toSigned_ofNat_of_lt {w n : Nat} (hw : w ≤ 64) (h : n < 2 ^ (w - 1)) :
    toSigned w (BitVec.ofNat 64 n) = n := by
  have h1 : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (Nat.sub_le w 1)
  have h2 : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hw
  simp only [toSigned, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ w), h, ↓reduceIte]

/-- A word in `[2 ^ (w - 1), 2 ^ w)` is negative when read signed. -/
@[pcc_arith] theorem toSigned_ofNat_of_ge {w n : Nat} (hw : w ≤ 64) (h1 : 2 ^ (w - 1) ≤ n)
    (h2 : n < 2 ^ w) : toSigned w (BitVec.ofNat 64 n) = (n : Int) - 2 ^ w := by
  have h3 : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hw
  simp only [toSigned, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt h2, show ¬n < 2 ^ (w - 1) by omega, ↓reduceIte]

@[pcc_arith] theorem intDiv_s32 {a b : Nat} (ha : a < 2 ^ 31) (hb0 : 0 < b)
    (hb : b < 2 ^ 31) :
    intDiv .s 32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = .ok ((a / b : Nat) : Int) := by
  have hq := Nat.div_le_self a b
  have hlt : ¬ 2 ^ (32 - 1) ≤ ((a / b : Nat) : Int) := by omega
  have hsign : ¬ ((a : Int) < 0) := by omega
  have hsign' : ¬ ((b : Int) < 0) := by omega
  simp only [intDiv, intOf, ↓reduceIte, toSigned_ofNat_of_lt (w := 32) (by decide) ha,
    toSigned_ofNat_of_lt (w := 32) (by decide) hb, show (b : Int) ≠ 0 by omega,
    hsign, hsign', ne_eq, not_true_eq_false, and_false, ← Int.ofNat_tdiv,
    hlt, pure, Except.pure]

/-- Arithmetic right shift of a nonnegative signed word, including saturated shift counts. -/
@[pcc_arith] theorem shr_s32 {a : Nat} (ha : a < 2 ^ 31) (s : Nat) :
    truncBits 32 (BitVec.ofInt 64 (toSigned 32 (BitVec.ofNat 64 a) / 2 ^ min s 32)) =
      BitVec.ofNat 64 (a / 2 ^ s) := by
  rw [toSigned_ofNat_of_lt (by decide) ha]
  change truncBits 32 (BitVec.ofInt 64 ((a : Int) / ((2 : Nat) : Int) ^ min s 32)) = _
  rw [← Int.natCast_pow, ← Int.natCast_ediv,
    BitVec.ofInt_natCast, trunc32_ofNat_lt (lt_of_le_of_lt (Nat.div_le_self ..) (by omega))]
  by_cases hs : s ≤ 32
  · rw [min_eq_left hs]
  · rw [min_eq_right (by omega), Nat.div_eq_of_lt (by omega : a < 2 ^ 32),
      Nat.div_eq_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))]

@[pcc_arith] theorem max_s32 (a b : BitVec 64) :
    (if compare .gt .s 32 a b then a else b) =
      (if toSigned 32 b < toSigned 32 a then a else b) := by
  by_cases h : toSigned 32 b < toSigned 32 a <;> simp [compare_s, cmpInt, h]

@[pcc_arith high] theorem max_s32_of_lt {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (if compare .gt .s 32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)
      then BitVec.ofNat 64 a else BitVec.ofNat 64 b) = BitVec.ofNat 64 (max a b) := by
  rw [max_s32, toSigned_ofNat_of_lt (by decide) hb, toSigned_ofNat_of_lt (by decide) ha]
  by_cases h : b < a
  · simp [h, max_eq_left h.le]
  · simp [h, max_eq_right (Nat.le_of_not_gt h)]

@[pcc_arith] theorem decide_cmpNat_eq_true {c : Cmp} {x y : Nat} :
    (decide (cmpNat c x y) = true) = cmpNat c x y := by simp

/-! ## 5. Pointer offsets -/

@[pcc_arith] theorem offsetPointer_shared_ok {w : Nat} {generic : Bool} {issuer cta : Nat}
    {off : Nat} {delta : Int} (hw : w = 32 ∨ w = 64) (hoff : off < 2 ^ 32)
    (h0 : 0 ≤ (off : Int) + delta) (h1 : (off : Int) + delta < 2 ^ 32) :
    offsetPointer w (.ptr w generic (.shared issuer cta) (BitVec.ofNat 64 off)) delta =
      .ok (.ptr w generic (.shared issuer cta) (BitVec.ofNat 64 ((off : Int) + delta).toNat)) := by
  have hoff' : (BitVec.ofNat 64 off).toNat = off := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hz : BitVec.ofInt 64 ((off : Int) + delta) =
      BitVec.ofNat 64 ((off : Int) + delta).toNat := by
    rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg h0]
  simp [offsetPointer, hoff', hw, h0, hz, show off < 4294967296 by omega,
    show (off : Int) + delta < 4294967296 by omega]
  rfl

@[pcc_arith] theorem offsetPointer_local_ok {w : Nat} {generic : Bool} {owner : Nat}
    {off : Nat} {delta : Int} (hw : w = 32 ∨ w = 64) (hoff : off < 2 ^ 64)
    (h0 : 0 ≤ (off : Int) + delta) (h1 : (off : Int) + delta < 2 ^ 32) :
    offsetPointer w (.ptr w generic (.local owner) (BitVec.ofNat 64 off)) delta =
      .ok (.ptr w generic (.local owner) (BitVec.ofNat 64 ((off : Int) + delta).toNat)) := by
  have hoff' : (BitVec.ofNat 64 off).toNat = off := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hoff
  have hz : BitVec.ofInt 64 ((off : Int) + delta) =
      BitVec.ofNat 64 ((off : Int) + delta).toNat := by
    rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg h0]
  simp [Core.offsetPointer_local, hoff', hw, h0, hz,
    show (off : Int) + delta < 4294967296 by omega]

@[pcc_arith] theorem offsetPointer_const_ok {w : Nat} {generic : Bool}
    {off : Nat} {delta : Int} (hw : w = 32 ∨ w = 64) (hoff : off < 2 ^ 64)
    (h0 : 0 ≤ (off : Int) + delta) (h1 : (off : Int) + delta < 2 ^ 32) :
    offsetPointer w (.ptr w generic .const (BitVec.ofNat 64 off)) delta =
      .ok (.ptr w generic .const (BitVec.ofNat 64 ((off : Int) + delta).toNat)) := by
  have hoff' : (BitVec.ofNat 64 off).toNat = off := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hoff
  have hz : BitVec.ofInt 64 ((off : Int) + delta) =
      BitVec.ofNat 64 ((off : Int) + delta).toNat := by
    rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg h0]
  simp [offsetPointer, hoff', hw, h0, hz, show (off : Int) + delta < 4294967296 by omega]
  rfl

/-- A parameter pointer has no offset arithmetic. -/
@[pcc_arith] theorem offsetPointer_param (w pw : Nat) (generic : Bool) (name : String)
    (off : BitVec 64) (delta : Int) :
    offsetPointer w (.ptr pw generic (.param name) off) delta = .error .noRule := by
  simp [offsetPointer]
  split <;> rfl

/-- A positive shared offset by `n` bytes (the `add.u32 r, ptr, imm` form). -/
theorem offsetPointer_shared_add {w : Nat} {generic : Bool} {issuer cta off n : Nat}
    (hw : w = 32 ∨ w = 64) (h : off + n < 2 ^ 32) :
    offsetPointer w (.ptr w generic (.shared issuer cta) (BitVec.ofNat 64 off)) n =
      .ok (.ptr w generic (.shared issuer cta) (BitVec.ofNat 64 (off + n))) := by
  rw [offsetPointer_shared_ok hw (by omega) (by omega) (by omega)]
  congr 4

/-! ## 6. Special registers -/

section SReg
variable {L : Launch} (h : L.OneDim) (g : Nat)
include h

@[pcc_arith] theorem sreg_tid_x : sregValue L g ⟨.tid, some .x⟩ = some (g % L.block) :=
  (sregValue_oneDim h g).1
@[pcc_arith] theorem sreg_ntid_x : sregValue L g ⟨.ntid, some .x⟩ = some L.block :=
  (sregValue_oneDim h g).2.1
@[pcc_arith] theorem sreg_ctaid_x : sregValue L g ⟨.ctaid, some .x⟩ = some (g / L.block) :=
  (sregValue_oneDim h g).2.2.1
@[pcc_arith] theorem sreg_nctaid_x : sregValue L g ⟨.nctaid, some .x⟩ = some L.grid :=
  (sregValue_oneDim h g).2.2.2.1
@[pcc_arith] theorem sreg_clusterid_x :
    sregValue L g ⟨.clusterid, some .x⟩ = some (g / L.block / L.clusterSize.val) :=
  (sregValue_oneDim h g).2.2.2.2.1
@[pcc_arith] theorem sreg_nclusterid_x :
    sregValue L g ⟨.nclusterid, some .x⟩ = some (L.grid / L.clusterSize.val) :=
  (sregValue_oneDim h g).2.2.2.2.2.1
@[pcc_arith] theorem sreg_clusterCtaid_x :
    sregValue L g ⟨.clusterCtaid, some .x⟩ = some (g / L.block % L.clusterSize.val) :=
  (sregValue_oneDim h g).2.2.2.2.2.2.1
@[pcc_arith] theorem sreg_clusterNctaid_x :
    sregValue L g ⟨.clusterNctaid, some .x⟩ = some L.clusterSize.val :=
  (sregValue_oneDim h g).2.2.2.2.2.2.2.1
@[pcc_arith] theorem sreg_clusterCtarank :
    sregValue L g ⟨.clusterCtarank, none⟩ = some (g / L.block % L.clusterSize.val) :=
  (sregValue_oneDim h g).2.2.2.2.2.2.2.2.1
@[pcc_arith] theorem sreg_clusterNctarank :
    sregValue L g ⟨.clusterNctarank, none⟩ = some L.clusterSize.val :=
  (sregValue_oneDim h g).2.2.2.2.2.2.2.2.2.1

end SReg

/-- A one-dimensional CTA has a linear thread ID regardless of grid layout. -/
@[pcc_arith] theorem sreg_tid_x_1d {L : Launch} (g : Nat)
    (h : L.ntid.y = 1 ∧ L.ntid.z = 1) (hb : L.ntid.prod = L.block) :
    sregValue L g ⟨.tid, some .x⟩ = some (g % L.block) := by
  have hx : L.ntid.x = L.block := by simpa [Dim3.prod, h.1, h.2] using hb
  simp [sregValue, Launch.tidOf, Dim3.coord, Dim3.get, hx]

private theorem locate_unit {L : Launch} (hs : L.clusterSize.val = 1)
    (hp : ∀ k, (L.clusterPlaces k).shape = ⟨1, 1, 1⟩) (cta : Nat) :
    L.locate L.nclusters 0 cta = (cta, 0) := by
  have hprod (k : Nat) : (L.clusterPlaces k).shape.prod = L.clusterSize.val := by
    simp [hp k, hs, Dim3.prod]
  simp [Launch.locate_regular hprod, hs, Nat.mod_one]

/-- The rank is zero when both placed and fallback clusters consist of one CTA. -/
@[pcc_arith] theorem sreg_clusterCtarank_unit {L : Launch} (g : Nat)
    (hs : L.clusterSize.val = 1) (hp : ∀ k, (L.clusterPlaces k).shape = ⟨1, 1, 1⟩) :
    sregValue L g ⟨.clusterCtarank, none⟩ = some 0 := by
  simp [sregValue, Launch.rankOfCta, locate_unit hs hp]

@[pcc_arith] theorem sreg_clusterCtaid_unit {L : Launch} (g : Nat) (d : Dim)
    (hs : L.clusterSize.val = 1) (hp : ∀ k, (L.clusterPlaces k).shape = ⟨1, 1, 1⟩) :
    sregValue L g ⟨.clusterCtaid, some d⟩ = some 0 := by
  have hr : L.rankOfCta (g / L.block) = 0 := by
    simp [Launch.rankOfCta, locate_unit hs hp]
  cases d <;> simp [sregValue, Launch.clusterCtaidOf, Launch.placeOf, hp, hr, Dim3.coord, Dim3.get]

section UnitGrid

variable {L : Launch} (g : Nat) (hs : L.clusterSize.val = 1)
  (hd : L.clusterNctaid = ⟨1, 1, 1⟩)
  (hp : L.clusterPlaces = ClusterPlace.uniform L.nctaid L.clusterNctaid)

include hs hd hp

-- Cluster numbering is z-fastest, even when each cluster consists of just one CTA.
private theorem ctaidOf_unit_grid :
    L.ctaidOf (g / L.block) =
      ⟨g / L.block / (L.nctaid.y * L.nctaid.z),
        g / L.block / L.nctaid.z % L.nctaid.y, g / L.block % L.nctaid.z⟩ := by
  have hshape (k : Nat) : (L.clusterPlaces k).shape = ⟨1, 1, 1⟩ := by
    rw [hp, hd]
    rfl
  have hl := locate_unit hs hshape (g / L.block)
  simp [Launch.ctaidOf, Launch.clusterCtaidOf, Launch.placeOf, Launch.clusterOfCta,
    Launch.rankOfCta, hl, hp, hd, ClusterPlace.uniform, Dim3.coord]

@[pcc_arith] theorem sreg_ctaid_x_3d :
    sregValue L g ⟨.ctaid, some .x⟩ =
      some (g / L.block / (L.nctaid.y * L.nctaid.z)) := by
  simp [sregValue, ctaidOf_unit_grid g hs hd hp, Dim3.get]

@[pcc_arith] theorem sreg_ctaid_y_3d :
    sregValue L g ⟨.ctaid, some .y⟩ = some (g / L.block / L.nctaid.z % L.nctaid.y) := by
  simp [sregValue, ctaidOf_unit_grid g hs hd hp, Dim3.get]

@[pcc_arith] theorem sreg_ctaid_z_3d :
    sregValue L g ⟨.ctaid, some .z⟩ = some (g / L.block % L.nctaid.z) := by
  simp [sregValue, ctaidOf_unit_grid g hs hd hp, Dim3.get]

@[pcc_arith high] theorem sreg_ctaid_x_2d (hz : L.nctaid.z = 1) :
    sregValue L g ⟨.ctaid, some .x⟩ = some (g / L.block / L.nctaid.y) := by
  simpa [hz] using sreg_ctaid_x_3d g hs hd hp

@[pcc_arith high] theorem sreg_ctaid_y_2d (hz : L.nctaid.z = 1) :
    sregValue L g ⟨.ctaid, some .y⟩ = some (g / L.block % L.nctaid.y) := by
  simpa [hz] using sreg_ctaid_y_3d g hs hd hp

end UnitGrid

@[pcc_arith] theorem sreg_laneid (L : Launch) (g : Nat) :
    sregValue L g ⟨.laneid, none⟩ = some (g % L.block % 32) := rfl

end PTX.V5.Arith
