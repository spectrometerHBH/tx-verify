-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Lib.Arith32
import Mathlib.Tactic.FinCases

public section

/-! # The first round's causal mask (`Math/Mask.lean`, Flow-free)

State-free 32-bit word math of the first softmax round's diagonal mask. For a signed column
count `m`, chunk `k < 4` of 32 columns builds the word `maskWord k m` (all ones shifted right by
`32·(k+1) - m`, clamped to `[0, 32]`) and tests bit `i` of it with the instruction the code uses
for the low, middle or high bit (`maskKeep k m i`). The definitions mirror the role's
`mshift`/`mword`/`mkeep0`/`mdrop`/`mdrop31` term for term, so they agree by unfolding.

* `maskKeep_iff`: the mask keeps exactly the columns `32·k + i` below the signed count;
* `toSigned32_spec`, `toNat_r32_of_toSigned`, `toSigned_add32`, `toSigned_sub32`, `toSigned_addi`,
  `toSigned_min32`: signed values of 32-bit words without wrap;
* `signed_min`, `previous_offset`, `key_test`: the pieces of the mask count of a request row.

Ported from the old `Softmax/Data/{Diagonal,MaskCount}.lean` (the state-free parts). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Math
open PTX PTX.Kernels.TmlFa4Fwd.Proof.Arith32

/-! ### Signed 32-bit words -/

theorem toSigned32_spec (x : BitVec 64) :
    toSigned 32 x % 2 ^ 32 = ((x.toNat % 2 ^ 32 : Nat) : Int) ∧ -2 ^ 31 ≤ toSigned 32 x ∧
      toSigned 32 x < 2 ^ 31 := by
  simp only [toSigned]
  have h := Nat.mod_lt x.toNat (show 0 < 2 ^ 32 by decide)
  split <;> omega

/-- A word with a nonnegative signed value is that value. -/
theorem toNat_r32_of_toSigned {x : BitVec 64} (h : 0 ≤ toSigned 32 x) :
    ((r32 x).toNat : Int) = toSigned 32 x := by
  have := toSigned32_spec x
  simp only [toSigned] at h this ⊢
  simp only [r32, truncBits, BitVec.toNat_ofNat]
  split at h <;> split <;> omega

theorem toSigned_r32 (x : BitVec 64) : toSigned 32 (r32 x) = toSigned 32 x := by
  simp only [toSigned, r32, truncBits, BitVec.toNat_ofNat]
  split <;> split <;> omega

theorem toSigned_add32 (x y : BitVec 64) (h0 : -2 ^ 31 ≤ toSigned 32 x + toSigned 32 y)
    (h1 : toSigned 32 x + toSigned 32 y < 2 ^ 31) :
    toSigned 32 (add32 x y) = toSigned 32 x + toSigned 32 y := by
  have h1' := toSigned32_spec (add32 x y)
  have h2 := toSigned32_spec x
  have h2' := toSigned32_spec y
  have h3 : ((add32 x y).toNat : Int) % 2 ^ 32 = ((x.toNat : Int) + y.toNat) % 2 ^ 32 := by
    simp only [add32, r32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
    omega
  omega

theorem toSigned_sub32 (x y : BitVec 64) (h0 : -2 ^ 31 ≤ toSigned 32 x - toSigned 32 y)
    (h1 : toSigned 32 x - toSigned 32 y < 2 ^ 31) :
    toSigned 32 (sub32 x y) = toSigned 32 x - toSigned 32 y := by
  have h1' := toSigned32_spec (sub32 x y)
  have h2 := toSigned32_spec x
  have h2' := toSigned32_spec y
  have h3 : ((sub32 x y).toNat : Int) % 2 ^ 32 = ((x.toNat : Int) - y.toNat) % 2 ^ 32 := by
    simp only [sub32, r32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_sub]
    omega
  omega

theorem toSigned_addi (x : BitVec 64) (n : Int) (h0 : -2 ^ 31 ≤ toSigned 32 x + n)
    (h1 : toSigned 32 x + n < 2 ^ 31) : toSigned 32 (addi x n) = toSigned 32 x + n := by
  have h1' := toSigned32_spec (addi x n)
  have h2 := toSigned32_spec x
  have h3 : ((addi x n).toNat : Int) % 2 ^ 32 = ((x.toNat : Int) + n) % 2 ^ 32 := by
    simp only [addi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
      BitVec.toNat_ofInt]
    omega
  omega

theorem toSigned_min32 (x y : BitVec 64) :
    toSigned 32 (min32 x y) = min (toSigned 32 x) (toSigned 32 y) := by
  simp only [min32, compare, toSigned_r32, decide_eq_true_eq]
  split <;> rw [toSigned_r32] <;> omega

/-! ### The diagonal mask -/

/-- The shift of chunk `k`: `32·(k+1) - m` when positive, else `0` (the role's `mshift`). -/
@[expose] def maskShift (k : Nat) (m : BitVec 64) : BitVec 64 :=
  let s := sub32 (i32 (32 * (k + 1))) m
  if compare .gt .s 32 (r32 s) (i32 0) = true then r32 s else i32 0

/-- The mask word of chunk `k` (the role's `mword`). -/
@[expose] def maskWord (k : Nat) (m : BitVec 64) : BitVec 64 :=
  if (r32 (maskShift k m)).toNat ≥ 32 then 0
  else r32 (i32 (-1)) >>> (r32 (maskShift k m)).toNat

/-- Read a word's bit `i` with the instruction used for the low, middle or high bit. -/
@[expose] def keepBit (x : BitVec 64) (i : Nat) : Bool :=
  if i = 0 then compare .ne .b 32 (r32 (andi x 1)) (i32 0)
  else if i < 31 then !compare .eq .b 32 (r32 (andi x (2 ^ i))) (i32 0)
  else !compare .gt .s 32 (r32 x) (i32 (-1))

/-- Whether the first round keeps column `i` of chunk `k` (the role's `mkeep0`, `!mdrop`,
`!mdrop31`). -/
abbrev maskKeep (k : Nat) (m : BitVec 64) (i : Nat) : Bool := keepBit (maskWord k m) i

private theorem keep_shifted (n : Fin 33) (i : Fin 32) :
    keepBit (r32 (i32 (-1)) >>> n.val) i.val = decide (i.val+n.val < 32) := by
  revert n i
  decide +kernel

/-- **The first-round mask keeps exactly the columns below the signed count.** -/
theorem maskKeep_iff {m : BitVec 64} (hm : -256 ≤ toSigned 32 m) (hm' : toSigned 32 m ≤ 128)
    (k : Fin 4) (i : Fin 32) :
    maskKeep k.val m i.val = decide ((32*k.val+i.val : Nat) < toSigned 32 m) := by
  let s := sub32 (i32 (32*(k.val+1))) m
  have imm : toSigned 32 (i32 (32*(k.val+1))) = 32*(k.val+1 : Int) := by
    fin_cases k <;> decide
  have es : toSigned 32 s = 32*(k.val+1 : Int) - toSigned 32 m := by
    rw [show toSigned 32 s = _ from toSigned_sub32 _ _
      (by rw [imm]; have := k.isLt; omega) (by rw [imm]; have := k.isLt; omega), imm]
  have cs : (r32 (maskShift k.val m)).toNat = (toSigned 32 s).toNat := by
    change (r32 (if compare .gt .s 32 (r32 s) (i32 0) then r32 s else i32 0)).toNat = _
    change (r32 (if decide (0 < toSigned 32 (r32 s)) then r32 s else i32 0)).toNat = _
    simp only [toSigned_r32, decide_eq_true_eq]
    split
    · rename_i h
      have h' := toNat_r32_of_toSigned (x := r32 s) (by rw [toSigned_r32]; omega)
      rw [toSigned_r32] at h'
      omega
    · have z : (r32 (i32 0)).toNat = 0 := rfl
      rw [z]
      omega
  change keepBit (maskWord k.val m) i.val = _
  rw [maskWord, cs]
  by_cases h : (toSigned 32 s).toNat ≥ 32
  · rw [ite_eq_left h]
    have bit := keep_shifted (32 : Fin 33) i
    change keepBit 0 i.val = decide (i.val+32 < 32) at bit
    rw [bit]
    congr 1
    push_cast
    apply propext
    omega
  · rw [ite_eq_right (by omega), keep_shifted ⟨_, by omega⟩ i]
    congr 1
    push_cast
    apply propext
    have := i.isLt
    constructor <;> omega

/-! ### The mask count of a request row -/

/-- The bit test against the count of the last block, as the key test. -/
theorem key_test (n c j k : Nat) :
    decide ((32*c+j : Nat) < (k : Int)-128*((n-1 : Nat) : Int)) =
      decide (128*(n-1)+32*c+j<k) := by
  simp only [decide_eq_decide]
  omega

/-- The offset of the last block, `128·(n-1)`, from the block count `n > 0`. -/
theorem previous_offset {n : Nat} (hn : 0<n) (h : 128*(n-1)<2^31) :
    shl (max32 (addi (W n) (-1)) (i32 0)) 7 = W (128*(n-1)) := by
  have prev : addi (W n) (-1) = W (n-1) := by
    have e := toNat_W (n := n) (by omega)
    have iv := iv_addi_neg (show Iv n n (W n) from ⟨e.ge, e.le⟩) 1 hn (by omega)
    exact BitVec.eq_of_toNat_eq ((Nat.le_antisymm iv.2 iv.1).trans (toNat_W (by omega)).symm)
  have mx : max32 (W (n-1)) (i32 0) = W (n-1) := by
    rw [i32_zero]
    change (if scmp .gt .s (W (n-1)) (W 0) then r32 (W (n-1)) else r32 (W 0)) = _
    rw [scmp_gt_W (by omega) (by decide), r32_W (by omega), r32_W (by decide)]
    simp only [decide_eq_true_eq]
    split
    · rfl
    · exact congrArg W (by omega)
  rw [prev, mx, show (7 : Int) = ((7 : Nat) : Int) from rfl, shl_W (by decide) (by omega)]
  exact congrArg W (Nat.mul_comm (n-1) 128)

/-- The signed mask count of a row: `min (row - (z - a) + rest + 1, rest)`. -/
theorem signed_min {a z row rest : Nat} (hz : a ≤ z) (hq : z < 2^30)
    (hr : row < z-a) (hk : rest+1 < 2^31) :
    toSigned 32 (min32 (addi (add32 (add32 (W row) (sub32 (W a) (W z))) (W rest)) 1) (W rest)) =
      min ((row : Int)-(z-a : Nat)+rest+1) rest := by
  have sr : toSigned 32 (W row) = row := toSigned_W (by omega)
  have sd : toSigned 32 (sub32 (W a) (W z)) = -((z-a : Nat) : Int) := by
    rw [toSigned_sub32 _ _
      (by rw [toSigned_W (by omega), toSigned_W (by omega)]; omega)
      (by rw [toSigned_W (by omega), toSigned_W (by omega)]; omega),
      toSigned_W (by omega), toSigned_W (by omega)]
    omega
  have srst : toSigned 32 (W rest) = rest := toSigned_W (by omega)
  have sa : toSigned 32 (add32 (W row) (sub32 (W a) (W z))) = (row : Int)-(z-a : Nat) := by
    rw [toSigned_add32 _ _ (by rw [sr, sd]; omega) (by rw [sr, sd]; omega), sr, sd]
    omega
  have sb : toSigned 32 (add32 (add32 (W row) (sub32 (W a) (W z))) (W rest)) =
      (row : Int)-(z-a : Nat)+rest := by
    rw [toSigned_add32 _ _ (by rw [sa, srst]; omega) (by rw [sa, srst]; omega), sa, srst]
  rw [toSigned_min32, toSigned_addi _ _ (by rw [sb]; omega) (by rw [sb]; omega), sb, srst]

end PTX.Kernels.TmlFa4Fwd.Proof.Math
