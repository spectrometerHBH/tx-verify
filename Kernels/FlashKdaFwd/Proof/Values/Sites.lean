-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.Thread_DataLib
public import Kernels.FlashKdaFwd.Data.Recurrence
public import Lemmas.V5.Core.Values
import Lemmas.Hw.Tcgen05.FloatBits
public import Lemmas.Arith.Matrix.Move
public import Kernels.FlashKdaFwd.Math.FragmentsLayout
public import Lemmas.Arith.Matrix.Vals

section

public section

/-!
# The matrix sites of a tile, by ordinal

A compute lane makes 182 warp matrix events per tile; the *ordinal* of an event is its number
(0 to 181) in the tile. `MSite` names the site of the thread machine at which a lane performs
its matrix event: the second event of an `ldmatrix` (after its row read), an `mma.sync`, a
`movmatrix`, or the first event of an `stmatrix` (before its row write). The generated table
`ordSite` (`Proof/Values/Gen/Sites.lean`) gives the site of each ordinal.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values
open PTX.Kernels.FlashKdaFwd.Proof.Thread

/-- The site of a matrix event: its kind and its ordinal among the sites of that kind. -/
inductive MSite where
  /-- The matrix event of the `j`-th `ldmatrix` (its second event). -/
  | load (j : Fin 44)
  /-- The `j`-th `mma.sync`. -/
  | mma (j : Fin 104)
  /-- The `j`-th `movmatrix`. -/
  | move (j : Fin 16)
  /-- The matrix event of the `j`-th `stmatrix` (its first event). -/
  | store (j : Fin 18)
  deriving Repr
@[expose] section
deriving instance DecidableEq for MSite
end

/-- The machine is at the matrix site `m`. -/
@[expose]
def MSite.At : MSite → Site → Prop
  | .load j, s => ∃ row, s = .matrixLoadMx j row
  | .mma j, s => s = .warpMma j
  | .move j, s => s = .matrixMove j
  | .store j, s => s = .matrixStore j

/-- **A program point of a compute lane inside a tile**: a site of the thread machine at which
the lane waits for an event of the tile's data path. Besides the four matrix sites these are
the first event of an `ldmatrix` (its row read), the second event of an `stmatrix` (its row
write) and the scalar loads of the tile loop (two gate logits, sixteen entries of `g_total`). -/
inductive Pt where
  /-- Before the row read of the `j`-th `ldmatrix`. -/
  | rd (j : Fin 44)
  /-- Before the matrix event of the `j`-th `ldmatrix`, holding the row it read. -/
  | mx (j : Fin 44)
  /-- Before the `j`-th `mma.sync`. -/
  | mma (j : Fin 104)
  /-- Before the `j`-th `movmatrix`. -/
  | mov (j : Fin 16)
  /-- Before the matrix event of the `j`-th `stmatrix`. -/
  | st (j : Fin 18)
  /-- Before the row write of the `j`-th `stmatrix`, holding the row it received. -/
  | wr (j : Fin 18)
  /-- Before the scalar load at the machine's load site `i`. -/
  | ld (i : Fin 178)
  deriving Repr
@[expose] section
deriving instance DecidableEq for Pt
end

/-- The point at which a lane makes the matrix event of the matrix site `m`. -/
@[expose]
def Pt.ofMSite : MSite → Pt
  | .load j => .mx j
  | .mma j => .mma j
  | .move j => .mov j
  | .store j => .st j

end PTX.Kernels.FlashKdaFwd.Proof.Values

end
end

section

public section

/-! # The raw inputs of the kernel: bfloat16 bit patterns widened to binary32

The kernel reads its two bfloat16 inputs, the values `v` and the gate logits `beta`, as raw
16-bit integers and turns each into a binary32 (`.f32`) number with integer instructions:
`cvt.u32.u16` (zero-extension to 32 bits; outcome function `Rules.zext16E`) and `shl.b32 …, 16`
(outcome function `Rules.shlKE 16`). The shifted word is then used as an `.f32` operand, which
Core reads through the word's bit pattern (`valFloat .f32`). This is exact because a bfloat16
pattern is the upper half of the binary32 pattern of the same number
(`Lemmas/Flow/Bf16Widen.lean`).

A register that holds such an input has one of two shapes, depending on where its bytes came
from:

* bytes of the launch memory, where the specification gives a finite bfloat16 bit pattern
  (`bf16Bits` in `Spec.lean`): a 16-bit integer `.bits 16 n`;
* bytes of a tensor load that was out of bounds, which this model fills with the bfloat16
  *payload* zero `Value.float .bf16 0` (a payload is a value that carries a real number instead
  of bits; its bits, when an integer instruction asks for them, are the encoding of the number).

This file hides the two shapes behind two predicates and proves what the data path needs:

* `Bf16Of v x`: the value `v` has two bytes and its 16 bits are the bfloat16 pattern of the
  finite number `x`. It holds for both shapes (`Bf16Of.bits`, `Bf16Of.zero`), and the two
  widening instructions succeed on such a value and give the `.f32` operand `x`
  (`Bf16Of.widen`).
* `RawPair v x0 x1`: the value `v` of a 32-bit register that `ldmatrix` loaded from `v` holds
  two neighbouring elements; `mov.b32 {lo, hi}, r` (outcome `unpackE 32`) splits it into two
  `Bf16Of` halves. It holds for the 32-bit word of two patterns (`RawPair.bits`), for the pair
  of two payload zeros (`RawPair.zeros`), and for any pair of two `Bf16Of` values
  (`RawPair.pair`); `rebuild_rawPair_bits` and `rebuild_rawPair_zeros` state it for the value a
  load makes of the four bytes (`rebuild 3`).
* The gate: the constants `0fBFB8AA3B` and `0f3F800000` are the numbers
  `Recurrence.multiplier` and `1` (`valFloat_gateMultiplier`, `valFloat_gateOne`), so the
  product and the sum with them are exact (`mulKE_gateMultiplier`, `addKE_gateOne`).
* The gate logit: `beta` is read with a zero-extending 16-bit load into a 32-bit register
  (`ldVal (.zero 32) 16 bs` for the two bytes `bs` read), then shifted. The loaded word is the
  pattern (`ldLogit_bits`) or `0` (`ldLogit_zero`), and its shift is the `.f32` operand of the
  number (`ldLogit_bits_widen`, `ldLogit_zero_widen`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values
open PTX PTX.Proof PTX.PCC PTX.WarpMatrix PTX.Kernels.FlashKdaFwd.Proof.Thread

noncomputable section

/-! ### One bfloat16 input -/

/-- **The value `v` is the bfloat16 number `x`, held as raw bits**: `v` has two bytes, and the
16 bits an integer instruction reads from it (`readBitsOf 16`) are a pattern `n` that decodes,
as bfloat16, to the finite number `x`. -/
@[expose]
def Bf16Of (v : Value) (x : ℝ) : Prop :=
  v.bytes = 2 ∧ ∃ n < 65536, ∃ q : ℚ, readBitsOf 16 v = .ok (BitVec.ofNat 64 n) ∧
    FloatFmt.bf16.decode n = some q ∧ (q : ℝ) = x

private theorem bf16_decode_zero : FloatFmt.bf16.decode 0 = some 0 := by
  simp [FloatFmt.decode, FloatFmt.layout, Layout.decode, Layout.fieldVal, FVal.num]

private theorem bf16_zero_bits : (Value.float .bf16 0).bitPattern = some 0 := by
  have h := encode_magnitude .bf16 (F := 0) false (Nat.zero_le _) (by simp)
  simp only [Value.bitPattern]
  simpa [magnitude_zero] using congrArg some h

private theorem rebuild_halves {n₀ n₁ : Nat} (h₀ : n₀ < 65536) (h₁ : n₁ < 65536) :
    rebuild 3 [some ((Value.bits 16 (BitVec.ofNat 64 n₀)).byteAt 0),
      some ((Value.bits 16 (BitVec.ofNat 64 n₀)).byteAt 1),
      some ((Value.bits 16 (BitVec.ofNat 64 n₁)).byteAt 0),
      some ((Value.bits 16 (BitVec.ofNat 64 n₁)).byteAt 1)] =
      .ok (.bits 32 (BitVec.ofNat 64 (n₀ + 65536 * n₁))) := by
  simp [rebuild, rebuild.halves, rebuildBits, littleEndianBits, byteBits, intByte, Value.bytes,
    Value.toBytes, Value.byteAt, Value.bitPattern, List.range_succ, bind, Option.bind, pure,
    Except.pure]
  congr 1
  omega

/-- A 16-bit integer whose bits are a finite bfloat16 pattern (what a load of launch memory
gives, `bf16Bits`). -/
theorem Bf16Of.bits {n : Nat} {q : ℚ} {x : ℝ} (hn : n < 65536)
    (hq : FloatFmt.bf16.decode n = some q) (hx : (q : ℝ) = x) :
    Bf16Of (.bits 16 (BitVec.ofNat 64 n)) x :=
  ⟨rfl, n, hn, q, by
    simp only [readBitsOf, V5.Core.truncBits_ofNat (w := 16) hn (by norm_num)], hq, hx⟩

/-- The bfloat16 payload zero (what an out-of-bounds tensor load gives): its bits are `0`, the
pattern of the number `0`. -/
theorem Bf16Of.zero : Bf16Of (.float .bf16 0) 0 :=
  ⟨rfl, 0, by norm_num, 0, by simp only [readBitsOf, bf16_zero_bits]; rfl,
    bf16_decode_zero, by norm_num⟩

/-- **`cvt.u32.u16` of a raw bfloat16 input** writes the 32-bit word of its pattern. -/
theorem Bf16Of.zext16 {v : Value} {x : ℝ} (h : Bf16Of v x) :
    ∃ n < 65536, ∃ q : ℚ, Rules.zext16E [v] = .ok (.bits 32 (BitVec.ofNat 64 n)) ∧
      FloatFmt.bf16.decode n = some q ∧ (q : ℝ) = x := by
  obtain ⟨-, n, hn, q, hr, hq, hx⟩ := h
  refine ⟨n, hn, q, ?_, hq, hx⟩
  have ht : truncBits 32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n :=
    truncBits_ofNat (w := 32) (by omega) (by norm_num)
  cases v with
  | ptr w gn sp off => cases hr
  | _ => simp only [Rules.zext16E, hr, Except.map, ht]

/-- **`shl.b32 …, 16` of the 32-bit word of a finite bfloat16 pattern** succeeds and writes a
four-byte value that is the `.f32` operand of the pattern's number. -/
theorem shlKE_16_word {n : Nat} {q : ℚ} {x : ℝ} (hn : n < 65536)
    (hq : FloatFmt.bf16.decode n = some q) (hx : (q : ℝ) = x) :
    ∃ z, Rules.shlKE 16 [.bits 32 (BitVec.ofNat 64 n)] = .ok z ∧ z.bytes = 4 ∧
      valFloat .f32 z = .ok x := by
  subst hx
  refine ⟨_, Rules.shlKE_16_bits _, rfl, ?_⟩
  have h := V5.Core.valFloat_shl16_bf16 (x := BitVec.ofNat 64 n)
    (by rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)])
  simpa only [V5.Core.truncBits_ofNat (w := 16) hn (by norm_num),
    V5.Core.truncBits_ofNat (w := 32) (by omega : n < 2 ^ 32) (by norm_num)] using h

/-- **The two widening instructions on a raw bfloat16 input.** `cvt.u32.u16` succeeds with a
value `u`, `shl.b32 …, 16` succeeds on `u` with a four-byte value `z`, and `z` is the `.f32`
operand `x`. -/
theorem Bf16Of.widen {v : Value} {x : ℝ} (h : Bf16Of v x) :
    ∃ u z, Rules.zext16E [v] = .ok u ∧ Rules.shlKE 16 [u] = .ok z ∧ z.bytes = 4 ∧
      valFloat .f32 z = .ok x := by
  obtain ⟨n, hn, q, hz, hq, hx⟩ := h.zext16
  obtain ⟨z, hs, hb, hv⟩ := shlKE_16_word hn hq hx
  exact ⟨_, z, hz, hs, hb, hv⟩

/-! ### A register of two bfloat16 inputs -/

/-- **The 32-bit register value `v` holds the two bfloat16 numbers `x0` (low half) and `x1`
(high half) as raw bits**: `v` has four bytes, and `mov.b32 {lo, hi}, v` (outcome `unpackE 32`)
succeeds with two halves that are `Bf16Of` the two numbers. -/
@[expose]
def RawPair (v : Value) (x0 x1 : ℝ) : Prop :=
  v.bytes = 4 ∧ ∃ lo hi, unpackE 32 v = .ok (lo, hi) ∧ Bf16Of lo x0 ∧ Bf16Of hi x1

/-- A packed pair of two raw bfloat16 inputs. -/
theorem RawPair.pair {a b : Value} {x0 x1 : ℝ} (ha : Bf16Of a x0) (hb : Bf16Of b x1) :
    RawPair (.pair a b) x0 x1 :=
  ⟨by simp [Value.bytes, ha.1, hb.1], a, b, Rules.unpackE32_pair ha.1 hb.1, ha, hb⟩

/-- The pair of two payload zeros (a register filled by an out-of-bounds tensor load). -/
theorem RawPair.zeros : RawPair (bf16Pair 0 0) 0 0 := RawPair.pair Bf16Of.zero Bf16Of.zero

/-- The 32-bit word of two finite bfloat16 patterns, `n0` in the low half and `n1` in the high
half (the word `rebuild_halves` gives for their four bytes). -/
theorem RawPair.bits {n0 n1 : Nat} {q0 q1 : ℚ} {x0 x1 : ℝ} (h0 : n0 < 65536) (h1 : n1 < 65536)
    (hq0 : FloatFmt.bf16.decode n0 = some q0) (hq1 : FloatFmt.bf16.decode n1 = some q1)
    (hx0 : (q0 : ℝ) = x0) (hx1 : (q1 : ℝ) = x1) :
    RawPair (.bits 32 (BitVec.ofNat 64 (n0 + 65536 * n1))) x0 x1 := by
  have hlo : truncBits 16 (BitVec.ofNat 64 (n0 + 65536 * n1)) = BitVec.ofNat 64 n0 := by
    simp only [truncBits, BitVec.toNat_ofNat]
    congr 1
    omega
  have hhi : truncBits 16 (BitVec.ofNat 64 ((BitVec.ofNat 64 (n0 + 65536 * n1)).toNat / 2 ^ 16)) =
      BitVec.ofNat 64 n1 := by
    simp only [truncBits, BitVec.toNat_ofNat]
    congr 1
    omega
  refine ⟨rfl, _, _, Rules.unpackE32_bits _, ?_, ?_⟩
  · rw [hlo]; exact Bf16Of.bits h0 hq0 hx0
  · rw [hhi]; exact Bf16Of.bits h1 hq1 hx1

/-- The unpack of a raw pair succeeds, with the halves Core's `splitValue 32` names (the form
the generated run conditions and values use). -/
theorem RawPair.unpack {v : Value} {x0 x1 : ℝ} (h : RawPair v x0 x1) :
    unpackE 32 v = .ok (splitValue 32 v) := by
  obtain ⟨-, lo, hi, hu, -, -⟩ := h
  unfold unpackE at hu ⊢
  split_ifs at hu ⊢
  rfl

/-- The two halves of a raw pair, as `splitValue 32` names them, are raw bfloat16 inputs. -/
theorem RawPair.split {v : Value} {x0 x1 : ℝ} (h : RawPair v x0 x1) :
    Bf16Of (splitValue 32 v).1 x0 ∧ Bf16Of (splitValue 32 v).2 x1 := by
  obtain ⟨-, lo, hi, hu, hlo, hhi⟩ := h
  unfold unpackE at hu
  split_ifs at hu
  injection hu with hu
  rw [hu]
  exact ⟨hlo, hhi⟩

/-- **The four bytes of two finite bfloat16 patterns are loaded as a raw pair** (what `ldmatrix`
puts in a register from launch memory). -/
theorem rebuild_rawPair_bits {n0 n1 : Nat} {q0 q1 : ℚ} {x0 x1 : ℝ} (h0 : n0 < 65536)
    (h1 : n1 < 65536) (hq0 : FloatFmt.bf16.decode n0 = some q0)
    (hq1 : FloatFmt.bf16.decode n1 = some q1) (hx0 : (q0 : ℝ) = x0) (hx1 : (q1 : ℝ) = x1) :
    ∃ v, rebuild 3 [some ((Value.bits 16 (BitVec.ofNat 64 n0)).byteAt 0),
      some ((Value.bits 16 (BitVec.ofNat 64 n0)).byteAt 1),
      some ((Value.bits 16 (BitVec.ofNat 64 n1)).byteAt 0),
      some ((Value.bits 16 (BitVec.ofNat 64 n1)).byteAt 1)] = .ok v ∧ RawPair v x0 x1 :=
  ⟨_, rebuild_halves h0 h1, RawPair.bits h0 h1 hq0 hq1 hx0 hx1⟩

/-- **The four bytes of two payload zeros are loaded as a raw pair of zeros.** -/
theorem rebuild_rawPair_zeros :
    ∃ v, rebuild 3 [bf16Enc 0 0, bf16Enc 0 1, bf16Enc 0 0, bf16Enc 0 1] = .ok v ∧
      RawPair v 0 0 :=
  ⟨_, rebuild_bf16Pair 0 0, RawPair.zeros⟩

/-! ### The gate constants -/

/-- The binary32 pattern `0xBFB8AA3B` is the number `Recurrence.multiplier`: sign `1`, exponent
field `127`, mantissa field `0x38AA3B`, that is `-(2 ^ 23 + 3713595) / 2 ^ 23`. -/
theorem f32Value_gateMultiplier : f32Value 0xBFB8AA3B = some Recurrence.multiplier := by
  simp [f32Value, FloatFmt.decode, FloatFmt.layout, Layout.decode, Layout.fieldVal,
    Layout.magnitude, Layout.bias, Layout.width, FVal.num, Recurrence.multiplier]
  norm_num

/-- The binary32 pattern `0x3F800000` is the number `1`. -/
theorem f32Value_gateOne : f32Value 0x3F800000 = some 1 := by
  simp [f32Value, FloatFmt.decode, FloatFmt.layout, Layout.decode, Layout.fieldVal,
    Layout.magnitude, Layout.bias, Layout.width, FVal.num]
  norm_num

/-- **The constant `0fBFB8AA3B` of the gate's product is `Recurrence.multiplier`.** -/
theorem valFloat_gateMultiplier :
    valFloat .f32 (Rules.immV 0xBFB8AA3B) = .ok ((Recurrence.multiplier : ℚ) : ℝ) :=
  valFloat_b32 (by norm_num) f32Value_gateMultiplier

/-- **The constant `0f3F800000` of the gate's sum is `1`.** -/
theorem valFloat_gateOne : valFloat .f32 (Rules.immV 0x3F800000) = .ok 1 := by
  have h := valFloat_b32 (b := 0x3F800000) (by norm_num) f32Value_gateOne
  rwa [Rat.cast_one] at h

/-- `mul.ftz.f32 d, a, 0fBFB8AA3B` on a number `x` writes `x * Recurrence.multiplier`. -/
theorem mulKE_gateMultiplier {va : Value} {x : ℝ} (hx : valFloat .f32 va = .ok x) :
    Rules.mulKE 0xBFB8AA3B [va] = .ok (.float .f32 (x * ((Recurrence.multiplier : ℚ) : ℝ))) :=
  Rules.mulKE_fin hx valFloat_gateMultiplier

/-- `add.ftz.f32 d, a, 0f3F800000` on a number `x` writes `x + 1`. -/
theorem addKE_gateOne {va : Value} {x : ℝ} (hx : valFloat .f32 va = .ok x) :
    Rules.addKE 0x3F800000 [va] = .ok (.float .f32 (x + 1)) :=
  Rules.addKE_fin hx valFloat_gateOne

/-! ### The load of a gate logit -/

/-- The zero-extending 16-bit load of the two bytes of the 16-bit integer `n` writes the 32-bit
word `n`. -/
theorem ldLogit_bits {n : Nat} (hn : n < 65536) :
    ldVal (.zero 32) 16 [some ((Value.bits 16 (BitVec.ofNat 64 n)).byteAt 0),
      some ((Value.bits 16 (BitVec.ofNat 64 n)).byteAt 1)] =
      .ok (.bits 32 (BitVec.ofNat 64 n)) := by
  have h := V5.Core.rebuild_scalar (v := .bits 16 (BitVec.ofNat 64 n)) (by change 0 < 2; decide) rfl
  rw [ldVal, show [some ((Value.bits 16 (BitVec.ofNat 64 n)).byteAt 0),
    some ((Value.bits 16 (BitVec.ofNat 64 n)).byteAt 1)] =
    (Value.bits 16 (BitVec.ofNat 64 n)).toBytes.map some from rfl, h]
  simp only [bind, Except.bind, extendLoaded, Value.bitPattern,
    MemExt.extendBits, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, V5.Core.truncBits_ofNat (w := 16) hn (by norm_num)]
  rfl

/-- The zero-extending 16-bit load of the two bytes of the payload zero writes the 32-bit word
`0`. -/
theorem ldLogit_zero :
    ldVal (.zero 32) 16 [bf16Enc 0 0, bf16Enc 0 1] = .ok (.bits 32 (BitVec.ofNat 64 0)) := by
  rw [ldVal, show [bf16Enc 0 0, bf16Enc 0 1] = [some ((Value.float .bf16 0).byteAt 0),
    some ((Value.float .bf16 0).byteAt 1)] from rfl]
  have h := V5.Core.rebuild_scalar (v := .float .bf16 0) (by decide) rfl
  change (rebuild 3 ((Value.float .bf16 0).toBytes.map some) >>= extendLoaded (.zero 32) 16) = _
  rw [h]
  simp only [bind, Except.bind, extendLoaded, bf16_zero_bits, MemExt.extendBits]
  rfl

/-- **The gate logit read from launch memory.** The load of the two bytes of a finite bfloat16
pattern succeeds with a value `u`, `shl.b32 …, 16` succeeds on `u` with a four-byte value `z`,
and `z` is the `.f32` operand of the pattern's number. -/
theorem ldLogit_bits_widen {n : Nat} {q : ℚ} {x : ℝ} (hn : n < 65536)
    (hq : FloatFmt.bf16.decode n = some q) (hx : (q : ℝ) = x) :
    ∃ u z, ldVal (.zero 32) 16 [some ((Value.bits 16 (BitVec.ofNat 64 n)).byteAt 0),
      some ((Value.bits 16 (BitVec.ofNat 64 n)).byteAt 1)] = .ok u ∧
      Rules.shlKE 16 [u] = .ok z ∧ z.bytes = 4 ∧ valFloat .f32 z = .ok x := by
  obtain ⟨z, hs, hb, hv⟩ := shlKE_16_word hn hq hx
  exact ⟨_, z, ldLogit_bits hn, hs, hb, hv⟩

/-- **The gate logit read from an out-of-bounds tensor load.** The load of the two bytes of the
payload zero succeeds with a value `u`, `shl.b32 …, 16` succeeds on `u` with a four-byte value
`z`, and `z` is the `.f32` operand `0`. -/
theorem ldLogit_zero_widen :
    ∃ u z, ldVal (.zero 32) 16 [bf16Enc 0 0, bf16Enc 0 1] = .ok u ∧
      Rules.shlKE 16 [u] = .ok z ∧ z.bytes = 4 ∧ valFloat .f32 z = .ok 0 := by
  obtain ⟨z, hs, hb, hv⟩ :=
    shlKE_16_word (n := 0) (x := 0) (by norm_num) bf16_decode_zero (by norm_num)
  exact ⟨_, z, ldLogit_zero, hs, hb, hv⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Values

end

public section

/-!
# Value forms: what a data register of a compute lane holds

The register table of the tile loop (`Gen/Tables/matrix_table.json`, made by
`Gen/matrix_table.py`) gives every data register a *form*: a lane-independent description such
as "A register 2 of the block 3 of `k_decayed`". This file is the Lean side of that vocabulary.

* `Mat` names the real matrices of one tile for a warp (the terms of `Math/Fragments.lean`);
  `Mat.eval x w` is the matrix, for the arrays `x : Inputs` of the tile and the warp number `w`.
  A *half* is eight consecutive value channels; `bi` (0 or 1) and `q` (0 or 1) name the half
  `halfBase w bi q` of the warp.
* `Form` is the form of one register; `Form.Holds x w l f v` says that the value `v` is what the
  form `f` denotes in lane `l` of warp `w`. For registers of payloads this is an equation with
  the literal value the library's multiply-accumulate lemmas ask for (`WarpMatrix.regA`, `regB`,
  `regC`: packed pairs of bfloat16 payloads and FP32 payloads); for the registers that hold raw
  bfloat16 bit patterns of `v` and of the gate logits it is the predicate of
  `Proof/Values/Forms.lean` (a bit pattern, or the payload zero of an out-of-bounds load).
* A `Table` is a list of registers with their forms, in ascending register order (the registers
  live at one program point); `Table.Holds` says a slot file satisfies it. `Table.step` moves a
  table across an event that writes the registers `ds`: each entry of the new table is a written
  register with its new form or an entry of the old table (a one-pass Boolean check,
  `Table.sub`), and the written values satisfy the new forms.

Register numbers are the machine's register ids (`%rN` is `306 + N`, `%rsN` is `89 + N`).
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values
open PTX PTX.PCC PTX.WarpMatrix
open PTX.Kernels.FlashKdaFwd.Math.Fragments
open PTX.Kernels.FlashKdaFwd.Recurrence (multiplier)

noncomputable section

/-- The two tile arrays of phase 1: `k_decayed` and `q_decayed`. -/
inductive Arr where
  | kd
  | qd
  deriving Repr
@[expose] section
deriving instance DecidableEq for Arr
end

/-- The array of the inputs that `a` names. -/
@[expose]
def Arr.get (x : Inputs) : Arr → ℕ → ℕ → ℝ
  | .kd => x.decayedKey
  | .qd => x.decayedQuery

/-- A real matrix of one tile, by name. `m` is a key block (0 to 7), `n` a number of key blocks
already accumulated, `bi` and `q` the value block and the half of the warp. -/
inductive Mat where
  /-- `keyBlock a m`: the A operand of phase 1. -/
  | keyBlock (a : Arr) (m : ℕ)
  /-- `keyBlockT x.restoredKey m`: the A operand of phase 6. -/
  | keyBlockT (m : ℕ)
  /-- `INV`. -/
  | inv
  /-- `Mqk`. -/
  | mqk
  /-- `stateBlock x.copy (halfBase w bi q) m`: the B operand of phase 1. -/
  | stateBlock (bi q m : ℕ)
  /-- `project a x.copy (halfBase w bi q) n`: an accumulator of phase 1 after `n` key blocks. -/
  | project (a : Arr) (bi q n : ℕ)
  /-- `residual x (halfBase w bi q)`: `(v - u) * beta`. -/
  | residual (bi q : ℕ)
  /-- `correction x (halfBase w bi q)`: `U`. -/
  | correction (bi q : ℕ)
  /-- `output x (halfBase w bi q)`. -/
  | output (bi q : ℕ)
  /-- `update x (halfBase w bi q) m`: the accumulator of the state update of key block `m`. -/
  | update (bi q m : ℕ)
  /-- `nextState x (halfBase w bi q) m`: the new state of key block `m`. -/
  | nextState (bi q m : ℕ)
  deriving Repr
@[expose] section
deriving instance DecidableEq for Mat
end

/-- The matrix that `M` names, for the arrays `x` of the tile and warp `w`. -/
@[expose]
def Mat.eval (x : Inputs) (w : ℕ) : Mat → ℕ → ℕ → ℝ
  | .keyBlock a m => Math.Fragments.keyBlock (a.get x) m
  | .keyBlockT m => Math.Fragments.keyBlockT x.restoredKey m
  | .inv => x.inverse
  | .mqk => x.score
  | .stateBlock bi q m => Math.Fragments.stateBlock x.copy (halfBase w bi q) m
  | .project a bi q n => Math.Fragments.project (a.get x) x.copy (halfBase w bi q) n
  | .residual bi q => Math.Fragments.residual x (halfBase w bi q)
  | .correction bi q => Math.Fragments.correction x (halfBase w bi q)
  | .output bi q => Math.Fragments.output x (halfBase w bi q)
  | .update bi q m => Math.Fragments.update x (halfBase w bi q) m
  | .nextState bi q m => Math.Fragments.nextState x (halfBase w bi q) m

/-- The form of one data register (the vocabulary of the register table; `r` is the index of
the register in its group, `e` selects the row `l / 4` or `l / 4 + 8`). -/
inductive Form where
  /-- A register `r` (0 to 3) of the matrix: a packed pair of bfloat16 payloads. -/
  | regA (M : Mat) (r : ℕ)
  /-- B register `r` (0 or 1) of the matrix: a packed pair of bfloat16 payloads. -/
  | regB (M : Mat) (r : ℕ)
  /-- Accumulator register `r` (0 to 3) of the matrix: an FP32 payload. -/
  | regC (M : Mat) (r : ℕ)
  /-- The narrowed accumulator registers `2 p` and `2 p + 1` packed into one register. -/
  | rowPair (M : Mat) (p : ℕ)
  /-- The narrowed accumulator register `r`: a bfloat16 payload in a 16-bit register. -/
  | narrowC (M : Mat) (r : ℕ)
  /-- Register `r` (0 to 3) of the block of `v` of value block `bi`, in the layout of an A
  operand: two bit patterns, or two payload zeros. -/
  | rawA (bi r : ℕ)
  /-- One element of `v`, at accumulator position `r` of a half: 16 bits. -/
  | vRaw16 (bi q r : ℕ)
  /-- The same, zero-extended to 32 bits. -/
  | vBitsZ (bi q r : ℕ)
  /-- The same, in the high half of a 32-bit word: it reads as the FP32 number. -/
  | vBitsH (bi q r : ℕ)
  /-- `v - u` at accumulator position `r` of a half. -/
  | diff (bi q r : ℕ)
  /-- The gate logit of row `l / 4 + 8 e`: its bit pattern zero-extended. -/
  | logitZ (e : ℕ)
  /-- The gate logit in the high half of a 32-bit word. -/
  | logitH (e : ℕ)
  /-- The logit times the constant of the gate. -/
  | logitK (e : ℕ)
  /-- Two to that power. -/
  | logitE (e : ℕ)
  /-- Plus one. -/
  | logitP (e : ℕ)
  /-- The gate strength of row `l / 4 + 8 e`. -/
  | gate (e : ℕ)
  /-- `g_total` of key feature `16 m + l / 4 + 8 e`. -/
  | decay (m e : ℕ)
  /-- The FP32 carry of key block `m`, value block `bi`, half `q`, accumulator register `r`,
  before its fused multiply-add of the tile. -/
  | carry (m bi q r : ℕ)
  deriving Repr
@[expose] section
deriving instance DecidableEq for Form
end

/-- The real number of the element of `v` at accumulator position `r` of the half `(bi, q)`. -/
@[expose]
def vAt (x : Inputs) (w l bi q r : ℕ) : ℝ := x.value (cRow l r) (halfBase w bi q + cCol l r)

/-- The gate logit of the row `l / 4 + 8 e` of lane `l`. -/
@[expose]
def logitAt (x : Inputs) (l e : ℕ) : ℝ := x.logit (l / 4 + 8 * e)

/-- **What a form denotes.** `f.Holds x w l v`: the value `v` is the content the form `f`
describes, in lane `l` of warp `w`, for the arrays `x` of the tile. -/
@[expose]
def Form.Holds (x : Inputs) (w l : ℕ) : Form → Value → Prop
  | .regA M r, v => v = WarpMatrix.regA (M.eval x w) l r
  | .regB M r, v => v = WarpMatrix.regB (M.eval x w) l r
  | .regC M r, v => v = WarpMatrix.regC (M.eval x w) l r
  | .rowPair M p, v => v = bf16Pair (Math.Fragments.rowPair (M.eval x w) p l 0)
      (Math.Fragments.rowPair (M.eval x w) p l 1)
  | .narrowC M r, v => v = .float .bf16 (M.eval x w (cRow l r) (cCol l r))
  | .rawA bi r, v =>
      RawPair v (x.value (aRow l r) (halfBase w bi 0 + aCol l r 0))
        (x.value (aRow l r) (halfBase w bi 0 + aCol l r 1))
  | .vRaw16 bi q r, v => Bf16Of v (vAt x w l bi q r)
  | .vBitsZ bi q r, v => ∃ n < 65536, ∃ y : ℚ, v = .bits 32 (BitVec.ofNat 64 n) ∧
      FloatFmt.bf16.decode n = some y ∧ (y : ℝ) = vAt x w l bi q r
  | .vBitsH bi q r, v => v.bytes = 4 ∧ valFloat .f32 v = .ok (vAt x w l bi q r)
  | .diff bi q r, v => v = .float .f32 (vAt x w l bi q r -
      Math.Fragments.project x.decayedKey x.copy (halfBase w bi q) 8 (cRow l r) (cCol l r))
  | .logitZ e, v => ∃ n < 65536, ∃ y : ℚ, v = .bits 32 (BitVec.ofNat 64 n) ∧
      FloatFmt.bf16.decode n = some y ∧ (y : ℝ) = logitAt x l e
  | .logitH e, v => v.bytes = 4 ∧ valFloat .f32 v = .ok (logitAt x l e)
  | .logitK e, v => v = .float .f32 (logitAt x l e * ((multiplier : ℚ) : ℝ))
  | .logitE e, v => v = .float .f32 (Real.rpow 2 (logitAt x l e * ((multiplier : ℚ) : ℝ)))
  | .logitP e, v => v = .float .f32 (Real.rpow 2 (logitAt x l e * ((multiplier : ℚ) : ℝ)) + 1)
  | .gate e, v => v = .float .f32 (Math.Fragments.gate x (l / 4 + 8 * e))
  | .decay m e, v => v = .float .f32 (x.totalDecay (16 * m + l / 4 + 8 * e))
  | .carry m bi q r, v =>
      v = .float .f32 (x.carry (16 * m + cRow l r) (halfBase w bi q + cCol l r))

/-- The forms of 32-bit registers (every form but the two of 16-bit registers). -/
@[expose]
def Form.wide : Form → Bool
  | .narrowC .. | .vRaw16 .. => false
  | _ => true

/-- **The kind half of a form**: a 32-bit register that satisfies its form holds four bytes, so
a matrix instruction can take it as a source and a pack or a store never faults on it. -/
theorem Form.bytes {x : Inputs} {w l : ℕ} {f : Form} {v : Value} (h : f.Holds x w l v)
    (hw : f.wide = true) : v.bytes = 4 := by
  cases f <;> simp only [Form.wide, Bool.false_eq_true] at hw <;>
    simp only [Form.Holds] at h
  case regA => rw [h]; rfl
  case regB => rw [h]; rfl
  case regC => rw [h]; rfl
  case rowPair => rw [h]; rfl
  case rawA => exact h.1
  case vBitsZ => obtain ⟨n, -, y, rfl, -⟩ := h; rfl
  case vBitsH => exact h.1
  case diff => rw [h]; rfl
  case logitZ => obtain ⟨n, -, y, rfl, -⟩ := h; rfl
  case logitH => exact h.1
  case logitK => rw [h]; rfl
  case logitE => rw [h]; rfl
  case logitP => rw [h]; rfl
  case gate => rw [h]; rfl
  case decay => rw [h]; rfl
  case carry => rw [h]; rfl

/-! ## Tables -/

/-- The registers live at a program point, each with its form, in ascending register order. -/
abbrev Table := List (ℕ × Form)

/-- The slot file `val` satisfies the table: every listed register holds what its form
denotes. -/
@[expose]
def Table.Holds (T : Table) (x : Inputs) (w l : ℕ) (val : ℕ → Value) : Prop :=
  ∀ p ∈ T, p.2.Holds x w l (val p.1)

/-- The table lists register `r` with form `f` (a Boolean check on literal tables). -/
@[expose]
def Table.has (T : Table) (r : ℕ) (f : Form) : Bool := T.any fun p => p.1 == r && decide (p.2 = f)

/-- A listed register holds its form. -/
theorem Table.Holds.get {T : Table} {x : Inputs} {w l : ℕ} {val : ℕ → Value}
    (h : T.Holds x w l val) {r : ℕ} {f : Form} (hm : T.has r f = true) : f.Holds x w l (val r) := by
  obtain ⟨p, hp, hq⟩ := List.any_eq_true.mp hm
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
  have := h p hp
  rwa [hq.1, hq.2] at this

/-- Every entry of `T'` is an entry of `N` (the registers an event writes, with their new
forms) or, when `N` does not list its register, an entry of `T`: one pass over `T'` and `T`,
which are in ascending register order (`N` is short). -/
@[expose]
def Table.sub : Table → Table → Table → Bool
  | [], _, _ => true
  | p :: T', T, N =>
    bif N.any fun q => q.1 == p.1 then decide (p ∈ N) && Table.sub T' T N
    else match T.dropWhile fun q => Nat.blt q.1 p.1 with
      | [] => false
      | q :: T2 => decide (q = p) && Table.sub T' T2 N

theorem Table.mem_of_sub : ∀ {T' T N : Table}, Table.sub T' T N = true →
    ∀ p ∈ T', p ∈ N ∨ (p.1 ∉ N.map Prod.fst ∧ p ∈ T)
  | [], _, _, _, p, hp => by cases hp
  | p0 :: T', T, N, h, p, hp => by
    simp only [Table.sub] at h
    cases hc : N.any fun q => q.1 == p0.1
    · rw [hc, Bool.cond_false] at h
      have hk : p0.1 ∉ N.map Prod.fst := fun hm => by
        obtain ⟨q, hq, hq1⟩ := List.mem_map.mp hm
        have : (N.any fun q => q.1 == p0.1) = true :=
          List.any_eq_true.mpr ⟨q, hq, by simpa using hq1⟩
        rw [hc] at this
        cases this
      cases hd : T.dropWhile (fun q => Nat.blt q.1 p0.1) with
      | nil => rw [hd] at h; cases h
      | cons q T2 =>
        rw [hd] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have hsuf : (q :: T2) <:+ T := hd ▸ List.dropWhile_suffix _
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact .inr ⟨hk, hsuf.subset (by rw [h.1]; exact List.mem_cons_self)⟩
        · exact (Table.mem_of_sub h.2 p hp').imp_right fun hm =>
            ⟨hm.1, hsuf.subset (List.mem_cons_of_mem _ hm.2)⟩
    · rw [hc, Bool.cond_true] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact .inl h.1
      · exact Table.mem_of_sub h.2 p hp'

/-- **A table across an event.** The event writes the values `vs` to the distinct registers
`ds` of the slot file `val`; `fs` are the forms of these registers afterwards. The new table
`T'` holds when each of its entries is one of the written registers with its new form, or an
entry of the old table `T` at a register that is not written (`hsub`, a Boolean check), and the
written values satisfy the new forms (`hnew`). -/
theorem Table.step {T T' : Table} {x : Inputs} {w l : ℕ} {val : ℕ → Value} {ds : List ℕ}
    {fs : List Form} {vs : List Value} (hnd : ds.Nodup) (hf : ds.length = fs.length)
    (hv : ds.length = vs.length) (hT : T.Holds x w l val)
    (hsub : Table.sub T' T (ds.zip fs) = true)
    (hnew : ∀ r (h : r < ds.length), (fs[r]'(hf ▸ h)).Holds x w l (vs[r]'(hv ▸ h))) :
    T'.Holds x w l (valueEx val (ds.zip vs)) := by
  intro p hp
  have hkeys : (ds.zip vs).map Prod.fst = ds := List.map_fst_zip (by omega)
  rcases Table.mem_of_sub hsub p hp with h | ⟨hk, h⟩
  · obtain ⟨r, hr, hpr⟩ := List.getElem_of_mem h
    rw [List.length_zip, ← hf, Nat.min_self] at hr
    have hp' : p = (ds[r], fs[r]'(hf ▸ hr)) := by rw [← hpr, List.getElem_zip]
    have hq : (ds[r], vs[r]'(hv ▸ hr)) ∈ ds.zip vs := by
      rw [← List.getElem_zip (i := r) (h := by rw [List.length_zip, ← hv, Nat.min_self]; exact hr)]
      exact List.getElem_mem _
    have hval := Thread.valueEx_of_mem (by rw [hkeys]; exact hnd) hq val
    rw [hp']
    change (fs[r]'(hf ▸ hr)).Holds x w l (valueEx val (ds.zip vs) ds[r])
    rw [hval]
    exact hnew r hr
  · have hk' : p.1 ∉ (ds.zip vs).map Prod.fst := by
      rw [hkeys]
      rwa [List.map_fst_zip (by omega)] at hk
    rw [Thread.valueEx_of_not_mem hk']
    exact hT p h

/-- A table on a smaller table: the same slot file. -/
theorem Table.weaken {T T' : Table} {x : Inputs} {w l : ℕ} {val : ℕ → Value}
    (hT : T.Holds x w l val) (hsub : Table.sub T' T [] = true) : T'.Holds x w l val := by
  intro p hp
  rcases Table.mem_of_sub hsub p hp with h | h
  · cases h
  · exact hT p h.2

end

end PTX.Kernels.FlashKdaFwd.Proof.Values

end

public section

/-!
# Form-level rules of the scalar instructions of a tile

Between the matrix instructions of a tile, every lane (one of the 32 threads of a warp) works on
single registers: it widens the raw bfloat16 inputs to binary32, evaluates the gate, computes
`(v - u) * beta`, narrows and packs accumulator registers, and updates the carried state with a
fused multiply-add. This file states each of these instructions in the vocabulary of
`Proof/Values/Forms.lean`, so that the generated register tables can be carried across them
without looking at machine values.

## The words used here

* `x : Inputs` holds the real arrays of the tile, `w` is the number of the warp and `l` the
  lane. A `Form` is the description the register table gives a data register, and
  `f.Holds x w l v` says that the value `v` is what the form `f` denotes in lane `l` of warp
  `w`.
* An *outcome function* maps the values of the source registers of one instruction to an
  `Exec Value`: `.ok u` when the instruction writes the value `u`, `.error …` when the thread
  faults there. The outcome functions of this kernel are those of `Proof/Thread/Rules.lean`
  (`Rules.shlKE`, `Rules.mulKE`, `Rules.addKE`, `Rules.rcpFE`, `Rules.zext16E`,
  `Rules.narrowE`, `Rules.pack32E`, `Rules.fmaE`) and of the library (`subE`, `mulE`, `ex2E`,
  `unpackE`).
* `okVal (.bits 32 0) E` is the value of the outcome `E`, and the 32-bit word zero where `E` is
  a fault. The generated run tables write the content of a destination register this way.
* The kernel's assumptions read a binary32 payload `.float .f32 y` as the real number `y`, and
  the floating instructions compute the exact real result on such numbers (the `_fin` lemmas of
  the outcome functions). So every rule below is an equation between real numbers, up to the
  position of the element in the lane's registers.
* Indices: `e` (0 or 1) selects the row `l / 4 + 8 * e` of the tile; `bi` (0 or 1) is the value
  block of the warp and `q` (0 or 1) the half of that block, eight value channels starting at
  `halfBase w bi q`; `r` is the index of a register in its group of four; `m` is a key block;
  `M : Mat` names a real matrix of the tile and `p` (0 or 1) a pair of accumulator registers.
  Accumulator register `r` of lane `l` holds the entry in row `cRow l r = l / 4 + 8 * (r / 2)`
  and column `cCol l r = 2 * (l % 4) + r % 2` of a 16 × 8 matrix.

## The rules

Every rule has the same two parts: the outcome function does not fault on values of the input
forms, and its value satisfies the output form.

| rule | instruction | input forms | output form |
| --- | --- | --- | --- |
| `shl_logit` | `shl.b32 …, 16` | `logitZ e` | `logitH e` |
| `mulK` | `mul.ftz.f32 …, 0fBFB8AA3B` | `logitH e` | `logitK e` |
| `ex2` | `ex2.approx.ftz.f32` | `logitK e` | `logitE e` |
| `addK` | `add.ftz.f32 …, 0f3F800000` | `logitE e` | `logitP e` |
| `rcp` | `rcp.approx.ftz.f32` | `logitP e` | `gate e` |
| `unpack` | `mov.b32 {lo, hi}, …` | `rawA bi r` | two `vRaw16 bi (r / 2) …` |
| `zext` | `cvt.u32.u16` | `vRaw16 bi q r` | `vBitsZ bi q r` |
| `shl_v` | `shl.b32 …, 16` | `vBitsZ bi q r` | `vBitsH bi q r` |
| `sub` | `sub.ftz.f32` | `vBitsH bi q r`, `regC (project kd bi q 8) r` | `diff bi q r` |
| `mul` | `mul.ftz.f32` | `gate (r / 2)`, `diff bi q r` | `regC (residual bi q) r` |
| `narrow` | `cvt.rn.bf16.f32` | `regC M r` | `narrowC M r` |
| `pack` | `mov.b32 …, {lo, hi}` | `narrowC M (2 p)`, `narrowC M (2 p + 1)` | `rowPair M p` |
| `fma` | `fma.rn.ftz.f32` | `carry m bi q r`, `decay m (r / 2)`, `regC (update bi q m) r` | … |

The output form of `fma` is `regC (nextState bi q m) r`. The constants `0fBFB8AA3B` and
`0f3F800000` are the 32-bit patterns `3216550459` and `1065353216` of the numbers
`Recurrence.multiplier` and `1` (`valFloat_gateMultiplier`, `valFloat_gateOne`).
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values.Fx
open PTX PTX.Proof PTX.PCC PTX.WarpMatrix PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Math.Fragments
open PTX.Kernels.FlashKdaFwd.Recurrence (multiplier)

noncomputable section

variable {x : Inputs} {w l : ℕ}

/-! ### The gate -/

/-- **`shl.b32 …, 16` of a gate logit.** The register holds the 32-bit word of a finite bfloat16
pattern, and a bfloat16 pattern is the upper half of the binary32 pattern of the same number
(`shlKE_16_word`), so the shifted word reads as the logit. -/
theorem shl_logit {e : ℕ} {v : Value} (h : (Form.logitZ e).Holds x w l v) :
    (∃ u, Rules.shlKE 16 [v] = .ok u) ∧
      (Form.logitH e).Holds x w l (okVal (.bits 32 0) (Rules.shlKE 16 [v])) := by
  simp only [Form.Holds] at h
  obtain ⟨n, hn, y, rfl, hy, hxy⟩ := h
  obtain ⟨z, hs, hb, hv⟩ := shlKE_16_word hn hy hxy
  exact ⟨⟨z, hs⟩, by rw [okVal_of_ok hs]; exact ⟨hb, hv⟩⟩

/-- **`mul.ftz.f32 …, 0fBFB8AA3B` of a gate logit.** The constant is the number
`Recurrence.multiplier`, and the product of two numbers is exact (`mulKE_gateMultiplier`). -/
theorem mulK {e : ℕ} {v : Value} (h : (Form.logitH e).Holds x w l v) :
    (∃ u, Rules.mulKE 3216550459 [v] = .ok u) ∧
      (Form.logitK e).Holds x w l (okVal (.bits 32 0) (Rules.mulKE 3216550459 [v])) := by
  have hE := mulKE_gateMultiplier h.2
  exact ⟨⟨_, hE⟩, by rw [okVal_of_ok hE]; rfl⟩

/-- **`ex2.approx.ftz.f32` of the scaled logit.** The kernel's assumptions read the approximate
power of two of a number as the exact one (`ex2E_fin`). -/
theorem ex2 {e : ℕ} {v : Value} (h : (Form.logitK e).Holds x w l v) :
    (∃ u, ex2E true v = .ok u) ∧
      (Form.logitE e).Holds x w l (okVal (.bits 32 0) (ex2E true v)) := by
  have hv : v = .float .f32 (logitAt x l e * ((multiplier : ℚ) : ℝ)) := h
  have hE := ex2E_fin (fz := true) (va := v) (x := logitAt x l e * ((multiplier : ℚ) : ℝ))
    (by rw [hv]; rfl)
  exact ⟨⟨_, hE⟩, by rw [okVal_of_ok hE]; rfl⟩

/-- **`add.ftz.f32 …, 0f3F800000` of the power of two.** The constant is the number `1`, and
the sum of two numbers is exact (`addKE_gateOne`). -/
theorem addK {e : ℕ} {v : Value} (h : (Form.logitE e).Holds x w l v) :
    (∃ u, Rules.addKE 1065353216 [v] = .ok u) ∧
      (Form.logitP e).Holds x w l (okVal (.bits 32 0) (Rules.addKE 1065353216 [v])) := by
  have hv : v = .float .f32 (Real.rpow 2 (logitAt x l e * ((multiplier : ℚ) : ℝ))) := h
  have hE := addKE_gateOne (va := v)
    (x := Real.rpow 2 (logitAt x l e * ((multiplier : ℚ) : ℝ))) (by rw [hv]; rfl)
  exact ⟨⟨_, hE⟩, by rw [okVal_of_ok hE]; rfl⟩

/-- **`rcp.approx.ftz.f32` of the denominator of the gate.** The operand is `2 ^ y + 1`, which
is positive (`gate_ne_zero`), so the reciprocal does not fault, and the assumptions read it as
the exact reciprocal (`Rules.rcpFE_fin`): the gate strength of the row, `Math.Fragments.gate`. -/
theorem rcp {e : ℕ} {v : Value} (h : (Form.logitP e).Holds x w l v) :
    (∃ u, Rules.rcpFE [v] = .ok u) ∧
      (Form.gate e).Holds x w l (okVal (.bits 32 0) (Rules.rcpFE [v])) := by
  have hv : v = .float .f32 (Real.rpow 2 (logitAt x l e * ((multiplier : ℚ) : ℝ)) + 1) := h
  have hE := Rules.rcpFE_fin (va := v)
    (x := Real.rpow 2 (logitAt x l e * ((multiplier : ℚ) : ℝ)) + 1) (by rw [hv]; rfl)
    (gate_ne_zero _)
  exact ⟨⟨_, hE⟩, by rw [okVal_of_ok hE]; rfl⟩

/-! ### The values `v` and the residual -/

-- The bounds `hl` and `hr` are the ranges in which the register table uses this rule; the index
-- identity holds for all lanes and registers, so the proof does not read them.
set_option linter.unusedVariables false in
/-- **`mov.b32 {lo, hi}, r` of a register of the block of `v`.** The block of `v` is loaded in
the layout of an A operand; half `i` of its register `r` is the element that accumulator
register `2 * (r % 2) + i` of the half `r / 2` of the value block holds (`aRow_cRow`,
`aCol_cCol` and `halfBase_add` of `Math/FragmentsLayout.lean`). The split itself is
`RawPair.unpack` and `RawPair.split`. -/
theorem unpack {bi r q r' : ℕ} {v : Value} (hl : l < 32) (hr : r < 4) (hq : q = r / 2)
    (hr' : r' = 2 * (r % 2)) (h : (Form.rawA bi r).Holds x w l v) :
    (∃ p, unpackE 32 v = .ok p) ∧ (Form.vRaw16 bi q r').Holds x w l (splitValue 32 v).1 ∧
      (Form.vRaw16 bi q (r' + 1)).Holds x w l (splitValue 32 v).2 := by
  subst hq hr'
  have hix : ∀ i < 2, x.value (aRow l r) (halfBase w bi 0 + aCol l r i) =
      vAt x w l bi (r / 2) (2 * (r % 2) + i) := fun i hi => by
    rw [vAt, ← aRow_cRow l r hi, ← halfBase_add w bi (r / 2), aCol_cCol l r hi]
    congr 1
    omega
  have hp : RawPair v (vAt x w l bi (r / 2) (2 * (r % 2) + 0))
      (vAt x w l bi (r / 2) (2 * (r % 2) + 1)) := by
    rw [← hix 0 (by omega), ← hix 1 (by omega)]; exact h
  exact ⟨⟨_, hp.unpack⟩, hp.split⟩

/-- **`cvt.u32.u16` of an element of `v`.** The 16 bits of the register are a finite bfloat16
pattern, and the zero-extension writes the 32-bit word of that pattern (`Bf16Of.zext16`). -/
theorem zext {bi q r : ℕ} {v : Value} (h : (Form.vRaw16 bi q r).Holds x w l v) :
    (∃ u, Rules.zext16E [v] = .ok u) ∧
      (Form.vBitsZ bi q r).Holds x w l (okVal (.bits 32 0) (Rules.zext16E [v])) := by
  obtain ⟨n, hn, y, hz, hy, hxy⟩ := Bf16Of.zext16 (show Bf16Of v (vAt x w l bi q r) from h)
  exact ⟨⟨_, hz⟩, by rw [okVal_of_ok hz]; exact ⟨n, hn, y, rfl, hy, hxy⟩⟩

/-- **`shl.b32 …, 16` of an element of `v`.** As for the gate logit (`shl_logit`): the shifted
word of a finite bfloat16 pattern reads as the binary32 number of the pattern. -/
theorem shl_v {bi q r : ℕ} {v : Value} (h : (Form.vBitsZ bi q r).Holds x w l v) :
    (∃ u, Rules.shlKE 16 [v] = .ok u) ∧
      (Form.vBitsH bi q r).Holds x w l (okVal (.bits 32 0) (Rules.shlKE 16 [v])) := by
  simp only [Form.Holds] at h
  obtain ⟨n, hn, y, rfl, hy, hxy⟩ := h
  obtain ⟨z, hs, hb, hv⟩ := shlKE_16_word hn hy hxy
  exact ⟨⟨z, hs⟩, by rw [okVal_of_ok hs]; exact ⟨hb, hv⟩⟩

/-- **`sub.ftz.f32`: `v - u`.** The first operand reads as the element of `v`, the second is the
accumulator `u = k_decayed · S` after its eight key blocks at the same position, and the
difference of two numbers is exact (`subE_fin`). -/
theorem sub {bi q r : ℕ} {a b : Value} (ha : (Form.vBitsH bi q r).Holds x w l a)
    (hb : (Form.regC (.project .kd bi q 8) r).Holds x w l b) :
    (∃ u, subE true a b = .ok u) ∧
      (Form.diff bi q r).Holds x w l (okVal (.bits 32 0) (subE true a b)) := by
  have hb' : b = .float .f32
      (project x.decayedKey x.copy (halfBase w bi q) 8 (cRow l r) (cCol l r)) := hb
  have hE := subE_fin (fz := true) (vb := b)
    (y := project x.decayedKey x.copy (halfBase w bi q) 8 (cRow l r) (cCol l r)) ha.2
    (by rw [hb']; rfl)
  exact ⟨⟨_, hE⟩, by rw [okVal_of_ok hE]; rfl⟩

/-- **`mul.ftz.f32`: `beta * (v - u)`.** Accumulator register `r` holds an entry of the row
`l / 4 + 8 * (r / 2)`, so its gate is the one of `e = r / 2`; the product of two numbers is
exact (`mulE_fin`) and is the entry of `Math.Fragments.residual`. -/
theorem mul {bi q r e : ℕ} {a b : Value} (he : e = r / 2) (ha : (Form.gate e).Holds x w l a)
    (hb : (Form.diff bi q r).Holds x w l b) :
    (∃ u, mulE true a b = .ok u) ∧
      (Form.regC (.residual bi q) r).Holds x w l (okVal (.bits 32 0) (mulE true a b)) := by
  subst he
  have ha' : a = .float .f32 (gate x (l / 4 + 8 * (r / 2))) := ha
  have hb' : b = .float .f32 (vAt x w l bi q r -
      project x.decayedKey x.copy (halfBase w bi q) 8 (cRow l r) (cCol l r)) := hb
  have hE := mulE_fin (fz := true) (va := a) (vb := b) (x := gate x (l / 4 + 8 * (r / 2)))
    (y := vAt x w l bi q r -
      project x.decayedKey x.copy (halfBase w bi q) 8 (cRow l r) (cCol l r))
    (by rw [ha']; rfl) (by rw [hb']; rfl)
  exact ⟨⟨_, hE⟩, by rw [okVal_of_ok hE]; rfl⟩

/-! ### Narrowing, packing and the state update -/

/-- **`cvt.rn.bf16.f32` of an accumulator register.** The kernel rule `narrow` reads the
conversion of a number as the bfloat16 payload of the same number (`Rules.narrowE_fin`). -/
theorem narrow {M : Mat} {r : ℕ} {v : Value} (h : (Form.regC M r).Holds x w l v) :
    (∃ u, Rules.narrowE [v] = .ok u) ∧
      (Form.narrowC M r).Holds x w l (okVal (.bits 32 0) (Rules.narrowE [v])) := by
  have hv : v = .float .f32 (M.eval x w (cRow l r) (cCol l r)) := h
  have hE := Rules.narrowE_fin (v := v) (x := M.eval x w (cRow l r) (cCol l r))
    (by rw [hv]; rfl)
  exact ⟨⟨_, hE⟩, by rw [okVal_of_ok hE]; rfl⟩

/-- **`mov.b32 d, {lo, hi}` of two narrowed accumulator registers.** Two bfloat16 payloads have
two bytes each, so the pack succeeds with their pair (`Rules.pack32E_bf16`), which is the
content `Math.Fragments.rowPair` describes for the registers `2 * p` and `2 * p + 1`. -/
theorem pack {M : Mat} {p : ℕ} {a b : Value} (ha : (Form.narrowC M (2 * p)).Holds x w l a)
    (hb : (Form.narrowC M (2 * p + 1)).Holds x w l b) :
    (∃ u, Rules.pack32E [a, b] = .ok u) ∧
      (Form.rowPair M p).Holds x w l (okVal (.bits 32 0) (Rules.pack32E [a, b])) := by
  have ha' : a = .float .bf16 (M.eval x w (cRow l (2 * p)) (cCol l (2 * p))) := ha
  have hb' : b = .float .bf16 (M.eval x w (cRow l (2 * p + 1)) (cCol l (2 * p + 1))) := hb
  subst ha' hb'
  have hE := Rules.pack32E_bf16 (M.eval x w (cRow l (2 * p)) (cCol l (2 * p)))
    (M.eval x w (cRow l (2 * p + 1)) (cCol l (2 * p + 1)))
  exact ⟨⟨_, hE⟩, by rw [okVal_of_ok hE]; rfl⟩

/-- **`fma.rn.ftz.f32`: `carry * g_total + acc`.** Accumulator register `r` holds an entry of
the row `l / 4 + 8 * (r / 2)`, so the decay of key feature `16 * m + l / 4 + 8 * e` with
`e = r / 2` is the one of the carry's key feature `16 * m + cRow l r`; the fused multiply-add of
three numbers is exact (`Rules.fmaE_fin`) and is the entry of `Math.Fragments.nextState`. -/
theorem fma {m bi q r e : ℕ} {a b c : Value} (he : e = r / 2)
    (ha : (Form.carry m bi q r).Holds x w l a) (hb : (Form.decay m e).Holds x w l b)
    (hc : (Form.regC (.update bi q m) r).Holds x w l c) :
    (∃ u, Rules.fmaE [a, b, c] = .ok u) ∧
      (Form.regC (.nextState bi q m) r).Holds x w l
        (okVal (.bits 32 0) (Rules.fmaE [a, b, c])) := by
  subst he
  have hrow : 16 * m + l / 4 + 8 * (r / 2) = 16 * m + cRow l r := by unfold cRow; omega
  have ha' : a = .float .f32 (x.carry (16 * m + cRow l r) (halfBase w bi q + cCol l r)) := ha
  have hb' : b = .float .f32 (x.totalDecay (16 * m + cRow l r)) := by rw [← hrow]; exact hb
  have hc' : c = .float .f32 (update x (halfBase w bi q) m (cRow l r) (cCol l r)) := hc
  have hE := Rules.fmaE_fin (va := a) (vb := b) (vc := c)
    (x := x.carry (16 * m + cRow l r) (halfBase w bi q + cCol l r))
    (y := x.totalDecay (16 * m + cRow l r))
    (z := update x (halfBase w bi q) m (cRow l r) (cCol l r))
    (by rw [ha']; rfl) (by rw [hb']; rfl) (by rw [hc']; rfl)
  exact ⟨⟨_, hE⟩, by rw [okVal_of_ok hE]; rfl⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Values.Fx

end

end

section

public section

/-!
# The matrix loads of a tile: what the rows hold and what the registers receive

An `ldmatrix` of a compute warp reads sixteen-byte rows of shared memory: lane `8 q + i` reads
row `i` of the 8 × 8 matrix `q` (`q` is 0 to 3), eight 16-bit elements. `LoadSrc` names what the
44 loads of a tile read, in the notation of `Math/FragmentsLayout.lean`:

* `tilesA M`: the four tiles of an A operand `M` (a block of `k_decayed` or `q_decayed`, `INV`,
  `Mqk`), bfloat16 payloads;
* `state bi m`: the rows of `state_acc` of key block `m` for the value block `bi` of the warp,
  bfloat16 payloads (two B operands, one per half);
* `restored m`: the tiles of key block `m` of `k_restored`, loaded with the transposing form;
* `values bi`: the block of `v` of value block `bi`: bit patterns, or payload zeros where the
  tensor load was out of bounds. Its registers are not payloads; only its forms are stated here.

For a source of payloads: `LoadSrc.row` is the row a lane reads, `LoadSrc.vals` the four values
its destination registers receive, `LoadSrc.forms` the forms of these registers, and
`LoadSrc.forms_hold` says the values satisfy the forms. `LoadSrc.recv`, `LoadSrc.vals_ok` state
what the lane receives when every lane contributes its row, and what the machine records.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values
open PTX PTX.PCC PTX.WarpMatrix
open PTX.Kernels.FlashKdaFwd.Math.Fragments

noncomputable section

/-- What an `ldmatrix` of the tile loop reads. -/
inductive LoadSrc where
  /-- The four 8 × 8 tiles of the A operand `M`. -/
  | tilesA (M : Mat)
  /-- The rows of `state_acc` of key block `m` and value block `bi`. -/
  | state (bi m : ℕ)
  /-- The tiles of key block `m` of `k_restored` (transposing load). -/
  | restored (m : ℕ)
  /-- The block of `v` of value block `bi` (bit patterns). -/
  | values (bi : ℕ)
  deriving Repr
@[expose] section
deriving instance DecidableEq for LoadSrc
end

/-- The load is the transposing form `ldmatrix … .trans`. -/
@[expose]
def LoadSrc.trans : LoadSrc → Bool
  | .restored _ => true
  | _ => false

/-- The rows hold bfloat16 payloads (every source but `v`). -/
@[expose]
def LoadSrc.payload : LoadSrc → Bool
  | .values _ => false
  | _ => true

/-- The four 8 × 8 matrices whose rows the lanes read (`0` for `v`, which is not a payload). -/
@[expose]
def LoadSrc.tiles (x : Inputs) (w : ℕ) : LoadSrc → ℕ → ℕ → ℕ → ℝ
  | .tilesA M => aTiles (M.eval x w)
  | .state bi m => stateTiles x.copy (halfBase w bi 0) m
  | .restored m => restoredTiles x.restoredKey m
  | .values _ => fun _ _ _ => 0

/-- The sixteen bytes of the row lane `l` reads. -/
@[expose]
def LoadSrc.row (x : Inputs) (w l : ℕ) (s : LoadSrc) : List (Option Byte) :=
  rowPart (matRows bf16Enc (s.tiles x w)) l

/-- The fragments the destination registers hold after the load. -/
@[expose]
def LoadSrc.frag (x : Inputs) (w : ℕ) (s : LoadSrc) : ℕ → ℕ → ℕ → ℝ :=
  toFrag (if s.trans then transposeMats (s.tiles x w) else s.tiles x w)

/-- The values of the four destination registers of lane `l` after the load. -/
@[expose]
def LoadSrc.vals (x : Inputs) (w l : ℕ) (s : LoadSrc) : List Value :=
  (List.range 4).map fun r => bf16Pair (s.frag x w l r 0) (s.frag x w l r 1)

/-- The forms of the four destination registers. -/
@[expose]
def LoadSrc.forms : LoadSrc → List Form
  | .tilesA M => [.regA M 0, .regA M 1, .regA M 2, .regA M 3]
  | .state bi m => [.regB (.stateBlock bi 0 m) 0, .regB (.stateBlock bi 0 m) 1,
      .regB (.stateBlock bi 1 m) 0, .regB (.stateBlock bi 1 m) 1]
  | .restored m => [.regA (.keyBlockT m) 0, .regA (.keyBlockT m) 1, .regA (.keyBlockT m) 2,
      .regA (.keyBlockT m) 3]
  | .values bi => [.rawA bi 0, .rawA bi 1, .rawA bi 2, .rawA bi 3]

theorem LoadSrc.forms_length (s : LoadSrc) : s.forms.length = 4 := by cases s <;> rfl

theorem LoadSrc.vals_length (x : Inputs) (w l : ℕ) (s : LoadSrc) : (s.vals x w l).length = 4 :=
  by simp [LoadSrc.vals]

/-- Every byte of a row of payloads is known. -/
theorem LoadSrc.row_all (x : Inputs) (w l : ℕ) (s : LoadSrc) :
    (s.row x w l).all Option.isSome = true := by
  simp [LoadSrc.row, rowPart, matRows, bf16Enc]

/-- **The destination registers of a load of payloads satisfy their forms**: the tiles of an A
operand give `regA`, the rows of the state give the B operands of the two halves
(`stateTiles_frag`), the transposed tiles of `k_restored` give `regA` of `keyBlockT`
(`restoredTiles_frag`). -/
theorem LoadSrc.forms_hold (x : Inputs) (w l : ℕ) (s : LoadSrc) (hs : s.payload = true)
    (r : ℕ) (h : r < 4) :
    (s.forms[r]'(by rw [s.forms_length]; exact h)).Holds x w l
      ((s.vals x w l)[r]'(by rw [s.vals_length]; exact h)) := by
  have hv : (s.vals x w l)[r]'(by rw [s.vals_length]; exact h) =
      bf16Pair (s.frag x w l r 0) (s.frag x w l r 1) := by
    simp [LoadSrc.vals]
  rw [hv]
  cases s with
  | tilesA M =>
    interval_cases r <;> rfl
  | state bi m =>
    have key : ∀ r hh, LoadSrc.frag x w (.state bi m) l r hh =
        stateBlock x.copy (halfBase w bi (r / 2)) m (bRow l (r % 2) hh) (bCol l) := by
      intro r hh
      change toFrag (stateTiles x.copy (halfBase w bi 0) m) l r hh = _
      rw [stateTiles_frag, halfBase_add]
    interval_cases r <;> simp only [LoadSrc.forms, List.getElem_cons_zero, List.getElem_cons_succ,
      Form.Holds, key] <;> rfl
  | restored m =>
    have key : ∀ r hh, LoadSrc.frag x w (.restored m) l r hh =
        keyBlockT x.restoredKey m (aRow l r) (aCol l r hh) := by
      intro r hh
      exact restoredTiles_frag x.restoredKey m l r hh
    interval_cases r <;> simp only [LoadSrc.forms, List.getElem_cons_zero, List.getElem_cons_succ,
      Form.Holds, key] <;> rfl
  | values bi => cases hs

/-- The register bytes a lane receives from a load whose lanes contribute the rows of `M`. -/
theorem regPart_ldByte (tr : Bool) (M : ℕ → ℕ → ℕ → ℝ) {l : ℕ} (hl : l < 32) :
    regPart (ldByte tr (matRows bf16Enc M)) l =
      regPart (fragRegs bf16Enc (toFrag (if tr then transposeMats M else M))) l := by
  refine List.map_congr_left fun k hk => ?_
  have hk' := List.mem_range.mp hk
  exact ldByte_matRows bf16Enc tr M hl (by omega)

/-- **What the machine records after a load of payloads**: the bytes lane `l` receives when the
lanes contribute the rows of the source rebuild into `LoadSrc.vals`. -/
theorem LoadSrc.vals_ok (x : Inputs) (w : ℕ) (s : LoadSrc) {l : ℕ} (hl : l < 32) :
    matrixVals 32 4 (regPart (ldByte s.trans (matRows bf16Enc (s.tiles x w))) l) =
      .ok (s.vals x w l) := by
  rw [regPart_ldByte s.trans _ hl]
  exact matrixVals_bf16 _ l

/-! ## The rows of `v` -/

/-- The token row of the tile that lane `l` reads in a load of a tile array: lane `8 q + i`
reads row `i` of matrix `q`, and the matrices `q` and `q + 1` hold the rows 0 to 7 and 8 to
15. -/
@[expose]
def rowOfLane (l : ℕ) : ℕ := l % 8 + 8 * (l / 8 % 2)

/-- **The row of `v` that lane `l` reads** (16 bytes: eight consecutive channels of one token
row of value block `bi`): the bytes of eight finite bfloat16 bit patterns that decode to the
values, or, for a token past the end of the array, the bytes of eight bfloat16 payload zeros
(then the values are zero). One row is one token, so the two cases never mix inside a row. -/
@[expose]
def VRow (x : Inputs) (w bi l : ℕ) (row : List (Option Byte)) : Prop :=
  (∃ n : ℕ → ℕ, (∀ j < 8, n j < 65536 ∧ ∃ y : ℚ, FloatFmt.bf16.decode (n j) = some y ∧
        (y : ℝ) = x.value (rowOfLane l) (halfBase w bi 0 + 8 * (l / 16) + j)) ∧
      row = (List.range 16).map fun k =>
        some ((Value.bits 16 (BitVec.ofNat 64 (n (k / 2)))).byteAt (k % 2))) ∨
  ((∀ j < 8, x.value (rowOfLane l) (halfBase w bi 0 + 8 * (l / 16) + j) = 0) ∧
      row = (List.range 16).map fun k => bf16Enc 0 (k % 2))

/-- **The row a lane holds between the two events of a load**: the row of the source, for a
source of payloads; a row of `v` otherwise. -/
@[expose]
def LoadSrc.RowOk (x : Inputs) (w l : ℕ) (s : LoadSrc) (row : List (Option Byte)) : Prop :=
  match s with
  | .values bi => VRow x w bi l row
  | s => row = s.row x w l

theorem LoadSrc.rowOk_payload {x : Inputs} {w l : ℕ} {s : LoadSrc} {row : List (Option Byte)}
    (hs : s.payload = true) : s.RowOk x w l row ↔ row = s.row x w l := by
  cases s <;> first | rfl | cases hs

/-- Every byte of a row of `v` is known. -/
theorem VRow.all {x : Inputs} {w bi l : ℕ} {row : List (Option Byte)} (h : VRow x w bi l row) :
    row.all Option.isSome = true := by
  rcases h with ⟨n, -, rfl⟩ | ⟨-, rfl⟩ <;> simp [bf16Enc]

/-- Every byte of the row a lane holds is known. -/
theorem LoadSrc.RowOk.all {x : Inputs} {w l : ℕ} {s : LoadSrc} {row : List (Option Byte)}
    (h : s.RowOk x w l row) : row.all Option.isSome = true := by
  cases s with
  | values bi => exact VRow.all h
  | tilesA M => have h' : row = _ := h; rw [h']; exact LoadSrc.row_all ..
  | state bi m => have h' : row = _ := h; rw [h']; exact LoadSrc.row_all ..
  | restored m => have h' : row = _ := h; rw [h']; exact LoadSrc.row_all ..

private theorem rows_get {rows : ℕ → ℕ → Option Byte} {s : ℕ} {row : List (Option Byte)}
    (h : rowPart rows s = row) {k : ℕ} (hk : k < 16) : rows s k = row[k]?.join := by
  rw [← h]
  exact (rowPart_get rows s hk).symm

/-- **The registers after the load of `v`.** When every lane contributes a row of `v`
(`VRow`), the bytes lane `l` receives rebuild into four values that satisfy the forms `rawA`:
each register holds two neighbouring elements of one token row, so it is a 32-bit word of two
bit patterns or the pair of two payload zeros (`RawPair`). -/
theorem raw_vals {x : Inputs} {w bi : ℕ} {rows : ℕ → ℕ → Option Byte}
    (hrows : ∀ s < 32, VRow x w bi s (rowPart rows s)) {l : ℕ} (hl : l < 32) :
    ∃ v0 v1 v2 v3, matrixVals 32 4 (regPart (ldByte false rows) l) = .ok [v0, v1, v2, v3] ∧
      (Form.rawA bi 0).Holds x w l v0 ∧ (Form.rawA bi 1).Holds x w l v1 ∧
      (Form.rawA bi 2).Holds x w l v2 ∧ (Form.rawA bi 3).Holds x w l v3 := by
  -- one register: the four bytes of elements `2 t` and `2 t + 1` of the row of lane `8 r + g`
  have key : ∀ r < 4, ∃ v, rebuild 3 [ldByte false rows l r 0, ldByte false rows l r 1,
      ldByte false rows l r 2, ldByte false rows l r 3] = .ok v ∧
      (Form.rawA bi r).Holds x w l v := by
    intro r hr
    have hs : 8 * r + l / 4 < 32 := by omega
    have e0 : rowOfLane (8 * r + l / 4) = aRow l r := by unfold rowOfLane aRow; omega
    have ec : ∀ h < 2, halfBase w bi 0 + 8 * ((8 * r + l / 4) / 16) + (2 * (l % 4) + h) =
        halfBase w bi 0 + aCol l r h := by
      intro h hh
      unfold aCol
      omega
    have hb : ∀ b < 4, ldByte false rows l r b = rows (8 * r + l / 4) (4 * (l % 4) + b) :=
      fun b _ => rfl
    rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
    rcases hrows _ hs with ⟨n, hn, hrow⟩ | ⟨hz, hrow⟩
    · have g : ∀ b < 4, rows (8 * r + l / 4) (4 * (l % 4) + b) =
          some ((Value.bits 16 (BitVec.ofNat 64 (n (2 * (l % 4) + b / 2)))).byteAt (b % 2)) := by
        intro b hb'
        rw [rows_get hrow (by omega)]
        simp only [List.getElem?_map, List.getElem?_range (by omega : 4 * (l % 4) + b < 16),
          Option.map_some, Option.join_some]
        rw [show (4 * (l % 4) + b) / 2 = 2 * (l % 4) + b / 2 by omega,
          show (4 * (l % 4) + b) % 2 = b % 2 by omega]
      rw [g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega)]
      obtain ⟨h0, y0, hy0, hx0⟩ := hn (2 * (l % 4) + 0) (by omega)
      obtain ⟨h1, y1, hy1, hx1⟩ := hn (2 * (l % 4) + 1) (by omega)
      obtain ⟨v, hv, hp⟩ := rebuild_rawPair_bits h0 h1 hy0 hy1 hx0 hx1
      refine ⟨v, hv, ?_⟩
      change RawPair v _ _
      rw [← e0, ← ec 0 (by omega), ← ec 1 (by omega)]
      exact hp
    · have g : ∀ b < 4, rows (8 * r + l / 4) (4 * (l % 4) + b) = bf16Enc 0 (b % 2) := by
        intro b hb'
        rw [rows_get hrow (by omega)]
        simp only [List.getElem?_map, List.getElem?_range (by omega : 4 * (l % 4) + b < 16),
          Option.map_some, Option.join_some]
        rw [show (4 * (l % 4) + b) % 2 = b % 2 by omega]
      rw [g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega)]
      obtain ⟨v, hv, hp⟩ := rebuild_rawPair_zeros
      refine ⟨v, hv, ?_⟩
      change RawPair v _ _
      rw [← e0, ← ec 0 (by omega), ← ec 1 (by omega), hz _ (by omega), hz _ (by omega)]
      exact hp
  obtain ⟨v0, r0, f0⟩ := key 0 (by omega)
  obtain ⟨v1, r1, f1⟩ := key 1 (by omega)
  obtain ⟨v2, r2, f2⟩ := key 2 (by omega)
  obtain ⟨v3, r3, f3⟩ := key 3 (by omega)
  exact ⟨v0, v1, v2, v3,
    matrixVals_x4.mpr ⟨by simp [regPart], _, _, _, _, rfl, r0, r1, r2, r3⟩, f0, f1, f2, f3⟩

/-! ## The matrix stores of a tile -/

/-- What an `stmatrix` of the tile loop writes: the output block of value block `bi` (to the
output stage), or the new state of key block `m` and value block `bi` (transposed, to
`state_acc`). Its four source registers pack the narrowed accumulators of the two halves. -/
inductive StoreSrc where
  | out (bi : ℕ)
  | state (bi m : ℕ)
  deriving Repr
@[expose] section
deriving instance DecidableEq for StoreSrc
end

/-- The store is the transposing form `stmatrix … .trans`. -/
@[expose]
def StoreSrc.trans : StoreSrc → Bool
  | .out _ => false
  | .state .. => true

/-- The matrix of half `q` that the store writes. -/
@[expose]
def StoreSrc.mat : StoreSrc → ℕ → Mat
  | .out bi, q => .output bi q
  | .state bi m, q => .nextState bi q m

/-- The fragments the four source registers hold. -/
@[expose]
def StoreSrc.frag (x : Inputs) (w : ℕ) (s : StoreSrc) : ℕ → ℕ → ℕ → ℝ :=
  pairFrag fun q => (s.mat q).eval x w

/-- The forms of the four source registers. -/
@[expose]
def StoreSrc.forms (s : StoreSrc) : List Form :=
  [.rowPair (s.mat 0) 0, .rowPair (s.mat 0) 1, .rowPair (s.mat 1) 0, .rowPair (s.mat 1) 1]

/-- The sixteen bytes lane `l` receives from the store and writes to its row. -/
@[expose]
def StoreSrc.row (x : Inputs) (w l : ℕ) (s : StoreSrc) : List (Option Byte) :=
  rowPart (matRows bf16Enc
    (if s.trans then transposeMats (ofFrag (s.frag x w)) else ofFrag (s.frag x w))) l

theorem StoreSrc.row_all (x : Inputs) (w l : ℕ) (s : StoreSrc) :
    (s.row x w l).all Option.isSome = true := by
  simp [StoreSrc.row, rowPart, matRows, bf16Enc]

theorem StoreSrc.row_length (x : Inputs) (w l : ℕ) (s : StoreSrc) :
    (s.row x w l).length = 16 := by
  simp [StoreSrc.row, rowPart]

/-- Source registers that satisfy the forms of the store contribute the register bytes of its
fragments. -/
theorem StoreSrc.own {x : Inputs} {w l : ℕ} (s : StoreSrc) {v0 v1 v2 v3 : Value}
    (h0 : (Form.rowPair (s.mat 0) 0).Holds x w l v0)
    (h1 : (Form.rowPair (s.mat 0) 1).Holds x w l v1)
    (h2 : (Form.rowPair (s.mat 1) 0).Holds x w l v2)
    (h3 : (Form.rowPair (s.mat 1) 1).Holds x w l v3) :
    ownBytes [v0, v1, v2, v3] = regPart (fragRegs bf16Enc (s.frag x w)) l := by
  have e0 : v0 = _ := h0
  have e1 : v1 = _ := h1
  have e2 : v2 = _ := h2
  have e3 : v3 = _ := h3
  rw [e0, e1, e2, e3, ← ownBytes_bf16]
  rfl

/-- What a lane receives from a store whose lanes contribute the register bytes of the
fragments: its row. -/
theorem StoreSrc.recv (x : Inputs) (w l : ℕ) (s : StoreSrc) :
    rowPart (stByte s.trans (fragRegs bf16Enc (s.frag x w))) l = s.row x w l :=
  List.map_congr_left fun k _ => stByte_fragRegs bf16Enc s.trans (s.frag x w) l k

/-! ## `movmatrix` of a packed accumulator register -/

/-- A register with the form `rowPair M p` contributes the register bytes of the tile of rows
`8 p` to `8 p + 7` of `M`. -/
theorem rowPair_own {x : Inputs} {w l : ℕ} {M : Mat} {p : ℕ} {v : Value}
    (h : (Form.rowPair M p).Holds x w l v) :
    ownBytes [v] = reg1Part (fragReg1 bf16Enc (toFrag1 (rowTile (M.eval x w) p))) l := by
  have e : v = _ := h
  rw [e, rowPair_eq _ _ _ (by omega : 0 < 2), rowPair_eq _ _ _ (by omega : 1 < 2)]
  exact ownBytes_bf16_one (toFrag1 (rowTile (M.eval x w) p)) l

/-- **The value after `movmatrix` of a packed accumulator register**: the bytes lane `l`
receives rebuild into B register `p` of the matrix. -/
theorem mov_vals (x : Inputs) (w : ℕ) (M : Mat) (p : ℕ) {l : ℕ} (hl : l < 32) :
    matrixVals 32 1 (reg1Part (movByte (fragReg1 bf16Enc
      (toFrag1 (rowTile (M.eval x w) p)))) l) = .ok [regB (M.eval x w) l p] := by
  have h : reg1Part (movByte (fragReg1 bf16Enc (toFrag1 (rowTile (M.eval x w) p)))) l =
      reg1Part (fragReg1 bf16Enc (toFrag1 fun i j => rowTile (M.eval x w) p j i)) l :=
    List.map_congr_left fun b _ => movByte_fragReg1 bf16Enc _ hl b
  rw [h]
  exact matrixVals_bf16_one _ l

/-! ## The scalar loads of a tile -/

/-- What a scalar load of the tile loop reads: the gate logit of row `l / 4 + 8 e` of the tile
(two bytes of the `beta` part of the input stage), or the entry of `g_total` of key feature
`16 m + l / 4 + 8 e` (four bytes). -/
inductive ScalarSrc where
  | logit (e : ℕ)
  | decay (m e : ℕ)
  deriving Repr
@[expose] section
deriving instance DecidableEq for ScalarSrc
end

/-- The form of the register the load writes. -/
@[expose]
def ScalarSrc.form : ScalarSrc → Form
  | .logit e => .logitZ e
  | .decay m e => .decay m e

/-- **The bytes a scalar load reads.** A gate logit: the two bytes of a finite bfloat16 bit
pattern that decodes to the logit, or, for a token past the end of the array, the two bytes of
the payload zero (then the logit is zero). An entry of `g_total`: the four bytes of its FP32
payload. -/
@[expose]
def ScalarSrc.Bytes (x : Inputs) (l : ℕ) : ScalarSrc → List (Option Byte) → Prop
  | .logit e, bs =>
      (∃ n < 65536, ∃ y : ℚ, FloatFmt.bf16.decode n = some y ∧ (y : ℝ) = logitAt x l e ∧
        bs = [some ((Value.bits 16 (BitVec.ofNat 64 n)).byteAt 0),
          some ((Value.bits 16 (BitVec.ofNat 64 n)).byteAt 1)]) ∨
      (logitAt x l e = 0 ∧ bs = [bf16Enc 0 0, bf16Enc 0 1])
  | .decay m e, bs =>
      bs = (Value.float .f32 (x.totalDecay (16 * m + l / 4 + 8 * e))).toBytes.map some

/-- The zero-extending 16-bit load of a gate logit writes its bit pattern (form `logitZ`). -/
theorem ScalarSrc.logit_val {x : Inputs} {l e : ℕ} {bs : List (Option Byte)} (w : ℕ)
    (h : (ScalarSrc.logit e).Bytes x l bs) :
    ∃ v, Thread.ldVal (.zero 32) 16 bs = .ok v ∧ (Form.logitZ e).Holds x w l v := by
  rcases h with ⟨n, hn, y, hy, hx, rfl⟩ | ⟨h0, rfl⟩
  · exact ⟨_, ldLogit_bits hn, n, hn, y, rfl, hy, hx⟩
  · exact ⟨_, ldLogit_zero, 0, by norm_num, 0, rfl, bf16_decode_zero, by rw [h0]; norm_num⟩

/-- The 32-bit load of an entry of `g_total` writes its FP32 payload (form `decay`). -/
theorem ScalarSrc.decay_val {x : Inputs} {l m e : ℕ} {bs : List (Option Byte)} (w : ℕ)
    (h : (ScalarSrc.decay m e).Bytes x l bs) :
    ∃ v, rebuild 3 bs = .ok v ∧ (Form.decay m e).Holds x w l v := by
  have h' : bs = _ := h
  exact ⟨_, by rw [h']; exact rebuild_f32 _, rfl⟩

/-- The same, for the form of the load that the machine uses before a run of scalar
instructions (`ldVal .same 32`: no extension). -/
theorem ScalarSrc.decay_val' {x : Inputs} {l m e : ℕ} {bs : List (Option Byte)} (w : ℕ)
    (h : (ScalarSrc.decay m e).Bytes x l bs) :
    ∃ v, Thread.ldVal .same 32 bs = .ok v ∧ (Form.decay m e).Holds x w l v := by
  have h' : bs = _ := h
  refine ⟨_, ?_, rfl⟩
  rw [Thread.ldVal, h', rebuild_f32]
  rfl

end

end PTX.Kernels.FlashKdaFwd.Proof.Values

end
end
