-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Seg
import Lemmas.V5.Arith
import Lemmas.V5.Core.Values

public section

/-! # A thread's place in the launch, and the local steps no assumption names

Read from the PTX and the launch only (moved from the old tree's `Proof/Thread/Prologue.lean` and
`Proof/Thread/Wg1Idle.lean`, so that `Proof/` imports nothing of `Proof/`): the thread's CTA,
`%tid.x`, warp and lane, the grid indices, the dynamic shared range, and the steps the
assumption list leaves to Core (integer and address instructions outside the audited
parameter-pointer, shared-pointer and peer-score sites) or takes by the kernel's parameter-pointer
reading (the elected lane's descriptor additions and prefetches, `Assumptions.paramPointers`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX

/-- A 32-bit register word in the Core's bit-vector representation. -/
abbrev r32 (x : BitVec 64) : BitVec 64 := truncBits 32 x

/-- A literal read at width 32. -/
abbrev i32 (n : Int) : BitVec 64 := truncBits 32 (BitVec.ofInt 64 n)

abbrev add32 (x y : BitVec 64) : BitVec 64 := truncBits 32 (r32 x + r32 y)
abbrev addi (x : BitVec 64) (n : Int) : BitVec 64 := truncBits 32 (r32 x + i32 n)
abbrev sub32 (x y : BitVec 64) : BitVec 64 := truncBits 32 (r32 x - r32 y)
abbrev mul32 (x y : BitVec 64) : BitVec 64 := truncBits 32 (r32 x * r32 y)
abbrev mad32 (x y z : BitVec 64) : BitVec 64 := truncBits 32 (r32 x * r32 y + r32 z)

abbrev min32 (x y : BitVec 64) : BitVec 64 :=
  if compare .lt .s 32 (r32 x) (r32 y) then r32 x else r32 y

abbrev max32 (x y : BitVec 64) : BitVec 64 :=
  if compare .gt .s 32 (r32 x) (r32 y) then r32 x else r32 y

abbrev neg32 (x : BitVec 64) : BitVec 64 := truncBits 32 (-r32 x)
abbrev andi (x : BitVec 64) (n : Int) : BitVec 64 := r32 x &&& i32 n
abbrev or32 (x y : BitVec 64) : BitVec 64 := r32 x ||| r32 y
abbrev xor32 (x y : BitVec 64) : BitVec 64 := r32 x ^^^ r32 y
abbrev not32 (x : BitVec 64) : BitVec 64 := truncBits 32 (~~~ r32 x)

abbrev shrs (x : BitVec 64) (n : Int) : BitVec 64 :=
  truncBits 32 (BitVec.ofInt 64 (toSigned 32 (r32 x) / 2 ^ min (i32 n).toNat 32))

abbrev shru (x : BitVec 64) (n : Int) : BitVec 64 :=
  if (i32 n).toNat ≥ 32 then 0 else r32 x >>> (i32 n).toNat

abbrev shl (x : BitVec 64) (n : Int) : BitVec 64 :=
  if (i32 n).toNat ≥ 32 then 0 else truncBits 32 (r32 x <<< (i32 n).toNat)

abbrev shlr (x y : BitVec 64) : BitVec 64 :=
  if (r32 y).toNat ≥ 32 then 0 else truncBits 32 (r32 x <<< (r32 y).toNat)

abbrev scmp (c : Cmp) (k : IType) (x y : BitVec 64) : Bool := compare c k 32 (r32 x) (r32 y)
abbrev scmpi (c : Cmp) (k : IType) (x : BitVec 64) (n : Int) : Bool :=
  compare c k 32 (r32 x) (i32 n)

abbrev sel (c : Bool) (x y : BitVec 64) : BitVec 64 := if c = true then x else y

/-- A signed byte converted to a register word. -/
abbrev cvts8 (x : BitVec 64) : Value :=
  MemExt.same.extendBits 32 (cvtIntBits false .s 32 .s 8 (truncBits 8 x))

abbrev r64 (x : BitVec 64) : BitVec 64 := truncBits 64 x
abbrev add64 (x y : BitVec 64) : BitVec 64 := truncBits 64 (r64 x + r64 y)
abbrev addi64 (x : BitVec 64) (n : Int) : BitVec 64 :=
  truncBits 64 (r64 x + truncBits 64 (BitVec.ofInt 64 n))

abbrev shl64 (x : BitVec 64) (n : Int) : BitVec 64 :=
  if (i32 n).toNat ≥ 64 then 0 else truncBits 64 (r64 x <<< (i32 n).toNat)

abbrev sext (x : BitVec 64) : BitVec 64 := truncBits 64 (cvtIntBits false .s 64 .s 32 (r32 x))
abbrev zext (x : BitVec 64) : BitVec 64 := truncBits 64 (r32 x)

/-- The upper register word of the signed product used for division by a constant. -/
abbrev mulhi (x : BitVec 64) (n : Int) : BitVec 64 :=
  truncBits 32 (BitVec.ofInt 64 ((if (some IType.s == some IType.s) = true then
    toSigned 32 (r32 x) * toSigned 32 (i32 n) else ↑(r32 x).toNat * ↑(i32 n).toNat) / 2 ^ 32))

abbrev mulWide (k : IType) (x : BitVec 64) (n : Int) : BitVec 64 :=
  if (some k == some IType.s) = true then
    truncBits (2 * 32) (BitVec.ofInt 64 (toSigned 32 (r32 x) * toSigned 32 (i32 n)))
  else BitVec.ofNat 64 ((r32 x).toNat * (i32 n).toNat)

abbrev mulWideR (k : IType) (x y : BitVec 64) : BitVec 64 :=
  if (some k == some IType.s) = true then
    truncBits (2 * 32) (BitVec.ofInt 64 (toSigned 32 (r32 x) * toSigned 32 (r32 y)))
  else BitVec.ofNat 64 ((r32 x).toNat * (r32 y).toNat)

/-- A parity word and its conversion to the width of the poll operand. -/
abbrev i16 (n : Int) : BitVec 64 := truncBits 16 (BitVec.ofInt 64 n)
abbrev xor16 (x : BitVec 64) : BitVec 64 := truncBits 16 (truncBits 16 x ^^^ i16 1)
abbrev zext16 (x : BitVec 64) : BitVec 64 := truncBits 32 (truncBits 16 x)
abbrev zext16w (x : BitVec 64) : BitVec 64 := truncBits 32 x

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000


/-- The thread's CTA. -/
@[expose]
def ctaOf (L : Launch) (g : Nat) : Nat := g / L.block

/-- The thread's linear thread index in its CTA (`%tid.x`). -/
@[expose]
def tidOf (L : Launch) (g : Nat) : Nat := (L.tidOf g).x

/-- The thread's warpgroup (`%tid.x / 128`): the value of the first shuffle. -/
@[expose]
def wgOf (L : Launch) (g : Nat) : Nat := tidOf L g / 128

/-- The thread's warp (`%tid.x / 32`): the value of the second shuffle. -/
@[expose]
def warpOf (L : Launch) (g : Nat) : Nat := tidOf L g / 32

/-- The thread's lane in its warp (`%tid.x % 32`). -/
@[expose]
def laneOf (L : Launch) (g : Nat) : Nat := tidOf L g % 32

/-- `%ctaid.x` of the thread's CTA: the query index of the kernel's `(s_q, b, 1)` grid. -/
@[expose]
def ctaidX (L : Launch) (g : Nat) : Nat := (L.ctaidOf (ctaOf L g)).x % 2 ^ 32

/-- `%ctaid.y` of the thread's CTA: the batch of the kernel's `(s_q, b, 1)` grid. -/
@[expose]
def ctaidY (L : Launch) (g : Nat) : Nat := (L.ctaidOf (ctaOf L g)).y % 2 ^ 32

/-- A shared address `off` bytes above the dynamic shared base, as the kernel's 32-bit
registers hold it. -/
@[expose]
def sb (L : Launch) (off : Nat) : Value := .bits 32 (BitVec.ofNat 64 (L.sharedBase + off))

/-- The registers read but never written in the program: `%r492` and `%r1257` are packed with
a written word into a `b64` register and discarded when it is unpacked, so their value is
immaterial and the startup does not track it. -/
@[expose]
def skipRegs : List Nat := [950, 1715]

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

theorem tidOf_eq (hpre : Pre P L mem0) (g : Nat) : tidOf L g = g % 384 := by
  simp only [tidOf, Launch.tidOf, Dim3.coord, hpre.ntid, hpre.block, Nat.mod_mod,
    Nat.mod_one, Nat.mul_one]

theorem tidOf_lt (hpre : Pre P L mem0) (g : Nat) : tidOf L g < 2 ^ 32 := by
  rw [tidOf_eq hpre]; omega

/-- `%tid.x` of the thread in a `(384, 1, 1)` CTA. -/
theorem tidOf_x_eq (hpre : Pre P L mem0) (g : Nat) : (L.tidOf g).x = g % 384 := by
  simp only [Launch.tidOf, Dim3.coord, hpre.ntid, hpre.block, Nat.mod_mod, Nat.mod_one,
    Nat.mul_one]

/-- The dynamic shared base plus the last byte the kernel addresses is below `2 ^ 32`. -/
theorem sharedBase_lt (hpre : Pre P L mem0) : L.sharedBase + 222952 < 2 ^ 32 := by
  have h := hpre.sharedRange
  rw [← hpre.sharedBase] at h
  unfold sharedBytes at h
  omega


/-- A word of a number, truncated to 32 bits, is the word of the number's low 32 bits (a
`%ctaid` read). -/
theorem truncBits_ofNat_mod (n : Nat) :
    truncBits 32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 (n % 2 ^ 32) := by
  simp only [truncBits, BitVec.toNat_ofNat]
  congr 1
  exact Nat.mod_mod_of_dvd n (by norm_num)

/-- `shr.u32` by `7` of a 32-bit word, as Core's rule computes it: the word of the number divided
by `128` (the warpgroup index of `%tid.x`). -/
theorem shr7_word (a : Nat) (h : a < 2 ^ 32) :
    (if (truncBits 32 (BitVec.ofInt 64 7)).toNat ≥ 32 then 0
      else truncBits 32 (BitVec.ofNat 64 a) >>> (truncBits 32 (BitVec.ofInt 64 7)).toNat) =
    BitVec.ofNat 64 (a / 128) := by
  have h7 : (truncBits 32 (BitVec.ofInt 64 7)).toNat = 7 := by rfl
  rw [h7]
  split
  · omega
  rw [V5.Core.truncBits_ofNat h (by omega)]
  apply BitVec.eq_of_toNat_eq
  have ha : a < 2 ^ 64 := by omega
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt ha]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem addressImmediate (z : Int) :
    BitVec.ofInt 64 z = BitVec.ofNat 64 (z % 18446744073709551616).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

theorem addressShiftRight (a s : Nat) :
    BitVec.ofNat 64 a >>> s = BitVec.ofNat 64 (a % 18446744073709551616 / 2 ^ s) := by
  have hmod : BitVec.ofNat 64 a = BitVec.ofNat 64 (a % 18446744073709551616) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.mod_mod]
  rw [hmod]
  exact V5.Arith.ofNat_ushiftRight (Nat.mod_lt a (by decide)) s

theorem addressAnd (a b : Nat) :
    BitVec.ofNat 64 a &&& BitVec.ofNat 64 b =
      BitVec.ofNat 64 (a % 18446744073709551616 &&& b % 18446744073709551616) := by
  rw [V5.Arith.ofNat_and]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.and_mod_two_pow, Nat.mod_mod]

theorem addressOr (a b : Nat) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b =
      BitVec.ofNat 64 (a % 18446744073709551616 ||| b % 18446744073709551616) := by
  rw [V5.Arith.ofNat_or]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.or_mod_two_pow, Nat.mod_mod]

theorem addressMod32 (a : Nat) : a % 18446744073709551616 % 4294967296 = a % 4294967296 :=
  Nat.mod_mod_of_dvd _ (by decide)

theorem addressMod64 (a : Nat) : a % 4294967296 % 18446744073709551616 = a % 4294967296 :=
  Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))

syntax "address_arith" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| address_arith $[[$extra,*]]?) => do
    let extra := (extra.map (·.getElems)).getD #[]
    `(tactic| simp only [BitVec.toNat_ofNat, addressImmediate, BitVec.ofNat_add_ofNat,
      BitVec.ofNat_mul_ofNat, V5.Arith.ofNat_shiftLeft, addressShiftRight, addressAnd, addressOr,
      show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      show ∀ a : Nat, a &&& 31 = a % 32 from fun a => Nat.and_two_pow_sub_one_eq_mod a 5,
      addressMod32, addressMod64, Nat.mod_mod,
      Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv,
      Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceGT, Nat.reduceEqDiff,
      Int.reduceMod, Int.reduceToNat, Int.reduceNeg, ge_iff_le, ↓reduceIte, Bool.false_eq_true,
      $extra,*])

/-- Rewrite the launch data a segment's arithmetic reads: the thread's `%tid.x` of a
`(384, 1, 1)` CTA, and the two `%ctaid` components. -/
syntax "launch_norm" term:max : tactic
macro_rules
  | `(tactic| launch_norm $hpre) => `(tactic|
      simp only [ctaidX, ctaidY, ctaOf, tidOf, wgOf, warpOf, laneOf, tidOf_x_eq $hpre,
        Dim3.get, ($hpre).block, Nat.mod_one, Nat.mul_one])

/-- A thread of the `(384, 1, 1)` CTA is in warp 0 to 11. -/
theorem warpOf_lt (hpre : Pre P L mem0) : warpOf L g < 12 := by
  simp only [warpOf, tidOf_eq hpre]; omega

/-- `and.b32 d, a, 127` keeps the low seven bits of `a`. -/
theorem land127 (a : Nat) : a &&& 127 = a % 128 := Nat.and_two_pow_sub_one_eq_mod a 7

/-- **The launch's warpgroup word**: the word the startup's first shuffle returns (lane 0's
`%tid.x / 128`), which the startup's dispatch gates on (`Common/Roles.lean`). -/
abbrev wgW (L : Launch) (g : Nat) : BitVec 64 := BitVec.ofNat 64 (wgOf L g)

/-- **The launch's warp word**: the word the startup's second shuffle and warpgroup 1's head
shuffle return (lane 0's `%tid.x / 32`); warpgroup 0 is entered with it. -/
abbrev warpW (L : Launch) (g : Nat) : BitVec 64 := BitVec.ofNat 64 (warpOf L g)

/-- Lane 0 of a thread's warp has the thread's `%tid.x` less its lane. -/
theorem lane0_tid (hpre : Pre P L mem0) (g : Nat) :
    tidOf L (g - PTX.laneOf L g + 0) = tidOf L g - tidOf L g % 32 := by
  simp only [tidOf_eq hpre, PTX.laneOf, hpre.block]
  omega

/-- Lane 0 of a thread's warp is in the thread's warpgroup. -/
theorem lane0_wg (hpre : Pre P L mem0) (g : Nat) : wgOf L (g - PTX.laneOf L g + 0) = wgOf L g := by
  simp only [wgOf, lane0_tid hpre]
  omega

/-- Lane 0 of a thread's warp is in the thread's warp. -/
theorem lane0_warp (hpre : Pre P L mem0) (g : Nat) :
    warpOf L (g - PTX.laneOf L g + 0) = warpOf L g := by
  simp only [warpOf, lane0_tid hpre]
  omega

/-- The warp word as the code computes it, `shr.u32 %tid.x, 5`. -/
theorem shru_tw (hpre : Pre P L mem0) (g : Nat) :
    truncBits 32 (BitVec.ofNat 64 (tidOf L g)) >>> (5 : Nat) = warpW L g := by
  rw [V5.Core.truncBits_ofNat (tidOf_lt hpre g) (by decide),
    V5.Arith.ofNat_ushiftRight (by have := tidOf_lt hpre g; omega)]
  rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
