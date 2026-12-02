-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

/-! ## Ref.SoftmaxValsAdr -/

section

public section

/-! # The softmax's address words: Flow-free definitions (`Ref/SoftmaxValsAdr.lean`)

The address words the softmax value machine carries in a pc-indexed table of register relations
(the atoms `AA`): the scratch store address `%r1533` and the scratch read address `%r500` the
setup computes from the thread index (pcs 577 to 811), and the `p_ready` arrival address
`%r1709` of round `i` (pc 1011), computed from the round index `%r2446` at the round's start
(pcs 1251 to 1254). `adAt pc` lists the atoms that hold at `pc`; the facts `AdrAt` of a state
are the table's at its site's pc.

The bias addresses: the row words of the thread index (`.tw`, pcs 576 to 597), the hand-off
inputs (`.inp`), the row pointer `%r1957 = bbN e t` (pcs 598 to 610), and the addresses
`%r(2141+j)` of the first block's bias loads (pcs 615 to 678) and `%r(2211+j)` of the next
block's (pcs 1058 to 1121), relative to the columns `%r1912` and `%r503`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5.Core PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (u32 sx)
open PTX.Kernels.InklingRelDecode.Proof.Softmax.Control (row token headInGroup bitsOf)

/-! ## The bias addresses' values -/

/-- The row words of thread `t` the setup computes (pcs 576 to 596). -/
@[expose] def twV : Nat → Nat → Value
  | 793, t => b32 (t % 16)
  | 795, t => b32 (t / 32 % 4 * 16)
  | 796, t => b32 (row t)
  | 327, t => .bits 16 (BitVec.ofNat 64 (row t))
  | 328, t => .bits 16 (BitVec.ofNat 64 (row t * 43))
  | 329, t => .bits 16 (BitVec.ofNat 64 (token t))
  | 496, t => b32 (token t)
  | 330, t => .bits 16 (BitVec.ofNat 64 (token t * 6))
  | 331, t => .bits 16 (BitVec.ofNat 64 (headInGroup t))
  | 801, t => b32 (headInGroup t)
  | 802, t => b32 (headInGroup t)
  | 798, t => b32 (t / 16 % 2 * 64)
  | _, _ => b32 0

/-- The row words and the pcs where they hold. -/
@[expose] def twR : List (Nat × Nat × Nat) :=
  [(793, 577, 579), (795, 579, 579), (796, 580, 580), (327, 581, 594), (328, 582, 582),
    (329, 583, 593), (496, 584, 598), (330, 594, 594), (331, 595, 595), (801, 596, 596),
    (802, 597, 597), (798, 589, 610)]

/-- The first token's word (`%r610`, its low 32 bits read). -/
@[expose] noncomputable def fwN (e : Softmax.Control.Entry) : Nat :=
  ((bitsOf e.firstWord).getD 0).toNat

/-- `%r2206`: the token's row offset in `Rel`, a signed wide product. -/
@[expose] noncomputable def v2206 (e : Softmax.Control.Entry) (t : Nat) : Nat :=
  sx (fwN e + token t) * sx e.stride

/-- `%r2208`: the row's base. -/
@[expose] noncomputable def v2208 (e : Softmax.Control.Entry) (t : Nat) : Nat :=
  e.rel + v2206 e t * 2

/-- `%r2209`: plus the head's row. -/
@[expose] noncomputable def v2209 (e : Softmax.Control.Entry) (t : Nat) : Nat :=
  (e.head + headInGroup t) * 1280 % 2 ^ 32 * 2 + v2208 e t

/-- `%r2210`: minus the bias offset. -/
@[expose] noncomputable def v2210 (e : Softmax.Control.Entry) (t : Nat) : Nat :=
  sx (1280 + 2 ^ 32 - e.biasOffset % 2 ^ 32) * 2 + v2209 e t

/-- **The row pointer `%r1957`** of thread `t` (pc 610): plus the column half. -/
@[expose] noncomputable def bbN (e : Softmax.Control.Entry) (t : Nat) : Nat :=
  t / 16 % 2 * 64 * 2 + v2210 e t

/-- The atoms of the address table. -/
inductive AA where
  /-- The thread index (below 256), the shared base and the scratch base `%r792`. -/
  | base
  /-- The setup's words of the thread index (pcs 577, 587, 808, 810). -/
  | w794 | w797 | w808 | w809
  /-- The scratch store address (pc 809) and the scratch read address (pc 811). -/
  | a1533 | a500
  /-- The round's words from the round index `%r2446` (pcs 1251 to 1254 and 1011). -/
  | c940 | c504 | c941 | c505 | c1709
  /-- The round index `%r2446` (pcs 946, 1048) and its successor `%r1993` (pc 1053) are words. -/
  | k2446 | k1993
  /-- A row word of the thread index (`twV`). -/
  | tw (r : Nat)
  /-- The hand-off inputs of the row pointer and the split count. -/
  | inp
  /-- The head row `%r497` (pc 597). -/
  | h497
  /-- The row pointer's words (pcs 598 to 610). -/
  | c803 | c2206 | c2207 | c2208 | c806 | c2209 | c807 | c2210 | c1957
  /-- The columns `%r1912`, `%r501` and `%r503` are 32-bit words. -/
  | u1912 | u501 | u503
  /-- The address of the first block's bias load `j` (pc `615 + j`). -/
  | pre (j : Nat)
  /-- The address of the next block's bias load `j` (pc `1058 + j`). -/
  | nxt (j : Nat)

/-- The atoms as pairs of numbers (a tag and a parameter). -/
@[expose] def AA.code : AA → Nat × Nat
  | .base => (0, 0)
  | .w794 => (1, 0)
  | .w797 => (2, 0)
  | .w808 => (3, 0)
  | .w809 => (4, 0)
  | .a1533 => (5, 0)
  | .a500 => (6, 0)
  | .c940 => (7, 0)
  | .c504 => (8, 0)
  | .c941 => (9, 0)
  | .c505 => (10, 0)
  | .c1709 => (11, 0)
  | .k2446 => (12, 0)
  | .k1993 => (13, 0)
  | .inp => (14, 0)
  | .h497 => (15, 0)
  | .c803 => (16, 0)
  | .c2206 => (17, 0)
  | .c2207 => (18, 0)
  | .c2208 => (19, 0)
  | .c806 => (20, 0)
  | .c2209 => (21, 0)
  | .c807 => (22, 0)
  | .c2210 => (23, 0)
  | .c1957 => (24, 0)
  | .u1912 => (25, 0)
  | .u501 => (26, 0)
  | .u503 => (27, 0)
  | .tw r => (28, r)
  | .pre r => (29, r)
  | .nxt r => (30, r)

/-- The atom of a code. -/
@[expose] def AA.ofCode : Nat × Nat → AA
  | (0, _) => .base
  | (1, _) => .w794
  | (2, _) => .w797
  | (3, _) => .w808
  | (4, _) => .w809
  | (5, _) => .a1533
  | (6, _) => .a500
  | (7, _) => .c940
  | (8, _) => .c504
  | (9, _) => .c941
  | (10, _) => .c505
  | (11, _) => .c1709
  | (12, _) => .k2446
  | (13, _) => .k1993
  | (14, _) => .inp
  | (15, _) => .h497
  | (16, _) => .c803
  | (17, _) => .c2206
  | (18, _) => .c2207
  | (19, _) => .c2208
  | (20, _) => .c806
  | (21, _) => .c2209
  | (22, _) => .c807
  | (23, _) => .c2210
  | (24, _) => .c1957
  | (25, _) => .u1912
  | (26, _) => .u501
  | (27, _) => .u503
  | (28, r) => .tw r
  | (29, r) => .pre r
  | (30, r) => .nxt r
  | _ => .base

theorem AA.ofCode_code (a : AA) : AA.ofCode a.code = a := by
  cases a <;> rfl

instance : DecidableEq AA := fun a b =>
  if h : a.code = b.code then
    isTrue (by rw [← AA.ofCode_code a, ← AA.ofCode_code b, h])
  else isFalse (fun hab => h (hab ▸ rfl))

/-- The registers an atom reads. -/
@[expose] def AA.regs : AA → List Nat
  | .base => [462, 666, 792]
  | .w794 => [794]
  | .w797 => [797]
  | .w808 => [808]
  | .w809 => [809]
  | .a1533 => [1533]
  | .a500 => [500]
  | .c940 => [2446, 940]
  | .c504 => [2446, 504]
  | .c941 => [2446, 941]
  | .c505 => [2446, 505]
  | .c1709 => [2446, 1709]
  | .k2446 => [2446]
  | .k1993 => [1993]
  | .tw r => [r]
  | .inp => [610, 527, 2019, 485, 490, 532]
  | .h497 => [497]
  | .c803 => [803]
  | .c2206 => [2206]
  | .c2207 => [2207]
  | .c2208 => [2208]
  | .c806 => [806]
  | .c2209 => [2209]
  | .c807 => [807]
  | .c2210 => [2210]
  | .c1957 => [1957]
  | .u1912 => [1912]
  | .u501 => [501]
  | .u503 => [503]
  | .pre j => [1912, 1957, 2141 + j]
  | .nxt j => [503, 1957, 2211 + j]

/-- The relation of an atom on a register file. -/
@[expose] def AA.holds (e : Softmax.Control.Entry) (L : Launch) (g : Nat) :
    AA → (Nat → Option Value) → Prop
  | .base, R => g % L.block < 256 ∧ R 462 = some (b32 (g % L.block)) ∧
      R 666 = some (u32 L.sharedBase) ∧ R 792 = some (u32 (L.sharedBase + 212992))
  | .w794, R => R 794 = some (b32 (g % L.block / 32 % 4 * 32))
  | .w797, R => R 797 = some (b32 (g % L.block * 4))
  | .w808, R => R 808 = some (b32 (g % L.block / 32 % 4 * 4))
  | .w809, R => R 809 = some (b32 (g % L.block % 4 * 4))
  | .a1533, R => R 1533 = some (u32 (L.sharedBase + 212992 + g % L.block / 32 % 4 * 4))
  | .a500, R => R 500 = some (u32 (L.sharedBase + g % L.block % 4 * 4))
  | .c940, R => ∃ x, x < 2 ^ 64 ∧ R 2446 = some (b64 x) ∧ R 940 = some (b32 (x % 2 ^ 32))
  | .c504, R => ∃ x, x < 2 ^ 64 ∧ R 2446 = some (b64 x) ∧ R 504 = some (b32 (x % 2))
  | .c941, R => ∃ x, x < 2 ^ 64 ∧ R 2446 = some (b64 x) ∧ R 941 = some (b32 (x % 2 * 8))
  | .c505, R => ∃ x, x < 2 ^ 64 ∧ R 2446 = some (b64 x) ∧
      R 505 = some (u32 (L.sharedBase + x % 2 * 8))
  | .c1709, R => ∃ x, x < 2 ^ 64 ∧ R 2446 = some (b64 x) ∧
      R 1709 = some (u32 (L.sharedBase + x % 2 * 8 + 213296))
  | .k2446, R => ∃ x, x < 2 ^ 64 ∧ R 2446 = some (b64 x)
  | .k1993, R => ∃ x, x < 2 ^ 64 ∧ R 1993 = some (b64 x)
  | .tw r, R => R r = some (twV r (g % L.block))
  | .inp, R => R 610 = some e.firstWord ∧ (bitsOf e.firstWord).isSome ∧
      R 527 = some (b32 e.stride) ∧ R 2019 = some (b64 e.rel) ∧
      R 485 = some (b32 e.biasOffset) ∧ R 490 = some (b32 e.head) ∧ R 532 = some (b32 e.splits)
  | .h497, R => R 497 = some (u32 (e.head + headInGroup (g % L.block)))
  | .c803, R => R 803 = some (u32 (fwN e + token (g % L.block)))
  | .c2206, R => R 2206 = some (b64 (v2206 e (g % L.block)))
  | .c2207, R => R 2207 = some (b64 (v2206 e (g % L.block) * 2))
  | .c2208, R => R 2208 = some (b64 (v2208 e (g % L.block)))
  | .c806, R => R 806 = some (u32 ((e.head + headInGroup (g % L.block)) * 1280))
  | .c2209, R => R 2209 = some (b64 (v2209 e (g % L.block)))
  | .c807, R => R 807 = some (u32 (1280 + 2 ^ 32 - e.biasOffset % 2 ^ 32))
  | .c2210, R => R 2210 = some (b64 (v2210 e (g % L.block)))
  | .c1957, R => R 1957 = some (b64 (bbN e (g % L.block)))
  | .u1912, R => ∃ x, R 1912 = some (u32 x)
  | .u501, R => ∃ x, R 501 = some (u32 x)
  | .u503, R => ∃ x, R 503 = some (u32 x)
  | .pre j, R => ∃ x b, R 1912 = some (u32 x) ∧ R 1957 = some (b64 b) ∧
      R (2141 + j) = some (b64 (sx x * 2 + b + 2 * j))
  | .nxt j, R => ∃ x b, R 503 = some (u32 x) ∧ R 1957 = some (b64 b) ∧
      R (2211 + j) = some (b64 (sx x * 2 + b + 2 * j))

/-- The pcs of the softmax code and its exit. -/
@[expose] def inReg (pc : Nat) : Bool :=
  (574 ≤ pc && pc < 2331) || (2560 ≤ pc && pc < 2566)

/-- The round's atom at a pc. -/
@[expose] def roundAt (pc : Nat) : List AA :=
  if pc = 1252 then [.c940]
  else if pc = 1253 then [.c504]
  else if pc = 1254 then [.c941]
  else if (1255 ≤ pc ∧ pc < 2331) ∨ (949 ≤ pc ∧ pc < 1012) then [.c505]
  else if 1012 ≤ pc ∧ pc < 1049 then [.c1709]
  else []

/-- A range of pcs, both ends included. -/
@[expose] def inR (lo hi pc : Nat) : Bool := lo ≤ pc && pc ≤ hi

/-- The bias addresses' atoms at a pc of the softmax code. -/
@[expose] def biasAt (pc : Nat) : List AA :=
  [.inp, .u1912] ++ (twR.filter fun x => inR x.2.1 x.2.2 pc).map (fun x => .tw x.1) ++
    (if inR 598 605 pc then [.h497] else []) ++ (if inR 599 602 pc then [.c803] else []) ++
    (if pc = 603 then [.c2206] else []) ++ (if pc = 604 then [.c2207] else []) ++
    (if inR 605 606 pc then [.c2208] else []) ++ (if pc = 606 then [.c806] else []) ++
    (if inR 607 608 pc then [.c2209] else []) ++ (if pc = 608 then [.c807] else []) ++
    (if inR 609 610 pc then [.c2210] else []) ++ (if 611 ≤ pc then [.c1957] else []) ++
    (if 944 ≤ pc then [.u501] else []) ++
    (if inR 1058 2330 pc || inR 949 1048 pc then [.u503] else []) ++
    (if inR 616 806 pc then ((List.range 64).filter fun j => 616 + j ≤ pc).map .pre else []) ++
    (if inR 1059 1250 pc then ((List.range 64).filter fun j => 1059 + j ≤ pc).map .nxt else [])

/-- **The atoms at a pc.** -/
@[expose] def adAt (pc : Nat) : List AA :=
  if inReg pc then
    [.base] ++ biasAt pc ++ (if 578 ≤ pc then [.w794] else []) ++
      (if 588 ≤ pc then [.w797] else []) ++
      (if 809 ≤ pc then [.w808] else []) ++ (if 810 ≤ pc then [.a1533] else []) ++
      (if 811 ≤ pc then [.w809] else []) ++ (if 812 ≤ pc then [.a500] else []) ++
      (if 947 ≤ pc then [.k2446] else []) ++
      (if (1054 ≤ pc ∧ pc < 2331) ∨ (949 ≤ pc ∧ pc < 1049) then [.k1993] else []) ++
      roundAt pc
  else []

/-- **The address words' facts** of a state: the table at its site's pc. -/
@[expose] def AdrAt (e : Softmax.Control.Entry) (L : Launch) (g : Nat) (d : Softmax.Data.D)
    (R : Nat → Option Value) : Prop :=
  ∀ a ∈ adAt (Ref.Softmax.Site.pc d.c.site), a.holds e L g R

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end
