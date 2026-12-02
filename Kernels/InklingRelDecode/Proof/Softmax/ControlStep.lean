-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Lib.RescaleWord
public import Kernels.InklingRelDecode.Proof.Lib.Strict5

/-! ## Softmax.Control.Core -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Control
open PTX.V5.Core (b32 b64)
open PTX PTX.Proof

/-- The guards of observable instructions, the block/slot counters and the addresses
of the bias loads, TMEM operations, scratch word and barriers. The final poll also
carries the integer address inputs of the epilogue. Registers 1542 to 1544 carry the
scratch word read at pc 2252, the word its xor-2 neighbour sent and their minimum, the
sent word of shuffle 2255. The other float minima and the 64 score words require no
site facts. -/
@[expose] def ctl (r : Nat) : Bool :=
  r ∈ [3,169,175,177,478,481,483,527,610,666,1532,1533,1534,1536,1538,1540,1542,1543,1544,1611,
    1676,1709,1760,
    1993,2019,2446,2511,2608] ||
  [(85,95),(171,173),(327,331),(462,464),(485,487),(490,491),(496,497),(500,506),
   (532,533),(623,624),(792,798),(801,803),(806,809),(874,875),(940,945),(1912,1913),
   (1956,1959),(2023,2024),(2141,2204),(2206,2274)].any fun (lo,hi) => lo ≤ r && r ≤ hi

noncomputable section

@[expose] def Entry.firstToken (e : Entry) := (Lib.word e.firstWord).toNat
/-- The words past the request's first token. -/
@[expose] def Entry.past (e : Entry) : Nat := (Lib.word e.prior).toNat

@[expose] def u32 (n : Nat) := b32 (n % 2^32)
@[expose] def u64 (n : Nat) := b64 (n % 2^64)
@[expose] def u16 (n : Nat) := Value.bits 16 (BitVec.ofNat 64 n)
export Lib (sx)

/-- The relative bias base after the five wide arithmetic instructions. -/
@[expose] def biasBase (e : Entry) (t : Nat) :=
  (sx (e.firstToken + token t) * sx e.stride * 2 + e.rel +
    ((e.head + headInGroup t) * 1280 % 2^32) * 2 +
    sx (1280 + 2^32 - e.biasOffset) * 2 + t / 16 % 2 * 128) % 2^64

/-- If a tagged pointer survives the integer add, its address space survives too. -/
@[expose] def basePlus (v : Value) (a : Nat) : Value :=
  match v with
  | .ptr _ gen target off => .ptr 32 gen target (BitVec.ofInt 64 ((off.toNat : Int) + a))
  | _ => u32 ((Lib.word v).toNat + a)

@[expose] def scalarValue (e : Entry) (L : Launch) (g i r : Nat) : Value :=
  let t := g % L.block
  let n := e.split + i * e.splits
  let sb := L.sharedBase
  let rowPtr := biasBase e t
  let wide := sx (e.firstToken + token t) * sx e.stride
  let heads := (e.head + headInGroup t) * 1280 % 2^32
  match r with
  | 3 => .pred (decide (t < 32))
  | 85 => .pred (preEnabled e t)
  | 86 => .pred (decide (row t < 60)) | 87 => .pred (tokenFits e t)
  | 88 => .pred (decide (e.nbias ≤ e.split))
  | 89 => .pred (validRow e t && decide (e.nbias ≤ e.split))
  | 90 => .pred (decide (0 < e.blocks ∧ e.blocks < 2^31))
  | 91 => .pred (decide (i = e.limit)) | 92 => .pred (nextEnabled e t i)
  | 93 => .pred (decide (e.nbias ≤ n + e.splits))
  | 94 => .pred (decide (i+1 < e.blocks ∧ e.blocks < 2^31))
  | 95 => .pred (decide (i+1 < e.blocks ∧ e.blocks < 2^31 ∧ e.nbias ≤ n+e.splits))
  | 169 => .pred (decide (i = 0)) | 171 | 172 => .pred true
  | 173 => .pred (decide (e.blocks = 0 ∨ 2^31 ≤ e.blocks))
  | 175 => .pred (validRow e t) | 177 => .pred (decide (t % 128 = 0))
  | 327 => u16 (row t) | 328 => u16 (row t * 43) | 329 => u16 (token t)
  | 330 => u16 (token t * 6) | 331 => u16 (headInGroup t)
  | 462 => b32 t | 463 => e.base | 464 => b32 (t/32)
  | 478 => b32 e.split | 481 => b32 e.qlen | 483 => b32 e.nbias
  | 485 => b32 e.biasOffset | 486 => b32 e.blocks | 487 => b32 e.limit | 490 => b32 e.head
  | 491 => basePlus e.base 256 | 496 => b32 (token t) | 497 => u32 (e.head + headInGroup t)
  | 500 => u32 (sb + t%4*4) | 501 => u32 (e.splits*128) | 502 => u32 (n+e.splits)
  | 503 => u32 ((e.splits+n)*128) | 504 => b32 (i%2) | 505 => u32 (sb+i%2*8)
  | 527 => b32 e.stride | 532 => b32 e.splits | 533 => b32 e.tokens
  | 610 => e.firstWord | 623 => u32 (sb+213312) | 624 => u32 (sb+213328)
  | 666 => u32 sb | 792 => u32 (sb+212992) | 793 => b32 (t%16)
  | 794 => b32 (t/32%4*32) | 795 => b32 (t/32%4*16) | 796 => b32 (row t)
  | 797 => b32 (t*4) | 798 => b32 (t/16%2*64)
  | 801 | 802 => b32 (headInGroup t) | 803 => u32 (e.firstToken+token t)
  | 806 => b32 heads | 807 => u32 (1280+2^32-e.biasOffset)
  | 808 => b32 (t/32%4*4) | 809 => b32 (t%4*4)
  | 874 => u32 (sb+i%2*8+213280) | 875 => b32 (i/2%2) | 940 => b32 i
  | 941 => b32 (i%2*8) | 942 => b32 (i%2*128)
  | 943 => basePlus e.base (i%2*128)
  | 1532 => b32 ((i+1)%2) | 1533 => u32 (sb+212992+t/32%4*4)
  | 1709 => u32 (sb+i%2*8+213296) | 1760 => b32 0
  | 1912 => u32 (n*128) | 1913 => u32 n
  | 1956 => b64 (t/16%2*64) | 1957 => b64 rowPtr | 1958 => u64 (sx e.blocks)
  | 1959 => b64 e.limit | 1993 => b64 (i+1) | 2019 => b64 e.rel
  | 2023 => b64 e.outBase | 2024 => b64 e.lseBase
  | 2206 => u64 wide | 2207 => u64 (wide*2) | 2208 => u64 (wide*2+e.rel)
  | 2209 => u64 (wide*2+e.rel+heads*2)
  | 2210 => u64 (wide*2+e.rel+heads*2+sx (1280+2^32-e.biasOffset)*2)
  | 2446 => b64 i
  | r => if 2141 ≤ r ∧ r ≤ 2204 then u64 (sx (n*128)*2+rowPtr+2*(r-2141))
    else if 2211 ≤ r ∧ r ≤ 2274 then u64 (sx ((e.splits+n)*128)*2+rowPtr+2*(r-2211))
    else b32 0

/-- Exactly five register values depend on the last warp broadcast. -/
@[expose] def valueOf (e : Entry) (L : Launch) (g : Nat) (d : D) (r : Nat) : Value :=
  let b := (Lib.word d.held.base).toNat % 4 * 2^21
  if r = 506 then b32 b
  else if r = 944 then d.held.base
  else if r = 945 then u32 ((Lib.word d.held.base).toNat*2^21)
  else if r = 1542 then d.held.word
  else if r = 1543 then d.held.peer
  else if r = 1544 then Lib.minWord d.held.word d.held.peer
  else if r = 1534 then Lib.minWord d.held.word d.held.peer
  else if r = 1536 then Lib.minWord d.held.word d.held.peer
  else if r = 1538 then Lib.minWord d.held.word d.held.peer
  else if r = 1540 then Lib.minWord d.held.word d.held.peer
  else if r = 1611 then basePlus (basePlus e.base 256) b
  else if r = 1676 then basePlus (basePlus e.base (d.i%2*128)) b
  else scalarValue e L g d.i r

/-- The first token word of an accepted hand-off reads as integer bits. -/
theorem Entry.Ok.firstRegBits {e : Entry} (ok : e.Ok) : (Ref.Mma.wordBits e.firstWord).isSome := by
  have h := ok.firstBits
  cases hv : e.firstWord <;> simp_all [bitsOf, Ref.Mma.wordBits]

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

end
end

/-! ## Softmax.Cnt -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control

/-- Successful S and O polls, and this thread's P notifications. -/

@[expose] def Cnt.bump (c : Cnt) (ev : Event) : Cnt :=
  ⟨c.s + (V5.okPollAt 1257 ev).toNat,c.o + (V5.okPollAt 2239 ev).toNat,
   c.p + (ev.pc == 1013).toNat⟩

@[expose] def Site.afterS : Site → Bool
  | .setMaxReg | .bar0 | .pre _ | .nxt _ | .waitS | .epilogue => false
  | _ => true

@[expose] def Site.afterO : Site → Bool
  | .bar22 | .shfl7 | .shfl8 | .shfl9 | .shfl10 | .store10 | .bar23 | .ldL | .shfl11
  | .shfl12 | .ldO | .waitLdO | .bar24 | .stO | .waitStO | .bar20 | .tmemSt | .tmemWait
  | .bar21 | .arrive => true
  | _ => false

@[expose] def counts (t : Nat) (d : D) : Cnt :=
  ⟨d.i + d.site.afterS.toNat,if d.site.afterO then d.i else d.i-1,
    if t%128=0 then d.i else 0⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end
