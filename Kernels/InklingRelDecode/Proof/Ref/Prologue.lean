-- SPDX-License-Identifier: Apache-2.0
module

import Lemmas.V5.Cert.ShardLookup
public import Kernels.InklingRelDecode.Proof.Ref.Startup
public import Kernels.InklingRelDecode.Proof.Lib.WideWord

/-! ## Ref.Prologue -/

section

public section

/-! # The prologue of the data warps: states and concrete states (pure V5)

The four data warps enter the prologue at pc 27 (`setmaxnreg.inc 256`, the startup's `.dp` exit)
and hand over to the softmax at pc 574 (the next `setmaxnreg.inc 256`). In between they read the
three request words (`cu_seqlens_q[req]`, `cu_seqlens_q[req + 1]`, `seq_lens[req]`, pcs 34, 37,
41), compute the query length, the bias offsets and the number of key blocks of the CTA's split
(pcs 42 to 129), let warp 0 initialize the twelve mbarriers under twelve elections (pcs 130 to
178), fence and synchronize the 128 data threads (pcs 179, 180), preload up to three key-value
blocks (pcs 181 to 315: per block a `kv_ready` arrive, two block-table reads, a broadcast of the
warp index and four elected tensor copies), load their query rows (64 guarded `ld.global.b16`, pcs
388 to 514), store them to shared memory (eight `st.shared.v4`, pcs 526 to 568), publish the role
word and the block counts (pcs 570, 571) and meet the softmax warps at `barrier.sync 1` (pc 573).

This module is Flow-free. It holds:

* the sites' pcs (`Prologue.Site.pc`, `Prologue.Site.sub`) and the abstract state
  `Prologue.Control.D`, which the legacy register-table machine (`Proof/Prologue/Control/*.lean`)
  imports, so that both machines have one state type;
* the successor `next`, the invariant `Inv` and the payload condition `Payload`, the legacy
  definitions transcribed in a Flow-free word vocabulary (`Proof/Common/PrologueView5.lean` checks
  by `rfl` that they are the legacy ones);
* the concrete states `AtD`: the site's pc and sub-step, no pending vector access or fault, a frame
  (every register the prologue never writes keeps the value the startup handed over, `Frame`), the
  startup's values of those registers (`Entry`), and per site explicit equalities of the registers
  the prologue computes (`Regs`); the registers are named by anchors read from `Decoded.kernel`.

## Entry contract (pc 27)

`Entry Q L g w R0` is what the startup's `.dp` exit establishes (`Ref.Startup.AtD` at `.enter .dp`):
`%p3`, `%tid.x`, the TMEM base word `w`, the warp index and the parameter words. `AtD` at the first
state asks for `t.pc = 27`, no sub-step, accumulator or fault, `Frame R0 t` and nothing else.

## Exit contract (pc 574)

At `.exit` (`next` returns `some none` there) `AtD` gives the frame and the values of the registers
the softmax reads (`dataEntry`): the CTA's split (`regX`), the query length (`regLen`), the words
past the request's first token (`regPrior`), the bias count and offset (`regNbias`, `regPast7`,
`regBiasOff`), the signed and clamped block counts (`regNum`, `regLimit`), the head offset
(`regHead6`), the TMEM column base (`regBase256`), the token count (`regTokens`), the request's
first word (`regFirst`), the mbarrier addresses (`regMbar`), the shared base (`regSmem`), the
published word's address (`regFinal`), `split * 128` (`regSplit128`), the output and LSE bases
(`regOut`, `regLse`), the zero half (`regZero16`), the arrival predicate (`regArrG`) and the
block counts (`regN`, `regN3`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX

/-- The pc of the election of mbarrier `i`. -/
@[expose] def elPc : Fin 12 → Nat
  | 0 => 130 | 1 => 135 | 2 => 139 | 3 => 143 | 4 => 147 | 5 => 151 | 6 => 155 | 7 => 159
  | 8 => 163 | 9 => 167 | 10 => 171 | 11 => 175
/-- The pc of the guarded `mbarrier.init` of mbarrier `i`. -/
@[expose] def initPc (i : Fin 12) : Nat := 134 + 4*i.val
/-- The pcs of the five `bar.sync 0, 128` of preload block `b`. -/
@[expose] def pbPc (b : Fin 3) (j : Fin 5) : Nat :=
  [[192, 201, 212, 222, 227], [236, 243, 254, 264, 269], [278, 285, 296, 306, 311]].getD b []
    |>.getD j 0
/-- The pc of the guarded `kv_ready` arrive of block `b`. -/
@[expose] def arrPc (b : Fin 3) : Nat := [193, 237, 279].getD b 0
/-- The pcs of the two block-table loads of block `b`. -/
@[expose]
def lbPc (b : Fin 3) (h : Fin 2) : Nat := [[197, 220], [241, 262], [283, 304]].getD b [] |>.getD h 0
/-- The pc of the warp-index broadcast of block `b`. -/
@[expose] def pshPc (b : Fin 3) : Nat := [202, 244, 286].getD b 0
/-- The pcs of the four elections of block `b`. -/
@[expose] def pelPc : Fin 3 → Fin 4 → Nat
  | 0, 0 => 203 | 0, 1 => 213 | 0, 2 => 223 | 0, 3 => 228
  | 1, 0 => 245 | 1, 1 => 255 | 1, 2 => 265 | 1, 3 => 270
  | 2, 0 => 287 | 2, 1 => 297 | 2, 2 => 307 | 2, 3 => 312
/-- The pcs of the four elected tensor copies of block `b`. -/
@[expose] def ptcPc (b : Fin 3) (j : Fin 4) : Nat :=
  [[211, 217, 226, 231], [253, 259, 268, 273], [295, 301, 310, 315]].getD b [] |>.getD j 0

/-- The pc of a site. -/
@[expose] def Site.pc : Site → Nat
  | .sMax => 27
  | .ld k => [34, 37, 41].getD k 0
  | .el i => elPc i
  | .init i => initPc i
  | .fnc0 => 179
  | .bar2 => 180
  | .pb b j => pbPc b j
  | .arr b => arrPc b
  | .lb b h => lbPc b h
  | .psh b => pshPc b
  | .pel b j => pelPc b j
  | .ptc b j => ptcPc b j
  | .ldq k => 388 + 2 * k.val
  | .stq i _ => 526 + 6 * i.val
  | .fnc1 => 569
  | .st8 => 570
  | .st9 _ => 571
  | .bar18 => 573
  | .exit => 574

/-- The element of a vector store. -/
@[expose] def Site.sub : Site → Nat
  | .stq _ j => j.val
  | .st9 j => j.val
  | _ => 0

end PTX.Kernels.InklingRelDecode.Proof.Prologue

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Control
open PTX PTX.V5.Core

/-- Only the request words enter a control decision. The six block-table payloads
and the 64 query payloads affect copy coordinates and stored data. -/
structure D where
  site : Site := .sMax
  first : Value := b32 0
  last : Value := b32 0
  seq : Value := b32 0
  elected : Bool := false
  broadcast : Value := b32 0

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Control

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue
open PTX PTX.V5.Core

noncomputable section

open Proof.Prologue

/-! ## The 32-bit word arithmetic of the code

The results of the code's 32-bit integer instructions on the bits registers hold, as Core's rules
compute them (the same terms as the legacy vocabulary). -/

/-- The bits a 32-bit operand reads. -/
abbrev r32 (x : BitVec 64) : BitVec 64 := truncBits 32 x
/-- The bits of a 32-bit immediate. -/
abbrev i32 (n : Int) : BitVec 64 := truncBits 32 (BitVec.ofInt 64 n)
abbrev add32 (x y : BitVec 64) : BitVec 64 := truncBits 32 (r32 x + r32 y)
abbrev addi (x : BitVec 64) (n : Int) : BitVec 64 := truncBits 32 (r32 x + i32 n)
abbrev sub32 (x y : BitVec 64) : BitVec 64 := truncBits 32 (r32 x - r32 y)
abbrev min32 (x y : BitVec 64) : BitVec 64 :=
  if compare .lt .s 32 (r32 x) (r32 y) then r32 x else r32 y
abbrev shrs (x : BitVec 64) (n : Int) : BitVec 64 :=
  truncBits 32 (BitVec.ofInt 64 (toSigned 32 (r32 x) / 2 ^ min (i32 n).toNat 32))
abbrev shru (x : BitVec 64) (n : Int) : BitVec 64 :=
  if (i32 n).toNat ≥ 32 then 0 else r32 x >>> (i32 n).toNat
abbrev andi (x : BitVec 64) (n : Int) : BitVec 64 := r32 x &&& i32 n
abbrev not32 (x : BitVec 64) : BitVec 64 := truncBits 32 (~~~ r32 x)
abbrev scmp (c : Cmp) (k : IType) (x y : BitVec 64) : Bool := compare c k 32 (r32 x) (r32 y)
abbrev scmpi (c : Cmp) (k : IType) (x : BitVec 64) (n : Int) : Bool :=
  compare c k 32 (r32 x) (i32 n)

/-- The 64-bit pattern a register holding `v` reads as before truncation: the integer itself, the
bit pattern of a value that has one, none for a pointer or a value without one. -/
@[expose] def bitsOf : Value → Option (BitVec 64)
  | .bits _ x => some x
  | .ptr .. => none
  | v => v.bitPattern.map (BitVec.ofNat 64)

/-- The 32 low bits, when an integer operand can be read. -/
abbrev word (v : Value) : BitVec 64 := truncBits 32 ((bitsOf v).getD 0)

/-- `b32` of a word taken modulo `2 ^ 32`. -/
abbrev u32 (n : Nat) : Value := b32 (n % 2 ^ 32)

/-! ## Transitions (the legacy `Prologue.Control.next`) -/

open Proof.Prologue.Control (D)

/-- The tag on the left operand of sub.s32 survives a successful pointer subtraction. -/
@[expose] def subValue (a b : Value) : Value :=
  match a with
  | .ptr _ gen sp off =>
    .ptr 32 gen sp (BitVec.ofInt 64 ((off.toNat : Int) - toSigned 32 (word b)))
  | _ => .bits 32 (sub32 (word a) (word b))

@[expose] def qlen (d : D) := word (subValue d.last d.first)
@[expose] def past (d : D) := word (subValue d.seq (subValue d.last d.first))

/-- Signed division by 128 rounds toward zero. The instruction sequence biases a
negative numerator before the arithmetic shift. -/
@[expose] def div128 (x : BitVec 64) := shrs (add32 x (shru (shrs x 31) 25)) 7

@[expose] def iters (splits split : Nat) (blocks : BitVec 64) :=
  let denom := BitVec.ofNat 64 splits
  let num := add32 (add32 denom (not32 (BitVec.ofNat 64 split))) blocks
  intBits 32 ((intOf .s 32 (r32 num)).tdiv (intOf .s 32 (r32 denom)))

@[expose] def positive (x : BitVec 64) := if scmpi .gt .s x 0 then r32 x else 0

@[expose] def preload (splits split : Nat) (d : D) :=
  let all := positive (iters splits split (div128 (addi (word d.seq) 127)))
  let old := positive (iters splits split (div128 (past d)))
  (min32 old all).toNat

/-- Each 16-load group serves one of four rows separated by 16. -/
@[expose] def queryOn (tid group : Nat) (d : D) : Bool :=
  let row := tid/8%16 + 16*group
  decide (row < 60) && scmp .gt .s (qlen d) (BitVec.ofNat 64 (row*10923/65536))

@[expose] def querySite (tid : Nat) (d : D) (group : Nat) : Site :=
  if group ≤ 0 && queryOn tid 0 d then .ldq 0
  else if group ≤ 1 && queryOn tid 1 d then .ldq 16
  else if group ≤ 2 && queryOn tid 2 d then .ldq 32
  else if group ≤ 3 && queryOn tid 3 d then .ldq 48
  else .stq 0 0

@[expose] def afterInit (i : Fin 12) : Site := if h : i.val+1 < 12 then .el ⟨_,h⟩ else .fnc0

@[expose] def afterCopy (d : D) (tid n : Nat) (b : Fin 3) : Fin 4 → Site
  | 0 => .pb b 2
  | 1 => .lb b 1
  | 2 => .pb b 4
  | 3 => if h : b.val+1 < 3 then
      if (if b.val=0 then n≠1 else ¬n<3) then .pb ⟨_,h⟩ 0 else querySite tid d 0
    else querySite tid d 0

@[expose] def afterQuery (d : D) (tid : Nat) (j : Fin 64) : Site :=
  if h : j.val+1 < 64 then
    if (j.val+1)%16=0 then querySite tid d ((j.val+1)/16) else .ldq ⟨_,h⟩
  else .stq 0 0

@[expose] def afterStore (i : Fin 8) (j : Fin 4) : Site :=
  if h : j.val+1 < 4 then .stq i ⟨_,h⟩
  else if h : i.val+1 < 8 then .stq ⟨_,h⟩ 0 else .fnc1

/-- The control successor retains a rebuilt request value with its original tag.
An invalid byte list makes the concrete load continuation fault. -/
@[expose] def next (Q : Params) (L : Launch) (g : Nat) (d : D) (ev : Event) :
    Option (Option D) :=
  let tid := g % L.block
  let n := preload Q.splits ((L.ctaidOf (g/L.block)).get .x) d
  let go := fun s => some (some {d with site := s})
  let elect := fun (choose : Bool → Site) => match ev.kind with
    | .elect _ _ leader =>
      let won := laneOf L g == leader
      some (some {d with site := choose won, elected := won})
    | _ => none
  match d.site with
  | .sMax => go (.ld 0)
  | .ld i => match ev.kind with
    | .rd _ bs =>
      let v := (rebuild 3 bs).toOption.getD (b32 0)
      match i with
      | 0 => some (some {d with first := v, site := .ld 1})
      | 1 => some (some {d with last := v, site := .ld 2})
      | 2 => some (some {d with seq := v, site := .el 0})
    | _ => none
  | .el i => elect fun won => if tid < 32 && won then .init i else afterInit i
  | .init i => go (afterInit i)
  | .fnc0 => go .bar2
  | .bar2 => go (if n = 0 then querySite tid d 0 else .pb 0 0)
  | .pb b 0 => go (if tid%128=0 then .arr b else .lb b 0)
  | .pb b 1 => go (.psh b)
  | .pb b 2 => go (.pel b 1)
  | .pb b 3 => go (.pel b 2)
  | .pb b 4 => go (.pel b 3)
  | .arr b => go (.lb b 0)
  | .lb b 0 => go (.pb b 1)
  | .lb b 1 => go (.pb b 3)
  | .psh b =>
    let payload := match ev.kind with | .shfl _ _ _ _ recv _ => recv | _ => d.broadcast
    some (some {d with site := .pel b 0, broadcast := payload})
  | .pel b j => elect fun won => if tid%128 < 64 && won then .ptc b j else afterCopy d tid n b j
  | .ptc b j => go (afterCopy d tid n b j)
  | .ldq j => go (afterQuery d tid j)
  | .stq i j => go (afterStore i j)
  | .fnc1 => go .st8
  | .st8 => go (.st9 0)
  | .st9 0 => go (.st9 1)
  | .st9 1 => go .bar18
  | .bar18 => go .exit
  | .exit => some none

/-- The initial zero moves precede the first loads. An elected initialization or
copy and a guarded query load can only be a site with its guard true. -/
@[expose] def Inv (t : Nat) (d : D) : Prop :=
  match d.site with
  | .sMax | .ld 0 => d.first = b32 0 ∧ d.last = b32 0 ∧ d.seq = b32 0
  | .ld 1 => d.last = b32 0 ∧ d.seq = b32 0
  | .ld 2 => d.seq = b32 0
  | .init _ => t < 32 ∧ d.elected = true
  | .arr _ => t%128 = 0
  | .ptc _ _ => t%128 < 64 ∧ d.elected = true
  | .ldq j => queryOn t (j.val/16) d = true
  | _ => True

/-- The subtraction at 38 reads the first word as bits. At 42 the length is
the right operand, so a surviving length is the integer result of pc 38. -/
@[expose] def Payload (d : D) : Prop :=
  (41 ≤ d.site.pc → (bitsOf d.first).isSome) ∧
  (130 ≤ d.site.pc → ∃ x, subValue d.last d.first = .bits 32 x)

/-- **The invariant of the native machine**: the legacy `Inv` with the legacy payload condition
(the legacy `checkedCode` strengthens `code` with `Payload` the same way). -/
@[expose] def inv (L : Launch) (g : Nat) (d : D) : Prop := Inv (g % L.block) d ∧ Payload d

/-- The first state: the `setmaxnreg` at pc 27. -/
@[expose] def init : D := {}

/-! ## Anchors in the decoded program -/

/-- The instruction at `pc`. -/
@[expose] def instrAt (pc : Nat) : Instr := kernel.code[pc]?.getD ⟨none, .ret⟩

/-- The registers an operation writes. -/
@[expose] def writesOf : Op → List Nat
  | .int i => i.dsts.filterMap id
  | .move m => m.dsts.filterMap id
  | .cvt c => [c.d]
  | .mem a => a.dsts.filterMap id
  | .warp w => w.dsts.filterMap id
  | _ => []

/-- The `k`-th register the instruction at `pc` writes. -/
@[expose] def dstAt (pc k : Nat) : Nat := ((writesOf (instrAt pc).op)[k]?).getD 0

/-- The guard register of the instruction at `pc`. -/
@[expose] def guardAt (pc : Nat) : Nat := ((instrAt pc).guard.map Prod.fst).getD 0

/-- The base register of the address of the memory access at `pc`. -/
@[expose] def baseAt (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .mem a => match a.addr.base with | .reg r _ => r | _ => 0
  | _ => 0

/-- The destination register of the tensor copy at `pc`. -/
@[expose] def copyDstAt (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .cpTensor _ _ d .. => d
  | _ => 0

/-- The address register of the `mbarrier.init` at `pc`. -/
@[expose] def mbarAt (pc : Nat) : Nat :=
  match (instrAt pc).op with | .mbarInit r _ _ => r | _ => 0

/-- The registers the prologue writes (pcs 27 to 574). -/
@[expose] def prologueWrites : List Nat :=
  (List.range' 27 548).flatMap fun pc => writesOf (instrAt pc).op

section Regs
/-- The CTA coordinates (`mov.u32 _, %ctaid.{x,y,z}`, pcs 28 to 30). -/
abbrev regX : Nat := dstAt (Site.pc .sMax + 1) 0
abbrev regY : Nat := dstAt (Site.pc .sMax + 2) 0
abbrev regZ : Nat := dstAt (Site.pc .sMax + 3) 0
/-- The request's first word (the load of pc 34). -/
abbrev regFirst : Nat := dstAt (Site.pc (.ld 0)) 0
/-- The query length (`sub.s32`, pc 38). -/
abbrev regLen : Nat := dstAt (Site.pc (.ld 1) + 1) 0
/-- The words past the request's first token (`sub.s32`, pc 42). -/
abbrev regPrior : Nat := dstAt (Site.pc (.ld 2) + 1) 0
/-- The bias count (pc 45), the past words divided by 128 (pc 49), the bias offset (pc 55). -/
abbrev regNbias : Nat := dstAt (Site.pc (.ld 2) + 4) 0
abbrev regPast7 : Nat := dstAt (Site.pc (.ld 2) + 8) 0
abbrev regBiasOff : Nat := dstAt (Site.pc (.ld 2) + 14) 0
/-- `splits + ~split` (pc 57), the signed block count (pc 59) and its clamp at 0 (pc 60). -/
abbrev regShift : Nat := dstAt (Site.pc (.ld 2) + 16) 0
abbrev regNum : Nat := dstAt (Site.pc (.ld 2) + 18) 0
abbrev regLimit : Nat := dstAt (Site.pc (.ld 2) + 19) 0
/-- `tid & 127` (pc 61) and `ctaid.y * 6` (pc 100). -/
abbrev regTid127 : Nat := dstAt (Site.pc (.ld 2) + 20) 0
abbrev regHead6 : Nat := dstAt (Site.pc (.ld 2) + 59) 0
/-- The guard of query row group `k` (`%p81`, `%p82`, `%p83`, `%p84`). -/
abbrev regQry (k : Fin 4) : Nat := guardAt (Site.pc (.ldq ⟨16 * k.val, by omega⟩))
/-- `warp == 0` (`setp.eq.b32`, pc 129). -/
abbrev regWarp0 : Nat := dstAt (Site.pc (.el 0) - 1) 0
/-- The shared base (`mov.b32 _, global_smem`, pc 132). -/
abbrev regSmem : Nat := dstAt (Site.pc (.el 0) + 2) 0
/-- The address register of mbarrier `j` and the guard of its initialization. -/
abbrev regMbar (j : Fin 12) : Nat := mbarAt (Site.pc (.init j))
abbrev regInitG (j : Fin 12) : Nat := guardAt (Site.pc (.init j))
/-- The preload count (pc 184), its minimum with 3 (pc 185), `split << 7` (pc 187) and the
arrival predicate `tid % 128 == 0` (pc 188). -/
abbrev regN : Nat := dstAt (Site.pc .bar2 + 4) 0
abbrev regN3 : Nat := dstAt (Site.pc .bar2 + 5) 0
abbrev regSplit128 : Nat := dstAt (Site.pc .bar2 + 7) 0
abbrev regArrG : Nat := dstAt (Site.pc .bar2 + 8) 0
/-- `tid % 128 < 64` (pc 204) and the guard of copy `(b, j)`. -/
abbrev regLow64 : Nat := dstAt (Site.pc (.pel 0 0) + 1) 0
abbrev regCopyG (b : Fin 3) (j : Fin 4) : Nat := guardAt (Site.pc (.ptc b j))
/-- The token count (pc 316), the LSE and output bases (pcs 317, 318), the TMEM column base of
the softmax (pc 319) and the zero half of the query loads (pc 386). -/
abbrev regTokens : Nat := dstAt (Site.pc (.ptc 2 3) + 1) 0
abbrev regLse : Nat := dstAt (Site.pc (.ptc 2 3) + 2) 0
abbrev regOut : Nat := dstAt (Site.pc (.ptc 2 3) + 3) 0
abbrev regBase256 : Nat := dstAt (Site.pc (.ptc 2 3) + 4) 0
abbrev regZero16 : Nat := dstAt (Site.pc (.ldq 0) - 2) 0
/-- The address of the published block counts (pc 572). -/
abbrev regFinal : Nat := dstAt (Site.pc .bar18 - 1) 0
/-- The address registers of the request loads (`%rd2055` to `%rd2057`) and the request's byte
offset `4 * req` (`mul.wide.u32`, pc 31). -/
abbrev regReq (i : Fin 3) : Nat := baseAt (Site.pc (.ld i))
abbrev regReq4 : Nat := dstAt (Site.pc .sMax + 4) 0
/-- The swizzled lane base of the query stores (pc 520) and the address register of store `i`. -/
abbrev regQBase : Nat := dstAt (Site.pc (.stq 0 0) - 6) 0
abbrev regStq (i : Fin 8) : Nat := baseAt (Site.pc (.stq i 0))
/-- The block-table row of the request (`mad.wide.s32`, pc 191), the shifted offset of preload
block `b` (`%r1912`, `%r712`, `%r734`), the address register of block-table load `(b, h)`, the
base of the copies of block `b` (`%r682`, `%r718`, `%r740`) and the destination of copy
`(b, j)`. -/
abbrev regBtRow : Nat := dstAt (Site.pc (.pb 0 0) - 1) 0
@[expose] def regOff : Fin 3 → Nat
  | 0 => regSplit128
  | 1 => dstAt (Site.pc (.arr 1) - 2) 0
  | 2 => dstAt (Site.pc (.arr 2) - 2) 0
abbrev regBlk (b : Fin 3) (h : Fin 2) : Nat := baseAt (Site.pc (.lb b h))
@[expose] def regCb : Fin 3 → Nat
  | 0 => dstAt (Site.pc (.pel 0 0) + 5) 0
  | 1 => dstAt (Site.pc (.pel 1 0) + 4) 0
  | 2 => dstAt (Site.pc (.pel 2 0) + 4) 0
abbrev regDst (b : Fin 3) (j : Fin 4) : Nat := copyDstAt (Site.pc (.ptc b j))
/-- The lane's column offset `tid % 8 * 8` (pc 65), the row pointer of query row group `gp`
(`mad.wide.u32`, pcs 125 to 128) and the address register of query load `j`. -/
abbrev regLaneCol : Nat := dstAt (Site.pc (.ld 2) + 24) 0
abbrev regQPtr (gp : Fin 4) : Nat := dstAt (Site.pc (.ld 2) + 84 + gp.val) 0
abbrev regLane (j : Fin 64) : Nat := baseAt (Site.pc (.ldq j))
/-- The register the warp-index broadcast of block `b` writes. -/
abbrev regBc (b : Fin 3) : Nat := dstAt (Site.pc (.psh b)) 0
end Regs

/-! ## Register values -/

section Values
variable (Q : Params) (L : Launch) (g : Nat)

/-- The thread's index in its CTA and the CTA's coordinates. -/
abbrev tidOf : Nat := g % L.block
abbrev ctaX : Nat := (L.ctaidOf (g / L.block)).get .x
abbrev ctaY : Nat := (L.ctaidOf (g / L.block)).get .y
abbrev ctaZ : Nat := (L.ctaidOf (g / L.block)).get .z

/-- The query length and the words past the request's first token. -/
@[expose] def lenV (d : D) : Value := subValue d.last d.first
@[expose] def priorV (d : D) : Value := subValue d.seq (lenV d)
/-- `seq + 127` and its bias toward zero. -/
@[expose] def seq127 (d : D) : BitVec 64 := addi (word d.seq) 127
@[expose] def biased (d : D) : BitVec 64 := add32 (seq127 d) (shru (shrs (seq127 d) 31) 25)
/-- `splits + ~split`. -/
@[expose] def shiftW : BitVec 64 :=
  add32 (BitVec.ofNat 64 Q.splits) (not32 (BitVec.ofNat 64 (ctaX L g)))
/-- The signed number of the split's key blocks. -/
@[expose] def numW (d : D) : BitVec 64 := iters Q.splits (ctaX L g) (div128 (seq127 d))

/-- The offset of mbarrier `j` in the shared window. -/
@[expose] def mbarOff (j : Fin 12) : Nat :=
  [213216, 213248, 213224, 213256, 213232, 213264, 213280, 213296, 213288, 213304, 213312,
    213328].getD j.val 0

/-- The TMEM column base of the softmax: `w + 256`, a pointer stays a pointer. -/
@[expose] def addBase (v : Value) (δ : Nat) : Value :=
  match v with
  | .ptr _ gen target off => .ptr 32 gen target (BitVec.ofInt 64 ((off.toNat : Int) + δ))
  | _ => b32 (((word v).toNat + δ) % 2 ^ 32)

/-- The number of blocks the prologue preloads (`min(blocks before the split, blocks)`). -/
abbrev preN (d : D) : Nat := preload Q.splits (ctaX L g) d

/-- The request index of the CTA (`%ctaid.z` as a 32-bit word). -/
abbrev reqOf : Nat := ctaZ L g % 2 ^ 32

/-- The addresses of the three request words: `cu_seqlens_q[req]`, `cu_seqlens_q[req + 1]` and
`seq_lens[req]`. -/
@[expose] def reqAddr : Fin 3 → Nat
  | 0 => Q.cuBase + 4 * reqOf L g
  | 1 => Q.cuBase + 4 * (reqOf L g + 1)
  | 2 => Q.seqBase + 4 * reqOf L g

/-- The block-table row of the request: `btBase + 4 * (strideBt * req)` with the signed row
offset. -/
@[expose] def btRowN : Nat := sx (Q.strideBt * reqOf L g) * 4 + Q.btBase

/-- The element offset (shifted by 7) of the first key of preload block `b`. -/
@[expose] def blkOff : Fin 3 → Nat
  | 0 => ctaX L g * 128
  | 1 => (Q.splits + ctaX L g) * 128
  | 2 => Q.splits * 256 + ctaX L g * 128

/-- The block-table index of preload block `b` (`shr.s32 _, 6`). -/
@[expose] def blkIdx (b : Fin 3) : Nat := (shrs (BitVec.ofNat 64 (blkOff Q L g b % 2^32)) 6).toNat

/-- The address of the block-table entry of half `h` of preload block `b`. -/
@[expose] def blkAddr (b : Fin 3) : Fin 2 → Nat
  | 0 => sx (blkIdx Q L g b) * 4 + btRowN Q L g
  | 1 => sx (blkIdx Q L g b) * 4 + btRowN Q L g + 4

/-- The shared base of the copies of a preload block: the half tile of the broadcast's low bit. -/
@[expose] def copyBaseN (d : D) : Nat := L.sharedBase + 16384 * ((word d.broadcast).toNat % 2)

/-- The offset of copy `j` of preload block `b` from the copy base. -/
@[expose] def copyOff (b : Fin 3) (j : Fin 4) : Nat :=
  32768 * b.val + 98304 * (j.val % 2) + 8192 * (j.val / 2)

/-- Query row group `gp` of lane `tid`: the token of its row and the sixteen-bit row sum. -/
@[expose] def qTokN (tid gp : Nat) : Nat := (tid / 8 % 16 + 16 * gp) * 10923 / 65536
@[expose] def qSumN (tid gp : Nat) : Nat :=
  tid / 8 % 16 + (if gp = 3 then 48 else 0) + 2 * qTokN tid gp

/-- The row origin of query row group `gp`: the query base plus the doubled signed product of
the row stride and the token. -/
@[expose] def qOrigN (d : D) (gp : Nat) : Nat :=
  Q.qBase + 2 * (sx Q.strideQ *
    sx (add32 (word d.first) (BitVec.ofNat 64 (qTokN (tidOf L g) gp))).toNat)

/-- The head offset (in elements) of query row group `gp`. -/
@[expose] def qHoffN (gp : Nat) : Nat :=
  (ctaY L g * 6 + qSumN (tidOf L g) gp % 8) % 2 ^ 32 * 128 % 2 ^ 32

/-- The row pointer of query row group `gp`. -/
@[expose] def qPtrN (d : D) (gp : Nat) : Nat := qHoffN L g gp * 2 + qOrigN Q L g d gp

/-- The address of query load `j`: the row pointer of its group, the lane's column and the
offset of the element (two halves of eight 16-bit words, 128 bytes apart). -/
@[expose] def qLaneN (d : D) (j : Nat) : Nat :=
  qPtrN Q L g d (j / 16) + 16 * (tidOf L g % 8) + (2 * (j % 16 % 8) + 128 * (j % 16 / 8))

/-- The swizzled byte offset of lane `t`'s query words in a 2048-byte group. -/
@[expose] def qSwz (t : Nat) : Nat := ((16 * t) &&& 2032) ^^^ ((2 * t) &&& 112)

/-- The group (a multiple of 2048 bytes from the tile base) of the `i`-th query store. -/
@[expose] def qGroup (i : Nat) : Nat := i % 2 * 4 + i / 2

/-- The shared address of the lane's words of query store `i`. -/
@[expose] def qStoreAddr (i : Fin 8) : Nat :=
  L.sharedBase + qSwz (tidOf L g) + (196608 + 2048 * qGroup i.val)

end Values

/-! ## Contracts and the state predicate -/

open Ref.Startup (regP3 regTid regTmem regWarp regSplits regHeadCols regHeadRows regPageRows
  regStrideBt regBt regKvDesc regSmem regStrideRel regStrideQ regCu regSeq regRel regQ)

/-- **Entry contract**: the registers the startup provides at pc 27 (`Ref.Startup.AtD` at
`.enter .dp`). -/
structure Entry (Q : Params) (L : Launch) (g : Nat) (w : Value) (R0 : Nat → Option Value) :
    Prop where
  p3 : R0 regP3 = some (.pred (decide (g % L.block < 32)))
  tid : R0 regTid = some (b32 (g % L.block))
  tmem : R0 regTmem = some w
  warp : R0 regWarp = some (b32 (g % L.block / 32))
  splits : R0 regSplits = some (b32 Q.splits)
  headCols : R0 regHeadCols = some (b32 Q.headCols)
  headRows : R0 regHeadRows = some (b32 Q.headRows)
  pageRows : R0 regPageRows = some (b32 Q.pageRows)
  strideBt : R0 regStrideBt = some (b32 Q.strideBt)
  bt : R0 regBt = some (b64 Q.btBase)
  kvDesc : R0 regKvDesc = some (.ptr 64 true (.param (param "1")) 0)
  smem : R0 Ref.Startup.regSmem = some (b32 L.sharedBase)
  strideRel : R0 regStrideRel = some (b32 Q.strideRel)
  strideQ : R0 regStrideQ = some (b32 Q.strideQ)
  cu : R0 regCu = some (b64 Q.cuBase)
  seq : R0 regSeq = some (b64 Q.seqBase)
  rel : R0 regRel = some (b64 Q.relBase)
  q : R0 regQ = some (b64 Q.qBase)

/-- **Frame**: every register the prologue does not write holds its startup value. -/
@[expose] def Frame (R0 : Nat → Option Value) (t : TState) : Prop :=
  ∀ r, r ∉ prologueWrites → t.regs r = R0 r

/-- The CTA coordinates. -/
@[expose] def Coords (L : Launch) (g : Nat) (t : TState) : Prop :=
  t.regs regX = some (u32 (ctaX L g)) ∧ t.regs regY = some (u32 (ctaY L g)) ∧
    t.regs regZ = some (u32 (ctaZ L g))

/-- The lane's column offset and the row pointers of the four query row groups (pcs 65 to
128). -/
@[expose] def QPtr (Q : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.regs regLaneCol = some (b32 (tidOf L g % 8 * 8)) ∧
    ∀ gp : Fin 4, t.regs (regQPtr gp) = some (b64 (qPtrN Q L g d gp.val))

/-- The request values of pcs 42 to 129: the first word, the length, the past words and their
bias count and offsets, the block counts, the lane's row data and the query guards. -/
@[expose] def Request (Q : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.regs regFirst = some d.first ∧ t.regs regLen = some (lenV d) ∧
  t.regs regPrior = some (priorV d) ∧
  t.regs regNbias = some (.bits 32 (shru (positive (addi (word (priorV d)) (-1023))) 7)) ∧
  t.regs regPast7 = some (.bits 32 (div128 (word (priorV d)))) ∧
  t.regs regBiasOff = some (.bits 32 (andi (biased d) (-128))) ∧
  t.regs regShift = some (.bits 32 (shiftW Q L g)) ∧
  t.regs regNum = some (.bits 32 (numW Q L g d)) ∧
  t.regs regLimit = some (.bits 32 (positive (numW Q L g d))) ∧
  t.regs regTid127 = some (b32 (tidOf L g % 128)) ∧
  t.regs regHead6 = some (u32 (ctaY L g * 6)) ∧
  t.regs regWarp0 = some (.pred (decide (tidOf L g < 32))) ∧
  (∀ k : Fin 4, t.regs (regQry k) = some (.pred (queryOn (tidOf L g) k.val d))) ∧
  QPtr Q L g d t

/-- The shared base and the addresses of the first `k` mbarriers. -/
@[expose] def Mbars (L : Launch) (k : Nat) (t : TState) : Prop :=
  t.regs regSmem = some (u32 L.sharedBase) ∧
    ∀ j : Fin 12, j.val < k → t.regs (regMbar j) = some (u32 (L.sharedBase + mbarOff j))

/-- The preload counts, `split << 7` and the arrival predicate (pcs 184 to 188). -/
@[expose] def Preload (Q : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.regs regN = some (b32 (preN Q L g d)) ∧ t.regs regN3 = some (b32 (min 3 (preN Q L g d))) ∧
  t.regs regSplit128 = some (u32 (ctaX L g * 128)) ∧
  t.regs regArrG = some (.pred (decide (tidOf L g % 128 = 0)))

/-- `tid % 128 < 64` (pc 204, the issuing threads' predicate of the copies). -/
@[expose] def Low64 (L : Launch) (g : Nat) (t : TState) : Prop :=
  t.regs regLow64 = some (.pred (decide (tidOf L g % 128 < 64)))

/-- The words loaded at pcs 316 to 319 and the zero half of pc 386. -/
@[expose] def Tail (Q : Params) (w : Value) (t : TState) : Prop :=
  t.regs regTokens = some (u32 Q.nTok) ∧ t.regs regLse = some (b64 Q.lseBase) ∧
  t.regs regOut = some (b64 Q.oBase) ∧ t.regs regBase256 = some (addBase w 256) ∧
  t.regs regZero16 = some (.bits 16 0)

/-- The address of the published block counts (pc 572). -/
@[expose] def Final (L : Launch) (t : TState) : Prop :=
  t.regs regFinal = some (u32 (L.sharedBase + 212992))

/-- The pc that writes the address register of block-table load `(b, h)`. -/
@[expose] def blkPc (b : Fin 3) (h : Fin 2) : Nat :=
  [[195, 218], [239, 260], [281, 302]].getD b.val [] |>.getD h.val 0

/-- The pc that writes the shifted offset of preload block `b`. -/
@[expose] def offPc (b : Fin 3) : Nat := [187, 235, 277].getD b.val 0

/-- The pc that writes the copy base of preload block `b`. -/
@[expose] def cbPc (b : Fin 3) : Nat := [208, 249, 291].getD b.val 0

/-- Whether the copy base of block `b` is named at a site of pc `pc`: from its computation to the
last copy of the block. -/
@[expose] def cbLive (b : Fin 3) (pc : Nat) : Bool :=
  decide (cbPc b < pc) && decide (pc ≤ ptcPc b 3)

/-- The address registers of the preload: the block-table row, the shifted offset of block `b`,
the address of block-table load `(b, h)`, the copy base of block `b` and the broadcast word of
block `b`. -/
inductive AKey where
  | bt
  | off (b : Fin 3)
  | blk (b : Fin 3) (h : Fin 2)
  | cb (b : Fin 3)
  | bc (b : Fin 3)

/-- The number of an address key. -/
@[expose] def AKey.code : AKey → Nat
  | .bt => 0
  | .off b => 1 + b.val
  | .blk b h => 4 + 2 * b.val + h.val
  | .cb b => 10 + b.val
  | .bc b => 13 + b.val

/-- The register of an address key. -/
@[expose] def AKey.reg : AKey → Nat
  | .bt => regBtRow
  | .off b => regOff b
  | .blk b h => regBlk b h
  | .cb b => regCb b
  | .bc b => regBc b

/-- Whether a site of pc `pc` names the register: after its write (within its block, for a copy
base). -/
@[expose] def AKey.live : AKey → Nat → Bool
  | .bt, pc => decide (191 < pc)
  | .off b, pc => decide (offPc b < pc)
  | .blk b h, pc => decide (blkPc b h < pc)
  | .cb b, pc => cbLive b pc
  | .bc b, pc => decide (pshPc b < pc) && decide (pc ≤ ptcPc b 3)

/-- The value of an address key's register. -/
@[expose] def AKey.val (Q : Params) (L : Launch) (g : Nat) (d : D) : AKey → Value
  | .bt => b64 (btRowN Q L g)
  | .off b => u32 (blkOff Q L g b)
  | .blk b h => b64 (blkAddr Q L g b h)
  | .cb _ => u32 (copyBaseN L d)
  | .bc _ => d.broadcast

/-- **The preload's address registers** written before the site. -/
@[expose] def PreAddr (Q : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  ∀ k : AKey, k.live (Site.pc d.site) = true → t.regs k.reg = some (k.val Q L g d)

/-- Whether the preload site follows the computation of `tid % 128 < 64` (pc 204). -/
@[expose] def lowSet : Site → Bool
  | .pb b j => b.val ≠ 0 || j.val ≥ 2
  | .arr b | .psh b => b.val ≠ 0
  | .lb b h => b.val ≠ 0 || h.val ≠ 0
  | .pel b j => b.val ≠ 0 || j.val ≠ 0
  | .ptc _ _ => true
  | _ => false

/-- The preload state shared by the sites of pcs 181 to 315. -/
@[expose] def Pre5 (Q : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  Coords L g t ∧ Request Q L g d t ∧ Mbars L 12 t ∧ Preload Q L g d t ∧
    (lowSet d.site = true → Low64 L g t) ∧ PreAddr Q L g d t

/-- The query and store state of pcs 388 to 572. -/
@[expose] def Post5 (Q : Params) (L : Launch) (g : Nat) (w : Value) (d : D) (t : TState) : Prop :=
  Coords L g t ∧ Request Q L g d t ∧ Mbars L 12 t ∧ Preload Q L g d t ∧ Tail Q w t

/-- The address register of request load `i` and the request's byte offset (pcs 31 to 39). -/
@[expose] def ReqRegs (Q : Params) (L : Launch) (g : Nat) (i : Fin 3) (t : TState) : Prop :=
  t.regs (regReq i) = some (b64 (reqAddr Q L g i)) ∧
    (i.val < 2 → t.regs regReq4 = some (b64 (4 * reqOf L g)))

/-- The lane base of the query stores and the address of store `i` (pcs 520 to 568). -/
@[expose] def StoreRegs (L : Launch) (g : Nat) (i : Fin 8) (t : TState) : Prop :=
  t.regs regQBase = some (u32 (L.sharedBase + qSwz (tidOf L g))) ∧
    t.regs (regStq i) = some (u32 (qStoreAddr L g i))

/-- The addresses of the 64 query loads (pcs 321 to 385). -/
@[expose] def QLanes (Q : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  ∀ j : Fin 64, t.regs (regLane j) = some (b64 (qLaneN Q L g d j.val))

/-- The registers a state names beyond the frame. -/
@[expose] def Regs (Q : Params) (L : Launch) (g : Nat) (w : Value) (d : D) (t : TState) : Prop :=
  match d.site with
  | .sMax => True
  | .ld 0 => Coords L g t ∧ ReqRegs Q L g 0 t
  | .ld 1 => Coords L g t ∧ t.regs regFirst = some d.first ∧ ReqRegs Q L g 1 t
  | .ld 2 => Coords L g t ∧ t.regs regFirst = some d.first ∧ t.regs regLen = some (lenV d) ∧
    ReqRegs Q L g 2 t
  | .el i =>
    Coords L g t ∧ Request Q L g d t ∧ (i.val ≠ 0 → Mbars L i.val t)
  | .init i =>
    Coords L g t ∧ Request Q L g d t ∧ Mbars L (i.val + 1) t ∧
      t.regs (regInitG i) = some (.pred (decide (tidOf L g < 32) && d.elected))
  | .fnc0 | .bar2 => Coords L g t ∧ Request Q L g d t ∧ Mbars L 12 t
  | .pb _ _ | .arr _ | .lb _ _ | .psh _ | .pel _ _ => Pre5 Q L g d t
  | .ptc b j =>
    Pre5 Q L g d t ∧
      t.regs (regCopyG b j) = some (.pred (decide (tidOf L g % 128 < 64) && d.elected)) ∧
      t.regs (regDst b j) = some (u32 (copyBaseN L d + copyOff b j))
  | .stq i _ => Post5 Q L g w d t ∧ StoreRegs L g i t
  | .ldq _ => Post5 Q L g w d t ∧ QLanes Q L g d t
  | .fnc1 | .st8 | .st9 _ => Post5 Q L g w d t
  | .bar18 | .exit => Post5 Q L g w d t ∧ Final L t

/-- **The concrete states of a prologue state**: the startup's register file `R0` meets the entry
contract, every register the prologue does not write keeps its `R0` value, the thread is at the
site's pc and sub-step with no pending accumulation or fault, and the registers of `Regs` hold. -/
@[expose] def AtR (Q : Params) (L : Launch) (g : Nat) (w : Value) (R0 : Nat → Option Value)
    (d : D) (t : TState) : Prop :=
  t.pc = Site.pc d.site ∧ t.sub = Site.sub d.site ∧ t.acc = [] ∧
    t.fault = none ∧ Entry Q L g w R0 ∧ Frame R0 t ∧ Regs Q L g w d t

@[expose] def AtD (Q : Params) (L : Launch) (g : Nat) (w : Value) (d : D) (t : TState) : Prop :=
  ∃ R0, AtR Q L g w R0 d t

theorem atD_pc {Q : Params} {L : Launch} {g : Nat} {w : Value} {d : D} {t : TState}
    (h : AtD Q L g w d t) : t.pc = Site.pc d.site := by
  obtain ⟨_, h⟩ := h; exact h.1

theorem atD_fault {Q : Params} {L : Launch} {g : Nat} {w : Value} {d : D} {t : TState}
    (h : AtD Q L g w d t) : t.fault = none := by
  obtain ⟨_, h⟩ := h; exact h.2.2.2.1

/-! ## Guards -/

/-- The value of the guard of a guarded site. -/
@[expose] def guardVal (L : Launch) (g : Nat) (d : D) : Bool :=
  match d.site with
  | .init _ => decide (tidOf L g < 32) && d.elected
  | .arr _ => decide (tidOf L g % 128 = 0)
  | .ptc _ _ => decide (tidOf L g % 128 < 64) && d.elected
  | .ldq j => queryOn (tidOf L g) (j.val / 16) d
  | _ => true

/-- The sites whose instruction is guarded. -/
@[expose] def guarded : Site → Bool
  | .init _ | .arr _ | .ptc _ _ | .ldq _ => true
  | _ => false

/-- The guard a site's instruction may carry: none, or its guard register when it holds. -/
@[expose] def guardOk (L : Launch) (g : Nat) (d : D) (gd : Option (Nat × Bool)) : Prop :=
  gd = none ∨ (guarded d.site = true ∧ gd = some (guardAt (Site.pc d.site), false) ∧
    guardVal L g d = true)

theorem guard_arr (k : Fin 3) : guardAt (Site.pc (.arr k)) = regArrG := by
  revert k; decide +kernel

theorem guard_ldq (j : Fin 64) :
    guardAt (Site.pc (.ldq j)) = regQry ⟨j.val / 16, by omega⟩ := by
  revert j; decide +kernel

/-- The guard registers of the guarded sites hold their values. -/
theorem guardReg {Q : Params} {L : Launch} {g : Nat} {w : Value} {d : D} {t : TState}
    (h : AtD Q L g w d t) (hs : guarded d.site = true) :
    t.regs (guardAt (Site.pc d.site)) = some (.pred (guardVal L g d)) := by
  obtain ⟨_, -, -, -, -, -, -, hr⟩ := h
  obtain ⟨s, a, b, c, e, f⟩ := d
  cases s with
  | init i => exact hr.2.2.2
  | arr k =>
    obtain ⟨-, -, -, ⟨-, -, -, h⟩, -⟩ := hr
    rw [guard_arr]; exact h
  | ptc k j => exact hr.2.1
  | ldq j =>
    obtain ⟨⟨-, ⟨-, -, -, -, -, -, -, -, -, -, -, -, hq, -⟩, -⟩, -⟩ := hr
    rw [guard_ldq]; exact hq _
  | _ => simp [guarded] at hs

theorem guardOk_sound {Q : Params} {L : Launch} {g : Nat} {w : Value} {d : D} {t : TState}
    {gd : Option (Nat × Bool)} (h : AtD Q L g w d t) (hg : guardOk L g d gd) :
    guardHolds t gd = .ok true := by
  rcases hg with rfl | ⟨hs, rfl, hv⟩
  · rfl
  · have hr := guardReg h hs
    rw [hv] at hr
    simp [guardHolds, readReg, hr, bind, Except.bind, pure, Except.pure]

/-! ## The machine -/

/-- **The prologue as a deferred V5 site machine** for data thread `g` with TMEM base word `w`:
the states, successors and invariant of the legacy `Prologue.Control.checkedCode` (transcribed
Flow-free), the concrete states `AtD`. -/
@[expose, reducible] def machine (Q : Params) (L : Launch) (g : Nat) (w : Value) :
    V5.SiteMachine .deferred kernel Assumptions.all L g where
  D := D
  init := init
  pc d := Site.pc d.site
  sub d := Site.sub d.site
  AtD := AtD Q L g w
  atD_pc h := atD_pc h
  atD_fault h := atD_fault h
  guardOk := guardOk L g
  guardOk_sound h hg := guardOk_sound h hg
  inv := inv L g
  next := next Q L g

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue

end

end
