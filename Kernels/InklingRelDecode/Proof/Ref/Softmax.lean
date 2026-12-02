-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Core.Values
public import Lemmas.V5.Machine
public import Lemmas.Hw.Register.RegisterFrame
public import Lemmas.V5.Cert.SymExec
import Tactics.KernelRfl
public import Lemmas.V5.Core.Exec
import Lemmas.V5.Cert.ShardLookup
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Contracts
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Proof.Lib.CodeWrites

/-! ## Ref.Softmax -/

section

public section

/-! # The softmax warps of the Inkling decode kernel: register-table-free definitions

The softmax role runs on the four data warps (threads 0 to 127) from the prologue hand-off at
pc 574 (`setmaxnreg.inc 256`) to the first epilogue poll at pc 2565. It loads the relative bias
of its first key block (`.pre j`), then runs one round per key block: the prefetch of the next
block's bias (`.nxt j`), the `s_ready` poll, the S tile, the masked maximum, exponentials and
sums, the `o_done` poll, the cross-warp maximum through shared memory, the optional O rescale,
and the P store with its `p_ready` arrival.

This module is Flow-free. Its first part holds the transition system that the legacy
register-table machine `Softmax.Control.code` (`Proof/Softmax/Control/Machine.lean`) and the
native V5 machine share: the hand-off record `Entry`, the carried words `Carry`, the abstract
states `D`, the transition `next` and the invariant `Inv`. The second part defines the native
V5 site machine `Ref.Softmax.machine`: the site pcs, register anchors read from
`Decoded.kernel`, and the semantic concrete-state predicate `AtD`.

## Entry contract (pc 574, `Site.setMaxReg`)

The machine is parameterised by the register file `R0` that the prologue hands over. `EntryRegs`
states what the prologue must provide (the same values as the legacy `scalarValue` table): the
thread index `%r1`, the request length `%r20`, the split `%r17`, the first bias block `%r22`, the
block count `%r25` and its nonnegative part `%r26`, the split count `%r71`, the head base `%r29`
and the lead predicate `%p177` (`t % 128 = 0`). At `.setMaxReg` the state predicate asks only the
pc, no pending access or fault and the frame `Frame R0 t`.

## Exit contract (pc 2565, `Site.epilogue`)

At `.epilogue` (`next` returns `some none`) the thread is at pc 2565 with no pending access or
fault, every register the softmax code never writes holds its `R0` value (`Frame R0 t`), and the
softmax-written registers the epilogue reads hold: the row predicate `%p175` (`validRow`), the
skip predicate `%p173` (no key block), the token `%r35`, the head `%r36`, the column offset
`%rd8` and the poll parity `%r1299` (zero).
-/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.V5.Core

/-- The register value a 32-bit load produces from the bytes it read. -/
@[expose]
noncomputable def loadWord (bs : List (Option Byte)) : Value := (rebuild 3 bs).toOption.getD (b32 0)

end PTX.Kernels.InklingRelDecode.Proof.Lib

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Control
open PTX PTX.V5.Core

noncomputable section

/-- The 64-bit pattern a register holding `v` reads as before truncation (none for a pointer or
a value without a bit pattern). -/
@[expose] def bitsOf : Value → Option (BitVec 64)
  | .bits _ x => some x
  | .ptr .. => none
  | v => v.bitPattern.map (BitVec.ofNat 64)

/-- Control inputs from the prologue. The shared base word is retained with its Value tag. -/
structure Entry where
  base : Value
  split : Nat
  qlen : Nat
  /-- The value of register 21 of the prologue: the words past the request's first token. -/
  prior : Value
  nbias : Nat
  biasOffset : Nat
  blocks : Nat
  limit : Nat
  head : Nat
  firstWord : Value
  stride : Nat
  splits : Nat
  tokens : Nat
  rel : Nat
  outBase : Nat
  lseBase : Nat

/-- The data registers the control machine tracks beyond the control-live ones: the warp
broadcast, and the two words of the last shuffle: the scratch word read at pc 2252 with the
word its xor-2 neighbour sent, or the operand and result of a butterfly shuffle at pc 2242
to 2248. -/
structure Carry where
  base : Value := b32 0
  word : Value := b32 0
  peer : Value := b32 0

structure D where
  site : Site := .setMaxReg
  i : Nat := 0
  held : Carry := {}

@[expose] def row (t : Nat) := t % 16 + t / 32 % 4 * 16
@[expose] def token (t : Nat) := row t * 43 / 256
@[expose] def headInGroup (t : Nat) := row t - token t * 6
/-- The signed length comparison at pc 585 treats every high-bit request length as negative. -/
@[expose] def tokenFits (e : Entry) (t : Nat) := decide (token t < e.qlen ∧ e.qlen < 2^31)
@[expose] def validRow (e : Entry) (t : Nat) := decide (row t < 60) && tokenFits e t
@[expose] def preEnabled (e : Entry) (t : Nat) :=
  validRow e t && decide (0 < e.blocks ∧ e.blocks < 2^31 ∧ e.nbias ≤ e.split)
@[expose] def nextEnabled (e : Entry) (t i : Nat) :=
  validRow e t && decide (i + 1 < e.blocks ∧ e.blocks < 2^31 ∧
    e.nbias ≤ e.split + i * e.splits + e.splits)

@[expose] def loopSite (e : Entry) (t i : Nat) : Site :=
  if i = e.limit then .epilogue else if nextEnabled e t i then .nxt 0 else .waitS

/-- The last reduction shuffle publishes both inputs of the following min and
comparison. Read their predicate with the instruction semantics, including the
kernel's ideal-min rule. A fault leaves the concrete thread dead during the crossing. -/
@[expose] def skipRescale (L : Launch) (g : Nat) (sent recv : Value) : Bool := Id.run do
  let t : TState := {pc := 2256, regs := fun r =>
    if r = 1544 then some sent else if r = 1545 then some recv else none}
  let some mi := kernel.code[2256]? | return false
  let some cmp := kernel.code[2257]? | return false
  let .ok u := execLocalA Assumptions.all L g t mi.op | return false
  let .ok s := execLocalA Assumptions.all L g u cmp.op | return false
  return decide (s.regs 170 = some (.pred true))

@[expose] def advance (e : Entry) (t : Nat) (d : D) : D :=
  {d with i := d.i+1, site := loopSite e t (d.i+1)}

@[expose] def next (e : Entry) (L : Launch) (g : Nat) (d : D) (ev : Event) : Option (Option D) :=
  let t := g % L.block
  let go := fun s => some (some {d with site := s})
  let poll := fun s => match ev.kind with
    | .wait _ _ ok _ _ => go (if ok then s else d.site)
    | _ => none
  let fold := fun s => match ev.kind with
    | .shfl _ sent _ _ recv _ => some (some {d with site := s, held := {d.held with
        word := sent, peer := recv}})
    | _ => none
  match d.site with
  | .setMaxReg => go .bar0
  | .bar0 => go (if preEnabled e t then .pre 0 else loopSite e t d.i)
  | .pre j => go (if h : j.val+1 < 64 then .pre ⟨_,h⟩ else loopSite e t d.i)
  | .nxt j => go (if h : j.val+1 < 64 then .nxt ⟨_,h⟩ else .waitS)
  | .waitS => poll .shfl4
  | .shfl4 => match ev.kind with
    | .shfl _ _ _ _ recv _ => some (some {d with site := .ldS, held := {d.held with base := recv}})
    | _ => none
  | .ldS => go .waitLd
  | .waitLd => go .shfl5
  | .shfl5 => go .shfl6
  | .shfl6 => go (if d.i = 0 then .bar20 else .waitO)
  | .waitO => poll .bar22
  | .bar22 => go .shfl7
  | .shfl7 => fold .shfl8
  | .shfl8 => fold .shfl9
  | .shfl9 => fold .shfl10
  | .shfl10 => fold .store10
  | .store10 => go .bar23
  | .bar23 => go .ldL
  | .ldL => match ev.kind with
    | .rd _ bs =>
      some (some {d with site := .shfl11, held := {d.held with word := Lib.loadWord bs}})
    | _ => none
  | .shfl11 => match ev.kind with
    | .shfl _ _ _ _ recv _ =>
      some (some {d with site := .shfl12, held := {d.held with peer := recv}})
    | _ => none
  | .shfl12 => match ev.kind with
    | .shfl _ sent _ _ recv _ => go (if skipRescale L g sent recv then .bar20 else .ldO)
    | _ => none
  | .ldO => go .waitLdO
  | .waitLdO => go .bar24
  | .bar24 => go .stO
  | .stO => go .waitStO
  | .waitStO => go .bar20
  | .bar20 => go .tmemSt
  | .tmemSt => go .tmemWait
  | .tmemWait => go .bar21
  | .bar21 => if t % 128 = 0 then go .arrive else some (some (advance e t d))
  | .arrive => some (some (advance e t d))
  | .epilogue => some none

/-- Bounds used to interpret the signed block and token comparisons. The recorded
allocation word can have any contents. -/
structure Entry.Ok (e : Entry) : Prop where
  blockWord : e.blocks < 2^32
  limitEq : e.limit = if e.blocks < 2^31 then e.blocks else 0
  firstBits : (bitsOf e.firstWord).isSome
  query : e.qlen < 2^32
  bias : e.nbias < 2^31
  offsetWord : e.biasOffset < 2^32
  keyRange : e.split + (e.limit + 1) * e.splits < 2^31
  addrRange : e.tokens * e.split + 11 < 2^31

structure Inv (e : Entry) (t : Nat) (d : D) : Prop where
  entry : e.Ok
  thread : t < 256
  bound : d.i ≤ e.limit
  init : d.site = .setMaxReg ∨ d.site = .bar0 → d.i = 0
  pre : ∀ j, d.site = .pre j → d.i = 0 ∧ preEnabled e t
  nxt : ∀ j, d.site = .nxt j → nextEnabled e t d.i
  lead : d.site = .arrive → t % 128 = 0
  loop : d.site ≠ .epilogue → d.site ≠ .setMaxReg → d.site ≠ .bar0 →
    (∀ j, d.site ≠ .pre j) → d.i < e.limit

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5.Core PTX.V5 PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

noncomputable section

/-- The softmax sites (`Proof.Softmax.Site`, Flow-free in `Contracts.lean`). -/
abbrev Site := Proof.Softmax.Site
/-- The shared abstract states of the legacy and native machines. -/
abbrev D := Proof.Softmax.Control.D
abbrev Entry := Proof.Softmax.Control.Entry

/-! ## Sites -/

/-- The pc of each softmax site. -/
@[expose] def Site.pc : Site → Nat
  | .setMaxReg => 574 | .bar0 => 575
  | .pre j => 680 + 2 * j.val
  | .nxt j => 1124 + 2 * j.val
  | .waitS => 1257 | .shfl4 => 1261 | .ldS => 1265 | .waitLd => 1298
  | .shfl5 => 1838 | .shfl6 => 2234
  | .waitO => 2239 | .bar22 => 2241 | .shfl7 => 2242 | .shfl8 => 2244 | .shfl9 => 2246
  | .shfl10 => 2248 | .store10 => 2250 | .bar23 => 2251 | .ldL => 2252 | .shfl11 => 2253
  | .shfl12 => 2255 | .ldO => 2260 | .waitLdO => 2261 | .bar24 => 2326 | .stO => 2328
  | .waitStO => 2329 | .bar20 => 999 | .tmemSt => 1009 | .tmemWait => 1010 | .bar21 => 1012
  | .arrive => 1013
  | .epilogue => 2565

/-- The sites whose instruction carries a guard: the bias loads, the two Tensor Memory stores
and the `p_ready` arrival. -/
@[expose] def Guarded : Site → Prop
  | .pre _ | .nxt _ | .tmemSt | .stO | .arrive => True
  | _ => False

/-! ## Anchors in the decoded program -/

/-- The instruction at `pc`. -/
@[expose] def instrAt (pc : Nat) : Instr := kernel.code[pc]?.getD ⟨none, .ret⟩

/-- The registers an instruction may write: the local writes, the predicate of an mbarrier
poll and the destinations of a Tensor Memory load. -/
@[expose] def writesOf (op : Op) : List Nat :=
  Proof.writesRegs op ++ match op with
    | .mbarWait p .. => [p]
    | .tcLd ds .. => ds
    | _ => []

/-- The register operands of an operation (sources only). -/
@[expose] def srcsOf : Op → List Nat
  | .int i => i.srcs.flatMap Proof.opndRegs
  | .move m => m.srcs.flatMap Proof.opndRegs
  | .cvt c => c.srcs.flatMap Proof.opndRegs
  | .float f => f.srcs.flatMap Proof.opndRegs
  | _ => []

/-- The `k`-th register the instruction at `pc` writes. -/
@[expose] def dstAt (pc k : Nat) : Nat := ((writesOf (instrAt pc).op)[k]?).getD 0

/-- The `k`-th source register of the instruction at `pc`. -/
@[expose] def srcAt (pc k : Nat) : Nat := ((srcsOf (instrAt pc).op)[k]?).getD 0

/-- The guard register of the instruction at `pc`. -/
@[expose] def guardAt (pc : Nat) : Nat := ((instrAt pc).guard.map Prod.fst).getD 0

/-- The pcs of the softmax code: the prologue hand-off to the loop's back branch, and the loop
exit to the first epilogue poll. -/
@[expose] def regionPcs : List Nat := List.range' 574 1758 ++ List.range' 2560 6

/-- Every register the softmax code may write. -/
@[expose] def softmaxWrites : List Nat := regionPcs.flatMap fun pc => writesOf (instrAt pc).op

theorem not_written_of_scans {regs : List Nat} {r : Nat} (hr : r ∈ regs)
    (head : Lib.writesOutside kernel writesOf regs 574 1758 = true)
    (tail : Lib.writesOutside kernel writesOf regs 2560 6 = true) : r ∉ softmaxWrites := by
  have hlen : 2566 ≤ kernel.code.length := by decide +kernel
  simp only [softmaxWrites, regionPcs, List.flatMap_append, List.mem_append, not_or]
  exact ⟨Lib.not_mem_writes head (by omega) hr, Lib.not_mem_writes tail hlen hr⟩

/-! ## Named registers -/

section Regs
/-- Inputs from the prologue (read, never written by the softmax code). -/
abbrev rTid : Nat := srcAt 576 0
abbrev rQlen : Nat := srcAt 585 0
abbrev rSplit : Nat := srcAt 611 0
abbrev rNbias : Nat := srcAt 611 1
abbrev rBlocks : Nat := srcAt 613 0
abbrev rLimitW : Nat := srcAt 813 0
abbrev rSplits : Nat := srcAt 1051 0
abbrev rHead : Nat := srcAt 597 0
abbrev rLead : Nat := guardAt (Site.pc .arrive)
/-- The row words computed once before the first block: the token, the head, the row
predicate and the column offset of the thread. -/
abbrev rTok : Nat := dstAt 583 0
abbrev rHeadRow : Nat := dstAt 597 0
abbrev rValid : Nat := dstAt 586 0
abbrev rCol : Nat := dstAt 609 0
/-- The loop registers: the block count and limit as 64-bit words, the round index and key
block, and their successors computed at the loop head. -/
abbrev rBlk : Nat := dstAt 812 0
abbrev rLim : Nat := dstAt 813 0
abbrev rI : Nat := dstAt 946 0
abbrev rN : Nat := dstAt 947 0
abbrev rN1 : Nat := dstAt 1051 0
abbrev rI1 : Nat := dstAt 1053 0
/-- The registers the epilogue reads from the loop exit: the skip predicate and the poll
parity. -/
abbrev rSkip : Nat := dstAt 2560 0
abbrev rPar0 : Nat := dstAt 2564 0
end Regs

/-! ## Register values -/

/-- A word reduced to 32 bits. -/
@[expose] def u32 (n : Nat) : Value := b32 (n % 2 ^ 32)
/-- The sign extension of a 32-bit word to 64 bits, as a natural number. -/
@[expose] def sx (n : Nat) : Nat := n % 2 ^ 32 + n % 2 ^ 32 / 2 ^ 31 * (2 ^ 64 - 2 ^ 32)
/-- The key block of round `i`. -/
@[expose] def block (e : Entry) (i : Nat) : Nat := e.split + i * e.splits

/-! ## Contracts and the state predicate -/

/-- **Entry contract**: the registers the prologue provides at pc 574. -/
structure EntryRegs (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) : Prop where
  tid : R0 rTid = some (b32 (g % L.block))
  qlen : R0 rQlen = some (b32 e.qlen)
  split : R0 rSplit = some (b32 e.split)
  nbias : R0 rNbias = some (b32 e.nbias)
  blocks : R0 rBlocks = some (b32 e.blocks)
  limit : R0 rLimitW = some (b32 e.limit)
  splits : R0 rSplits = some (b32 e.splits)
  head : R0 rHead = some (b32 e.head)
  lead : R0 rLead = some (.pred (decide (g % L.block % 128 = 0)))
  /-- The shared base `%r666` and the Tensor Memory base word `%r463`, with its column `256`
  (`%r491`) when the base word is zero. -/
  smem : R0 666 = some (u32 L.sharedBase)
  tmem : R0 463 = some e.base
  tm256 : e.base = b32 0 → R0 491 = some (b32 256)

/-- **Frame**: every register the softmax code does not write holds its hand-off value. -/
@[expose] def Frame (R0 : Nat → Option Value) (t : TState) : Prop :=
  ∀ r, r ∉ softmaxWrites → t.regs r = R0 r

/-- The row words of thread `t`, computed before the first block. -/
@[expose] def Early (e : Entry) (t : Nat) (s : TState) : Prop :=
  s.regs rTok = some (b32 (token t)) ∧
  s.regs rHeadRow = some (u32 (e.head + headInGroup t)) ∧
  s.regs rValid = some (.pred (validRow e t)) ∧
  s.regs rCol = some (b64 (t / 16 % 2 * 64))

/-- The loop registers of round `i`. -/
@[expose] def LoopRegs (e : Entry) (i : Nat) (s : TState) : Prop :=
  s.regs rBlk = some (b64 (sx e.blocks)) ∧ s.regs rLim = some (b64 e.limit) ∧
  s.regs rI = some (b64 i) ∧ s.regs rN = some (u32 (block e i)) ∧
  s.regs rI1 = some (b64 (i + 1)) ∧ s.regs rN1 = some (u32 (block e i + e.splits))

/-- The registers of round `i` written before the `s_ready` poll (pcs 1252 to 1256): the
buffer parity, the poll's address and its phase. -/
@[expose] def RoundRegs (L : Launch) (i : Nat) (R : Nat → Option Value) : Prop :=
  R 504 = some (b32 (i % 2)) ∧ R 874 = some (u32 (L.sharedBase + i % 2 * 8 + 213280)) ∧
  R 875 = some (b32 (i / 2 % 2))

/-- The lane quarter's Tensor Memory offset that a broadcast word selects. -/
@[expose] def offOf (v : Value) : Nat := ((bitsOf v).getD 0).toNat % 4 * 2 ^ 21

/-- The words after the broadcast (pcs 1263, 1264): the lane offset and, over a zero base word,
the score tile's address. -/
@[expose] def MidRegs (e : Entry) (d : D) (R : Nat → Option Value) : Prop :=
  R 506 = some (b32 (offOf d.held.base)) ∧
  (e.base = b32 0 → R 1676 = some (b32 (d.i % 2 * 128 + offOf d.held.base)))

/-- The site-specific words of a body site: the score column before the broadcast, the
`o_done` phase, and the accumulator's address over a zero base word. -/
@[expose] def Late (e : Entry) (d : D) (R : Nat → Option Value) : Prop :=
  match d.site with
  | .setMaxReg | .bar0 | .pre _ | .nxt _ | .arrive | .epilogue | .waitS => True
  | .shfl4 => e.base = b32 0 → R 943 = some (b32 (d.i % 2 * 128))
  | .waitO => MidRegs e d R ∧ R 1532 = some (b32 ((d.i + 1) % 2))
  | .ldO | .waitLdO | .bar24 | .stO => MidRegs e d R ∧
    (e.base = b32 0 → R 1611 = some (b32 (256 + offOf d.held.base)))
  | _ => MidRegs e d R

/-- The control registers of a site. -/
@[expose] def Ctl (e : Entry) (L : Launch) (g : Nat) (d : D) (s : TState) : Prop :=
  match d.site with
  | .setMaxReg | .bar0 => True
  | .pre _ => Early e (g % L.block) s
  | .epilogue => Early e (g % L.block) s ∧
    s.regs rSkip = some (.pred (decide (e.blocks = 0 ∨ 2 ^ 31 ≤ e.blocks))) ∧
    s.regs rPar0 = some (b32 0)
  | .nxt _ | .arrive => Early e (g % L.block) s ∧ LoopRegs e d.i s
  | _ => Early e (g % L.block) s ∧ LoopRegs e d.i s ∧ RoundRegs L d.i s.regs ∧ Late e d s.regs

/-- **The softmax state predicate.** -/
@[expose] def AtD (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D)
    (t : TState) : Prop :=
  t.pc = Site.pc d.site ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Frame R0 t ∧
  Ctl e L g d t ∧ (Guarded d.site → t.regs (guardAt (Site.pc d.site)) = some (.pred true))

theorem atD_pc {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value} {d : D}
    {t : TState} (h : AtD e L g R0 d t) : t.pc = Site.pc d.site := h.1

theorem atD_fault {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value} {d : D}
    {t : TState} (h : AtD e L g R0 d t) : t.fault = none := h.2.2.2.1

/-- The guard a site's instruction may carry: none, or its own guard at a guarded site. -/
@[expose] def guardOk (d : D) (gd : Option (Nat × Bool)) : Prop :=
  gd = none ∨ (Guarded d.site ∧ gd = some (guardAt (Site.pc d.site), false))

theorem guardOk_sound {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value} {d : D}
    {t : TState} {gd : Option (Nat × Bool)} (h : AtD e L g R0 d t) (hg : guardOk d gd) :
    guardHolds t gd = .ok true := by
  rcases hg with rfl | ⟨hs, rfl⟩
  · rfl
  · have hr := h.2.2.2.2.2.2 hs
    simp [guardHolds, readReg, hr, bind, Except.bind, pure, Except.pure]

/-- **The softmax machine** for thread `g`, handed the register file `R0` by the prologue. -/
@[expose, reducible] def machine (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) :
    SiteMachine .deferred kernel Assumptions.all L g where
  D := D
  init := {}
  pc d := Site.pc d.site
  AtD := AtD e L g R0
  atD_pc h := atD_pc h
  atD_fault h := atD_fault h
  guardOk := guardOk
  guardOk_sound h hg := guardOk_sound h hg
  inv := Proof.Softmax.Control.Inv e (g % L.block)
  next := Proof.Softmax.Control.next e L g

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax

-- The pc of each site is the native machine's (`Ref.Softmax.Site.pc`).
namespace Site
export Ref.Softmax.Site (pc)
end Site

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end
