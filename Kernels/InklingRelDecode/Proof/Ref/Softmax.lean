-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Contracts
public import Lemmas.V5.Core.Values
public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.V5.Machine
public import Lemmas.Register.RegisterFrame
public import Lemmas.V5.Cert.SymExec
import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Spec
public import Lemmas.V5.Core.Exec
import Kernels.InklingRelDecode.Proof.Cert.Shard5
import Lemmas.V5.Cert.ShardLookup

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

end
end

/-! ## Ref.Startup -/

section

public section

/-! # The startup of every thread: states and concrete states (pure V5)

Every thread of the CTA runs the same code from its first instruction to the branch on the warp
index. The ABI prefix (pc 0 to 10: the parameter words, `%tid.x`, `%p3 = tid < 32`, the shared
base) has no event. Then pc 11 is the guarded `tcgen05.alloc` (warp 0; lane 0 also stores the
allocated address, the instruction's second sub-step), pc 12 and 14 are `bar.sync 0`, pc 13 loads
the Tensor Memory base word, pc 15 is the guarded `tcgen05.relinquish_alloc_permit` and pc 17 the
shuffle of the warp index from lane 0. The branch on the received word reaches pc 27 (`enter .dp`,
after the parameter loads of pc 20 to 26) or pc 2337 (`enter .worker`, through pc 2331, 2332).

The states, the successor `succ`, the invariant `Inv` and the first state `init` are the legacy
startup's (`Proof/Startup/Machine.lean`), so the transition system is the same. The concrete state
of a state is the semantic predicate `AtD`: the site's pc and sub-step and explicit register
equalities; the registers are named by the destinations of their defining instructions in the
decoded program (`dstRegAt`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Startup
open PTX PTX.V5.Core
open PTX.Kernels.InklingRelDecode
open PTX.Kernels.InklingRelDecode.Proof.Startup (Entry Site)

noncomputable section

/-- The program counter of a role's first instruction. -/
@[expose] def Entry.pc : Entry → Nat
  | .dp => 27
  | .worker => 2337

/-- The program counter of a site. -/
@[expose] def Site.pc : Site → Nat
  | .alloc => 11
  | .allocWr => 11
  | .bar0 => 12
  | .ld0 => 13
  | .bar1 => 14
  | .relinq => 15
  | .shfl => 17
  | .enter r => Entry.pc r

/-- The allocation's address store is its instruction's second sub-step. -/
@[expose] def Site.sub : Site → Nat
  | .allocWr => 1
  | _ => 0

/-- A state: the site, the base word's number (`tm`, 0 for a value that is no 32-bit word), the
word the shuffle returned (`x`) and the base word register's value as the load returned it
(`w`). -/
structure D where
  site : Site
  tm : Nat := 0
  x : BitVec 64 := 0
  w : Value := b32 0

/-- The number a 32-bit word value holds. -/
@[expose] def word32 : Value → Option Nat
  | .bits 32 x => if x.toNat < 2 ^ 32 then some x.toNat else none
  | _ => none

/-- The role the branch on the received word reaches (`setp.lt.u32 %p4, %r4, 4`). -/
@[expose] def entryOf (x : BitVec 64) : Entry :=
  if compare .lt .u 32 (truncBits 32 x) (truncBits 32 (BitVec.ofInt 64 4)) then .dp
  else .worker

/-- The successor after event `e`. -/
@[expose] def succ (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match d.site with
  | .alloc => some (some (if laneOf L g = 0 then { d with site := .allocWr }
      else { d with site := .bar0 }))
  | .allocWr => some (some { d with site := .bar0 })
  | .bar0 => some (some { d with site := .ld0 })
  | .ld0 =>
    match e.kind with
    | .rd _ bs =>
      match rebuild 3 bs with
      | .ok v =>
        match word32 v with
        | some n => some (some { d with site := .bar1, tm := n, w := v })
        | none => some (some { d with site := .bar1, tm := 0, w := v })
      | .error _ => none
    | _ => none
  | .bar1 => some (some (if g % L.block < 32 then { d with site := .relinq }
      else { d with site := .shfl }))
  | .relinq => some (some { d with site := .shfl })
  | .shfl =>
    match e.kind with
    | .shfl _ _ _ _ v _ =>
      match v with
      | .bits 32 x => some (some { d with site := .enter (entryOf x), x := x })
      | _ => some none
    | _ => none
  | .enter _ => none

/-- The role a state hands the thread to: the exits of the startup. -/
@[expose] def exit (d : D) : Option Entry :=
  match d.site with
  | .enter r => some r
  | _ => none

/-- The states of the allocation and the relinquish are states of warp 0. -/
@[expose] def Inv (L : Launch) (g : Nat) (d : D) : Prop :=
  (d.site = .alloc ∨ d.site = .allocWr ∨ d.site = .relinq) → g % L.block < 32

/-- The first state: the allocation on warp 0, the first barrier on the other warps. -/
@[expose] def init (L : Launch) (g : Nat) : D :=
  if g % L.block < 32 then ⟨.alloc, 0, 0, b32 0⟩ else ⟨.bar0, 0, 0, b32 0⟩

/-- The event-shape table of the startup. -/
@[expose] def Ev (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  match d.site with
  | .alloc => e = ⟨11, .tc (.resource .one (some ⟨.shared, g / L.block, L.sharedBase⟩)
      (.alloc 512))⟩
  | .allocWr => ∃ col, col < 2 ^ 16 ∧ e = ⟨11, .wr
      { loc := ⟨.shared, g / L.block, L.sharedBase⟩, size := 4 } (b32 col).toBytes⟩
  | .bar0 => e = ⟨12, .bar 0 none .sync⟩
  | .bar1 => e = ⟨14, .bar 0 none .sync⟩
  | .ld0 => ∃ ac bs, e = ⟨13, .rd ac bs⟩ ∧
      ac.loc = ⟨.shared, g / L.block, L.sharedBase⟩ ∧ ac.size = 4 ∧ ac.elem = 0
  | .relinq => e = ⟨15, .tc (.resource .one none .relinquish)⟩
  | .shfl => ∃ recv ok, e = ⟨17, .shfl .idx (b32 (g % L.block / 32)) 0 31 recv ok⟩
  | .enter _ => True

/-! ### Register anchors -/

/-- The first destination register of the instruction at `pc` of the decoded program. -/
@[expose] def dstRegAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .move m => match m.dsts with | some r :: _ => r | _ => 0
    | .int i => match i.dsts with | some r :: _ => r | _ => 0
    | .warp w => match w.dsts with | some r :: _ => r | _ => 0
    | .mem m => match m.dsts with | some r :: _ => r | _ => 0
    | .addr (.cvta _ _ _ d _) => d
    | _ => 0
  | none => 0

/-- `num_splits` (`ld.param.b32`, pc 0). -/
abbrev regSplits : Nat := dstRegAt 0
/-- The head columns (pc 1). -/
abbrev regHeadCols : Nat := dstRegAt 1
/-- The head rows (pc 2). -/
abbrev regHeadRows : Nat := dstRegAt 2
/-- The page rows (pc 3). -/
abbrev regPageRows : Nat := dstRegAt 3
/-- The block-table stride (pc 4). -/
abbrev regStrideBt : Nat := dstRegAt 4
/-- The block-table base (pc 5). -/
abbrev regBt : Nat := dstRegAt 5
/-- The generic address of the tensor map parameter (`cvta.param`, pc 7). -/
abbrev regKvDesc : Nat := dstRegAt 7
/-- `%tid.x` (pc 8). -/
abbrev regTid : Nat := dstRegAt 8
/-- `%p3 = tid < 32` (pc 9). -/
abbrev regP3 : Nat := dstRegAt 9
/-- The shared base (`mov.b32 _, global_smem`, pc 10). -/
abbrev regSmem : Nat := dstRegAt 10
/-- The Tensor Memory base word (the load of pc 13). -/
abbrev regTmem : Nat := dstRegAt (Site.pc .ld0)
/-- The warp index (`shr.u32`, pc 16). -/
abbrev regWarp : Nat := dstRegAt (Site.pc .shfl - 1)
/-- The received warp index (the shuffle of pc 17). -/
abbrev regRecv : Nat := dstRegAt (Site.pc .shfl)
/-- The relative-logit stride (pc 20). -/
abbrev regStrideRel : Nat := dstRegAt (Entry.pc .dp - 7)
/-- The Q stride (pc 21). -/
abbrev regStrideQ : Nat := dstRegAt (Entry.pc .dp - 6)
/-- The softmax scale's bits (pc 22). -/
abbrev regScale : Nat := dstRegAt (Entry.pc .dp - 5)
/-- `cu_seqlens_q` (pc 23). -/
abbrev regCu : Nat := dstRegAt (Entry.pc .dp - 4)
/-- `seqlen_k` (pc 24). -/
abbrev regSeq : Nat := dstRegAt (Entry.pc .dp - 3)
/-- The relative logits' base (pc 25). -/
abbrev regRel : Nat := dstRegAt (Entry.pc .dp - 2)
/-- The Q base (pc 26). -/
abbrev regQ : Nat := dstRegAt (Entry.pc .dp - 1)
/-- `num_splits << 7` (`shl.b32`, pc 2331). -/
abbrev regSplits128 : Nat := dstRegAt (Entry.pc .worker - 6)

/-! ### Concrete states -/

/-- The registers every state after the ABI prefix holds: `%p3`, `%tid.x`, the parameter words
the prefix loads, the tensor map's generic address and the shared base. -/
@[expose] def Common (Q : Params) (L : Launch) (g : Nat) (t : TState) : Prop :=
  t.regs regP3 = some (.pred (decide (g % L.block < 32))) ∧
  t.regs regTid = some (b32 (g % L.block)) ∧
  t.regs regSplits = some (b32 Q.splits) ∧
  t.regs regHeadCols = some (b32 Q.headCols) ∧
  t.regs regHeadRows = some (b32 Q.headRows) ∧
  t.regs regPageRows = some (b32 Q.pageRows) ∧
  t.regs regStrideBt = some (b32 Q.strideBt) ∧
  t.regs regBt = some (b64 Q.btBase) ∧
  t.regs regKvDesc = some (.ptr 64 true (.param (param "1")) 0) ∧
  t.regs regSmem = some (b32 L.sharedBase)

/-- The registers the parameter loads of pc 20 to 26 write: the default partition's first
values. -/
@[expose] def DpParams (Q : Params) (L : Launch) (t : TState) : Prop :=
  t.regs regStrideRel = some (b32 Q.strideRel) ∧
  t.regs regStrideQ = some (b32 Q.strideQ) ∧
  t.regs regScale = some (.bits 32 (truncBits 32 ((L.params (param "15")).getD 0))) ∧
  t.regs regCu = some (b64 Q.cuBase) ∧
  t.regs regSeq = some (b64 Q.seqBase) ∧
  t.regs regRel = some (b64 Q.relBase) ∧
  t.regs regQ = some (b64 Q.qBase)

/-- The registers a state names beyond `Common`: the base word from the load on, the warp index
from the shuffle on, and at the exits the received word and the role's first values. -/
@[expose] def Regs (Q : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  match d.site with
  | .alloc | .allocWr | .bar0 | .ld0 => True
  | .bar1 | .relinq => t.regs regTmem = some d.w
  | .shfl => t.regs regTmem = some d.w ∧ t.regs regWarp = some (b32 (g % L.block / 32))
  | .enter .dp =>
    t.regs regTmem = some d.w ∧ t.regs regWarp = some (b32 (g % L.block / 32)) ∧
      t.regs regRecv = some (.bits 32 d.x) ∧ DpParams Q L t
  | .enter .worker =>
    t.regs regTmem = some d.w ∧ t.regs regWarp = some (b32 (g % L.block / 32)) ∧
      t.regs regRecv = some (.bits 32 d.x) ∧
      t.regs regSplits128 = some (b32 (Q.splits * 128 % 2 ^ 32))

/-- **The concrete states of a startup state**: the site's pc and sub-step, no pending
accumulation or fault, and the registers of `Common` and `Regs`. -/
@[expose] def AtD (Q : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.pc = Site.pc d.site ∧ t.sub = Site.sub d.site ∧ t.acc = [] ∧ t.fault = none ∧
    Common Q L g t ∧ Regs Q L g d t

/-! ### The machine -/

/-- **The startup as a deferred V5 site machine**: the states, successors and invariant of
`Ref/Startup.lean`, the concrete states `AtD`; the guarded allocation and relinquish are taken on
warp 0. -/
@[expose, reducible] def machine (Q : Params) (L : Launch) (g : Nat) :
    V5.SiteMachine .inline kernel Assumptions.all L g where
  D := D
  init := init L g
  pc d := Site.pc d.site
  sub d := Site.sub d.site
  AtD := AtD Q L g
  atD_pc h := h.1
  atD_fault h := h.2.2.2.1
  guardOk _ gd := gd = none ∨ (gd = some (regP3, false) ∧ g % L.block < 32)
  guardOk_sound := by
    intro d t gd h hg
    rcases hg with rfl | ⟨rfl, hl⟩
    · rfl
    · have h3 : t.regs regP3 = some (.pred (decide (g % L.block < 32))) := h.2.2.2.2.1.1
      simp [guardHolds, readReg, h3, hl, bind, Except.bind, pure, Except.pure]
  inv := Inv L g
  next := succ L g

theorem atD_pc {Q : Params} {L : Launch} {g : Nat} {d : D} {t : TState}
    (h : AtD Q L g d t) : t.pc = Site.pc d.site := h.1

theorem atD_sub {Q : Params} {L : Launch} {g : Nat} {d : D} {t : TState}
    (h : AtD Q L g d t) : t.sub = Site.sub d.site := h.2.1

theorem atD_acc {Q : Params} {L : Launch} {g : Nat} {d : D} {t : TState}
    (h : AtD Q L g d t) : t.acc = [] := h.2.2.1

theorem atD_fault {Q : Params} {L : Launch} {g : Nat} {d : D} {t : TState}
    (h : AtD Q L g d t) : t.fault = none := h.2.2.2.1

/-- **The startup does not die on an event that is no undefined behaviour**: the event has its
site's shape, and the base word's load read the zero word. -/
theorem live_site {L : Launch} {g : Nat} {d : D} {v : Event} (hx : ∀ r, d.site ≠ .enter r)
    (hev : Ev L g d v)
    (base : d.site = .ld0 → ∀ ac bs, v = ⟨13, .rd ac bs⟩ → ac.loc = ⟨.shared, g / L.block,
      L.sharedBase⟩ → ac.size = 4 → bs = (b32 0).toBytes.map some) :
    succ L g d v ≠ none := by
  obtain ⟨s, tm, x, bw⟩ := d
  cases s with
  | alloc => simp [succ]
  | allocWr => simp [succ]
  | bar0 => simp [succ]
  | bar1 => simp [succ]
  | relinq => simp [succ]
  | ld0 =>
    simp only [Ev] at hev
    obtain ⟨ac, bs, rfl, hl, hsz, -⟩ := hev
    have hb := base rfl ac bs rfl hl hsz
    subst hb
    simp [succ, rebuild_b32]
    cases word32 (b32 0) <;> simp
  | shfl =>
    simp only [Ev] at hev
    obtain ⟨recv, ok, rfl⟩ := hev
    simp only [succ]
    split <;> simp_all
  | enter r => exact absurd rfl (hx r)

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.Startup

end

end

/-! ## Ref.SoftmaxV5Inv -/

section

public section

/-! # The invariant of the softmax successors (`Ref/SoftmaxV5Inv.lean`)

The shared invariant `Inv` holds at every successor `next` chooses: the loop sites keep the round
below the limit, the loop exit only happens at the limit, the bias loads are enabled when taken
and only the lead thread of a warp group arrives. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

/-- A site of the loop body: no lane or bias guard, no prologue or hand-off. -/
@[expose] def SiteBody (s : Site) : Bool :=
  match s with
  | .epilogue | .setMaxReg | .bar0 | .pre _ | .nxt _ | .arrive => false
  | _ => true

variable {e : Entry} {t : Nat}

theorem iter_lt_of {s : Site} {i : Nat} {v : Carry} (hi : Inv e t ⟨s, i, v⟩)
    (hs : SiteBody s) : i < e.limit := by
  apply hi.loop
  · rintro h; change s = _ at h; subst s; cases hs
  · rintro h; change s = _ at h; subst s; cases hs
  · rintro h; change s = _ at h; subst s; cases hs
  · rintro j h; change s = _ at h; subst s; cases hs

/-- A body site keeps the invariant at another body site. -/
theorem inv_body {s s' : Site} {i : Nat} {v v' : Carry} (hi : Inv e t ⟨s, i, v⟩)
    (hs : SiteBody s) (hs' : SiteBody s') : Inv e t ⟨s', i, v'⟩ := by
  refine ⟨hi.entry, hi.thread, hi.bound, ?_, ?_, ?_, ?_, fun _ _ _ _ => iter_lt_of hi hs⟩
  · rintro (h | h) <;> (change s' = _ at h; subst h; cases hs')
  · rintro _ h; change s' = _ at h; subst h; cases hs'
  · rintro _ h; change s' = _ at h; subst h; cases hs'
  · rintro h; change s' = _ at h; subst h; cases hs'

/-- The site after the loop head of round `i`. -/
theorem inv_loopSite {i : Nat} {v : Carry} (ok : e.Ok) (ht : t < 256) (hb : i ≤ e.limit) :
    Inv e t ⟨loopSite e t i, i, v⟩ := by
  refine ⟨ok, ht, hb, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exfalso; revert h; dsimp only; simp only [loopSite]; split_ifs <;> simp
  · intro j h; exfalso; revert h; dsimp only; simp only [loopSite]; split_ifs <;> simp
  · intro j h
    dsimp only at h ⊢
    simp only [loopSite] at h
    split_ifs at h with h1 h2
    simp_all
  · intro h; exfalso; revert h; dsimp only; simp only [loopSite]; split_ifs <;> simp
  · intro h1 _ _ _
    dsimp only at h1 ⊢
    simp only [loopSite] at h1
    split_ifs at h1 with h2
    · exact absurd rfl h1
    · omega
    · omega

/-- The next bias load of the prefetch keeps the invariant. -/
theorem inv_nxt {i : Nat} {v : Carry} {j : Fin 64} (hi : Inv e t ⟨.nxt j, i, v⟩) (k : Fin 64) :
    Inv e t ⟨.nxt k, i, v⟩ := by
  have hn := hi.nxt j rfl
  refine ⟨hi.entry, hi.thread, hi.bound, ?_, ?_, fun _ _ => hn, ?_, fun _ _ _ _ => ?_⟩
  · rintro (h | h) <;> cases h
  · intro _ h; cases h
  · intro h; cases h
  · exact hi.loop (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
      (by intro _ h; cases h)

/-- The prefetch hands over to the `s_ready` poll. -/
theorem inv_nxt_wait {i : Nat} {v : Carry} {j : Fin 64} (hi : Inv e t ⟨.nxt j, i, v⟩) :
    Inv e t ⟨.waitS, i, v⟩ := by
  have hl : i < e.limit :=
    hi.loop (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
      (by intro _ h; cases h)
  refine ⟨hi.entry, hi.thread, hi.bound, ?_, ?_, ?_, ?_, fun _ _ _ _ => hl⟩
  · rintro (h | h) <;> cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro h; cases h

/-- The next bias load of the first block keeps the invariant. -/
theorem inv_pre {i : Nat} {v : Carry} {j : Fin 64} (hi : Inv e t ⟨.pre j, i, v⟩) (k : Fin 64) :
    Inv e t ⟨.pre k, i, v⟩ := by
  have hp := hi.pre j rfl
  refine ⟨hi.entry, hi.thread, hi.bound, ?_, fun _ _ => hp, ?_, ?_, fun _ _ _ h => ?_⟩
  · rintro (h | h) <;> cases h
  · intro _ h; cases h
  · intro h; cases h
  · exact absurd rfl (h k)

/-- The lead thread arrives on `p_ready`. -/
theorem inv_arrive {i : Nat} {v : Carry} (hi : Inv e t ⟨.bar21, i, v⟩) (hl : t % 128 = 0) :
    Inv e t ⟨.arrive, i, v⟩ := by
  have hlt : i < e.limit := iter_lt_of hi rfl
  refine ⟨hi.entry, hi.thread, hi.bound, ?_, ?_, ?_, fun _ => hl, fun _ _ _ _ => hlt⟩
  · rintro (h | h) <;> cases h
  · intro _ h; cases h
  · intro _ h; cases h

/-- The next round. -/
theorem inv_advance {s : Site} {i : Nat} {v : Carry} (hi : Inv e t ⟨s, i, v⟩)
    (hlt : i < e.limit) : Inv e t (advance e t ⟨s, i, v⟩) :=
  inv_loopSite (i := i + 1) hi.entry hi.thread (by omega)

end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end

/-! ## Ref.SoftmaxV5Seg -/

section

public section

/-! # Local crossings of the softmax code (`Ref/SoftmaxV5Seg.lean`)

The native softmax machine is `.deferred`: a crossing between two sites may end in undefined
behaviour, which the execution level discharges. `Seg a b P Q` states that from every state at
`a` whose registers satisfy `P`, local steps reach a state at `b` whose registers satisfy `Q`, or
a state whose next event is undefined behaviour.

`havoc` crosses a stretch of local code whose values the machine does not track (the score,
maximum, exponential, sum and conversion code, the bias addresses): it checks in one pass that
the stretch only branches forward inside itself, writes none of the `keep` registers, skips
guarded events whose guard is known to be false, and lands every software `exp2` segment inside
the stretch. A predicate of the registers that only depends on `keep` and on the registers outside
the softmax write set then survives the stretch. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert

noncomputable section

variable {L : Launch} {g : Nat}

/-! ## Crossings -/

/-- From `t`, local steps reach a state at `b` whose registers satisfy `Q`, or undefined
behaviour. -/
@[expose] def Reaches (L : Launch) (g : Nat) (t : TState) (b : Nat)
    (Q : (Nat → Option Value) → Prop) : Prop :=
  ∃ u, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t u ∧
    ((u.pc = b ∧ u.sub = 0 ∧ u.acc = [] ∧ u.fault = none ∧ Q u.regs) ∨
      ∃ f, out kernel Assumptions.all L g u = .ev (.ub f))

/-- A crossing from `a` to `b`. -/
@[expose] def Seg (L : Launch) (g : Nat) (a b : Nat) (P Q : (Nat → Option Value) → Prop) :
    Prop :=
  ∀ t : TState, t.pc = a → t.sub = 0 → t.acc = [] → t.fault = none → P t.regs → Reaches L g t b Q

theorem Seg.refl {a : Nat} {P Q : (Nat → Option Value) → Prop} (h : ∀ r, P r → Q r) :
    Seg L g a a P Q :=
  fun t hpc hs ha hf hp => ⟨t, .refl, .inl ⟨hpc, hs, ha, hf, h _ hp⟩⟩

theorem Reaches.comp {t : TState} {b c : Nat} {Q R : (Nat → Option Value) → Prop}
    (h : Reaches L g t b Q) (h' : Seg L g b c Q R) : Reaches L g t c R := by
  obtain ⟨u, hu, hq | hub⟩ := h
  · obtain ⟨hpc, hs, ha, hf, hq⟩ := hq
    obtain ⟨v, hv, hr⟩ := h' u hpc hs ha hf hq
    exact ⟨v, hu.trans hv, hr⟩
  · exact ⟨u, hu, .inr hub⟩

theorem Seg.comp {a b c : Nat} {P Q R : (Nat → Option Value) → Prop}
    (h : Seg L g a b P Q) (h' : Seg L g b c Q R) : Seg L g a c P R :=
  fun t hpc hs ha hf hp => (h t hpc hs ha hf hp).comp h'

theorem Seg.mono {a b : Nat} {P P' Q Q' : (Nat → Option Value) → Prop}
    (h : Seg L g a b P Q) (hp : ∀ r, P' r → P r) (hq : ∀ r, Q r → Q' r) : Seg L g a b P' Q' := by
  intro t hpc hs ha hf hp'
  obtain ⟨u, hu, ⟨h1, h2, h3, h4, h5⟩ | hub⟩ := h t hpc hs ha hf (hp _ hp')
  · exact ⟨u, hu, .inl ⟨h1, h2, h3, h4, hq _ h5⟩⟩
  · exact ⟨u, hu, .inr hub⟩

/-- A crossing that ends in a case split on its inputs. -/
theorem Seg.cases {a b : Nat} {P Q : (Nat → Option Value) → Prop} (c : Prop)
    (h1 : c → Seg L g a b P Q) (h2 : ¬ c → Seg L g a b P Q) : Seg L g a b P Q := by
  by_cases hc : c
  · exact h1 hc
  · exact h2 hc

/-- Undefined behaviour at the current state. -/
theorem reaches_ub {t : TState} {b : Nat} {Q : (Nat → Option Value) → Prop} {f : Fault}
    (h : out kernel Assumptions.all L g t = .ev (.ub f)) : Reaches L g t b Q :=
  ⟨t, .refl, .inr ⟨f, h⟩⟩

/-- One local step, then a crossing. -/
theorem reaches_tau {t u : TState} {b : Nat} {Q : (Nat → Option Value) → Prop}
    (h : out kernel Assumptions.all L g t = .tau u) (hu : Reaches L g u b Q) :
    Reaches L g t b Q := by
  obtain ⟨v, hv, hr⟩ := hu
  exact ⟨v, .head h hv, hr⟩

/-! ## Software `exp2` segments -/

/-- The landing pc and clobbered registers of a successful assumption segment. -/
structure Hook where
  stop : Nat
  writes : List Nat

/-- A table that accounts for every segment an assumption selects at a scalar boundary. -/
@[expose] def Hooks (L : Launch) (g : Nat) (tab : Nat → Option Hook) : Prop :=
  ∀ t a u, t.sub = 0 → t.acc = [] → a ∈ Assumptions.all → a.segmentRule L g t = some (.ok u) →
    ∃ h, tab t.pc = some h ∧ u.pc = h.stop ∧ u.sub = 0 ∧ u.acc = [] ∧ u.fault = t.fault ∧
      ∀ r, r ∉ h.writes → u.regs r = t.regs r

/-- The software `exp2` instances: the template assignment fixes the clobber set even when the
input faults. -/
@[expose] def hooks (pc : Nat) : Option Hook := do
  guard (Assumptions.emuSites.contains pc)
  let asg ← Assumptions.matchEmu Assumptions.emuBody (kernel.code.drop pc) []
  return ⟨pc + 11, Assumptions.emuWrites.map (Assumptions.emuReg asg)⟩

private theorem foldl_update_other {β : Type} {f : β → Nat} {v : β → Option Value}
    {rs : Nat → Option Value} {r : Nat} :
    ∀ l : List β, (∀ x ∈ l, f x ≠ r) →
      (l.foldl (fun rs x => Function.update rs (f x) (v x)) rs) r = rs r
  | [], _ => rfl
  | x :: l, h => by
    rw [List.foldl_cons, foldl_update_other l (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      Function.update_of_ne (h x (by simp)).symm]

private theorem execEmu_spec {t u : TState} {asg : List (Assumptions.EmuSlot × Nat)}
    (h : Assumptions.execEmu asg t = some (.ok u)) :
    u.pc = t.pc + 11 ∧ u.sub = 0 ∧ u.acc = [] ∧ u.fault = t.fault ∧
      ∀ r, r ∉ Assumptions.emuWrites.map (Assumptions.emuReg asg) →
      u.regs r = t.regs r := by
  unfold Assumptions.execEmu Assumption.bindRead at h
  split at h
  · cases h
  · cases h
  · simp only [Option.some.injEq] at h
    split_ifs at h
    all_goals cases h
    all_goals
      refine ⟨rfl, rfl, rfl, rfl, fun r hr => ?_⟩
      have hy : r ≠ Assumptions.emuReg asg .y := fun he => hr (List.mem_map.mpr
        ⟨.y, by simp [Assumptions.emuWrites], he.symm⟩)
      simp only
      rw [Function.update_of_ne hy]
      exact foldl_update_other (f := Assumptions.emuReg asg) (v := fun _ => none) _
        (fun s hs he => hr (List.mem_map.mpr ⟨s, hs, he⟩))

theorem hooks_ok : Hooks L g hooks := by
  intro t a u hs ha hm h
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try cases h
  change (if Assumptions.emuSites.contains t.pc ∧ t.sub = 0 ∧ t.acc.isEmpty then
    (Assumptions.matchEmu Assumptions.emuBody (kernel.code.drop t.pc) []).bind
      (Assumptions.execEmu · t) else none) = some (.ok u) at h
  split at h
  · rename_i active
    obtain ⟨asg, hm, he⟩ := Option.bind_eq_some_iff.mp h
    have hin : t.pc ∈ Assumptions.emuSites := by simpa using active.1
    exact ⟨⟨t.pc + 11, Assumptions.emuWrites.map (Assumptions.emuReg asg)⟩,
      by simp [hooks, guard, hin, hm], execEmu_spec he⟩
  · cases h

/-! ## Frames of the kernel's local rules -/

private theorem frame_next_setReg {op : Op} {t : TState} {d : Nat} {v : Value}
    (hpc : Proof.nextPc op t.pc = t.pc + 1) (hd : d ∈ Proof.writesRegs op) :
    Proof.LocalFrame op t (PTX.next (setReg t d v)) :=
  ⟨.inl hpc.symm, rfl, rfl, rfl, fun r hr =>
    Function.update_of_ne (fun e => hr (by subst e; exact hd)) _ _⟩

/-- Closes the frame of a kernel-local reading: one destination of a floating instruction or a
conversion, continuing at the next position. -/
local macro "rule_frame" : tactic => `(tactic| (
  repeat' (first | split_ifs at * | split at * | (simp only [Assumption.bindRead] at *))
  all_goals first
    | (cases ‹_ = _›; done)
    | (simp only [Option.some.injEq, Except.ok.injEq, pure, Except.pure] at *
       subst_vars
       exact frame_next_setReg rfl (by simp_all [Proof.writesRegs]))
    | (simp_all; done)))

private theorem lg2_frame {t t' : TState} {op : Op}
    (h : Assumptions.lg2Exact.localRule L g t op = some (.ok t')) :
    Proof.LocalFrame op t t' := by
  simp only [Assumptions.lg2Exact] at h
  rule_frame

private theorem divFull_frame {t t' : TState} {op : Op}
    (h : Assumptions.divFullExact.localRule L g t op = some (.ok t')) :
    Proof.LocalFrame op t t' := by
  simp only [Assumptions.divFullExact] at h
  rule_frame

private theorem neg_frame {t t' : TState} {op : Op}
    (h : Assumptions.negExact.localRule L g t op = some (.ok t')) :
    Proof.LocalFrame op t t' := by
  simp only [Assumptions.negExact] at h
  rule_frame

private theorem bf16_frame {t t' : TState} {op : Op}
    (h : Assumptions.bf16Exact.localRule L g t op = some (.ok t')) :
    Proof.LocalFrame op t t' := by
  simp only [Assumptions.bf16Exact] at h
  rule_frame

/-- **Every local rule of the kernel's assumptions writes only its instruction's registers.** -/
theorem rulesFrame : Proof.RulesFrame Assumptions.all := by
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  rotate_right
  · intro _ _ _ _ _ h; cases h
  · exact fun _ _ _ _ _ => Proof.idealReal_frame
  · exact fun _ _ _ _ _ => Proof.approxExact_frame
  · intro _ _ _ _ _ h; cases h
  · exact fun _ _ _ _ _ => lg2_frame
  · exact fun _ _ _ _ _ => divFull_frame
  · exact fun _ _ _ _ _ => neg_frame
  · exact fun _ _ _ _ _ => bf16_frame
  all_goals intro _ _ _ _ _ h; cases h

theorem localFrameOfRule {t u : TState} {op : Op}
    (h : execLocalRule Assumptions.all L g t op = .ok u) : Proof.LocalFrame op t u := by
  unfold execLocalRule at h
  split at h
  · rename_i v hv
    obtain ⟨a, ha, hr⟩ := List.exists_of_findSome?_eq_some hv
    exact rulesFrame a ha L g t op u (h ▸ hr)
  · exact Proof.execLocal_frame h

/-! ## The havoc crossing -/

/-- A forward branch inside the stretch, or a straight instruction. -/
@[expose] def forward (op : Op) (pc b : Nat) : Bool :=
  match op with
  | .bra target _ => decide (pc < target) && decide (target ≤ b)
  | .brx .. => false
  | _ => true

/-- One instruction of a checked stretch. -/
@[expose] def checkIns (tab : Nat → Option Hook) (keep : List Nat) (offs : List (Nat × Bool))
    (b pc : Nat) (ins : Instr) : Bool :=
  if ins.op.isLocal then
    forward ins.op pc b && (Proof.writesRegs ins.op).all (fun r => !keep.contains r) &&
      match tab pc with
      | none => true
      | some h => decide (pc < h.stop) && decide (h.stop ≤ b) &&
          h.writes.all (fun r => !keep.contains r)
  else match ins.guard with
    | some x => offs.contains x
    | none => false

/-- Check a decoded stretch in one pass. -/
@[expose] def check (tab : Nat → Option Hook) (keep : List Nat) (offs : List (Nat × Bool))
    (a b : Nat) (ops : List Instr) : Bool :=
  (ops.zipIdx a).all fun (ins, pc) => checkIns tab keep offs b pc ins

private theorem lands {op : Op} {t u : TState} {b : Nat} (hs : forward op t.pc b = true)
    (h : Proof.LocalFrame op t u) : t.pc < u.pc ∧ u.pc ≤ b ∨ u.pc = t.pc + 1 := by
  rcases h.pc with h | h
  · unfold Proof.nextPc at h
    split at h
    · simp only [forward, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact .inl ⟨h ▸ hs.1, h ▸ hs.2⟩
    · exact .inr h
  · unfold Proof.BrxTarget at h
    split at h
    · simp [forward] at hs
    · exact h.elim

/-- The stability of a register predicate across a stretch that writes no `keep` register and
nothing outside `W`. -/
@[expose] def Stable (keep W : List Nat) (P : (Nat → Option Value) → Prop) : Prop :=
  ∀ R R', (∀ r ∈ keep, R' r = R r) → (∀ r, r ∉ W → R' r = R r) → P R → P R'

private theorem not_mem_of_all {keep : List Nat} {l : List Nat}
    (h : l.all (fun r => !keep.contains r) = true) {r : Nat} (hr : r ∈ keep) : r ∉ l := by
  intro hm
  have := List.all_eq_true.mp h r hm
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rw [List.contains_iff_mem.mpr hr] at this
  cases this

/-- **The havoc crossing.** -/
theorem havoc_from {tab : Nat → Option Hook} {keep W : List Nat} {offs : List (Nat × Bool)}
    {a b : Nat} {P : (Nat → Option Value) → Prop}
    (hh : Hooks L g tab) (hlen : b ≤ kernel.code.length)
    (hc : check tab keep offs a b ((kernel.code.drop a).take (b - a)) = true)
    (hW : ∀ pc, a ≤ pc → pc < b → ∀ r ∈ Proof.writesRegs (instrAt pc).op, r ∈ W)
    (hWh : ∀ pc h, a ≤ pc → pc < b → tab pc = some h → ∀ r ∈ h.writes, r ∈ W)
    (hP : Stable keep W P) (hoff : ∀ R, P R → ∀ x ∈ offs, R x.1 = some (.pred x.2))
    {t : TState} (ha : a ≤ t.pc) (hb : t.pc ≤ b) (hs : t.sub = 0) (hacc : t.acc = [])
    (hf : t.fault = none) (hp : P t.regs) : Reaches L g t b P := by
  by_cases he : t.pc = b
  · exact ⟨t, .refl, .inl ⟨he, hs, hacc, hf, hp⟩⟩
  have hlt : t.pc < b := by omega
  let ins := kernel.code[t.pc]'(by omega)
  have hcode : kernel.code[t.pc]? = some ins := List.getElem?_eq_getElem (by omega)
  have hinstr : instrAt t.pc = ins := by simp [instrAt, hcode]
  have hm : (ins, t.pc) ∈ (((kernel.code.drop a).take (b - a)).zipIdx a) := by
    apply List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr
    refine ⟨ha, ?_⟩
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le ha]
    exact hcode
  have hck := List.all_eq_true.mp hc _ hm
  simp only [checkIns] at hck
  have hWt : ∀ r ∈ Proof.writesRegs ins.op, r ∈ W := hinstr ▸ hW t.pc ha hlt
  -- the continuation from a state after one step
  have cont : ∀ u : TState, out kernel Assumptions.all L g t = .tau u → t.pc < u.pc →
      u.pc ≤ b → u.sub = 0 → u.acc = [] → u.fault = none → P u.regs → Reaches L g t b P := by
    intro u hout h1 h2 h3 h4 h5 h6
    exact reaches_tau hout
      (havoc_from hh hlen hc hW hWh hP hoff (by omega) h2 h3 h4 h5 h6)
  split at hck
  · rename_i hloc
    obtain ⟨⟨hfw, hwk⟩, hhook⟩ := by simpa only [Bool.and_eq_true] using hck
    cases hg : guardHolds t ins.guard with
    | error f =>
      exact reaches_ub (f := f) (by simp [out, hf, hcode, hg])
    | ok gb =>
      cases gb with
      | false =>
        refine cont (skip t) (by simp [out, hf, hcode, hg]) (by simp [skip]) (by simp [skip]; omega)
          rfl rfl (by simp [skip, hf]) (by simpa [skip] using hp)
      | true =>
        cases hex : execLocalA Assumptions.all L g t ins.op with
        | error f =>
          exact reaches_ub (f := f) (by simp [out, hf, hcode, hg, hloc, hex])
        | ok u =>
          have hout : out kernel Assumptions.all L g t = .tau u := by
            simp [out, hf, hcode, hg, hloc, hex]
          unfold execLocalA at hex
          split at hex
          · rename_i v hv
            obtain ⟨asmp, ham, hr⟩ := List.exists_of_findSome?_eq_some hv
            obtain ⟨h, htab, hpc, hsub, hacc', hfu, hreg⟩ :=
              hh t asmp u hs hacc ham (hex ▸ hr)
            simp only [htab, Bool.and_eq_true, decide_eq_true_eq] at hhook
            refine cont u hout (hpc ▸ hhook.1.1) (hpc ▸ hhook.1.2) hsub hacc' (hfu.trans hf) ?_
            refine hP _ _ (fun r hr => hreg r (not_mem_of_all hhook.2 hr)) (fun r hr => ?_) hp
            exact hreg r (fun hm => hr (hWh t.pc h ha hlt htab r hm))
          · have frame := localFrameOfRule hex
            have hregs : P u.regs := by
              refine hP _ _ (fun r hr => frame.regs r (not_mem_of_all hwk hr)) (fun r hr => ?_) hp
              exact frame.regs r (fun hm => hr (hWt r hm))
            rcases lands hfw frame with ⟨h1, h2⟩ | h1
            · exact cont u hout h1 h2 (frame.sub.trans hs) (frame.acc.trans hacc)
                (frame.fault.trans hf) hregs
            · exact cont u hout (by omega) (by omega) (frame.sub.trans hs) (frame.acc.trans hacc)
                (frame.fault.trans hf) hregs
  · rename_i hloc
    split at hck
    · rename_i x hx
      have hr := hoff _ hp x (List.contains_iff_mem.mp hck)
      obtain ⟨p, neg⟩ := x
      have hg : guardHolds t ins.guard = .ok false := by
        simp [hx, guardHolds, readReg, hr, bind, Except.bind, pure, Except.pure]
      refine cont (skip t) (by simp [out, hf, hcode, hg]) (by simp [skip]) (by simp [skip]; omega)
        rfl rfl (by simp [skip, hf]) (by simpa [skip] using hp)
    · cases hck
termination_by b - t.pc
decreasing_by omega

/-- **The havoc crossing** of a checked stretch from its first pc. -/
theorem havoc {tab : Nat → Option Hook} {keep W : List Nat} {offs : List (Nat × Bool)}
    {a b : Nat} {P : (Nat → Option Value) → Prop}
    (hh : Hooks L g tab) (hab : a ≤ b) (hlen : b ≤ kernel.code.length)
    (hc : check tab keep offs a b ((kernel.code.drop a).take (b - a)) = true)
    (hW : ∀ pc, a ≤ pc → pc < b → ∀ r ∈ Proof.writesRegs (instrAt pc).op, r ∈ W)
    (hWh : ∀ pc h, a ≤ pc → pc < b → tab pc = some h → ∀ r ∈ h.writes, r ∈ W)
    (hP : Stable keep W P) (hoff : ∀ R, P R → ∀ x ∈ offs, R x.1 = some (.pred x.2)) :
    Seg L g a b P P :=
  fun _ hpc hs ha hf hp =>
    havoc_from hh hlen hc hW hWh hP hoff (by omega) (by omega) hs ha hf hp

/-! ## Single steps and branches -/

theorem segFree_all {t : TState} (hpc : Assumptions.emuSites.contains t.pc = false) :
    ∀ a ∈ Assumptions.all, a.segmentRule L g t = none := by
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (have hn : t.pc ∉ Assumptions.emuSites := by simpa using hpc
       simp [Assumptions.swExp2, hn])

/-- The operations no assumption of the kernel reads: everything but floating operations and
conversions. -/
@[expose] def intTy : DType → Bool
  | .int _ _ => true
  | _ => false

/-- The operations no assumption of the kernel reads: everything but floating operations and
conversions with a floating type. -/
@[expose] def plainOp : Op → Bool
  | .float _ => false
  | .cvt c => intTy c.dst && intTy c.src
  | _ => true

private theorem cvt_int {op : Op} (hop : plainOp op = true) :
    ∀ c : CvtInstr, op = .cvt c → ∃ k w, c.dst = .int k w := by
  intro c hc
  subst hc
  simp only [plainOp, Bool.and_eq_true] at hop
  obtain ⟨h, -⟩ := hop
  cases hd : c.dst <;> simp_all [intTy]

private theorem localRule_all {t : TState} {op : Op} (hop : plainOp op = true) :
    ∀ a ∈ Assumptions.all, a.localRule L g t op = none := by
  have hc := cvt_int hop
  have h1 : Assumption.FloatForm.ofOp op = none := by
    cases op with
    | cvt c =>
      obtain ⟨k, w, hd⟩ := hc c rfl
      simp [Assumption.FloatForm.ofOp, CvtInstr.widenF16?, CvtInstr.packF16?, hd]
    | _ => simp_all [plainOp, Assumption.FloatForm.ofOp]
  have h2 : Assumption.ApproxForm.ofOp op = none := by
    cases op <;> simp_all [plainOp, Assumption.ApproxForm.ofOp]
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Assumptions.idealArith, Assumption.idealReal, h1]
  · simp [Assumptions.approx, Assumption.approxExact, h2]
  · rfl
  · simp only [Assumptions.lg2Exact]; split_ifs
    · cases op <;> simp_all [plainOp]
    · rfl
  · simp only [Assumptions.divFullExact]; split_ifs
    · cases op <;> simp_all [plainOp]
    · rfl
  · simp only [Assumptions.negExact]; split_ifs
    · cases op <;> simp_all [plainOp]
    · rfl
  · simp only [Assumptions.bf16Exact]
    cases op with
    | cvt c =>
      obtain ⟨k, w, hd⟩ := hc c rfl
      simp [hd]
    | _ => simp_all [plainOp]
  all_goals rfl

/-- Away from the software `exp2` instances a plain operation runs its Core rule. -/
theorem execLocalA_plain {t : TState} {op : Op}
    (hpc : Assumptions.emuSites.contains t.pc = false) (hop : plainOp op = true) :
    execLocalA Assumptions.all L g t op = execLocal L g t op :=
  Core.execLocalA_of_noSeg_noRule (segFree_all hpc) (localRule_all hop)

/-- One unguarded local instruction whose outcome is known on the states of `P`. -/
theorem seg_one {pc : Nat} {op : Op} {P Q : (Nat → Option Value) → Prop}
    (hc : kernel.code[pc]? = some ⟨none, op⟩) (hl : op.isLocal = true)
    (h : ∀ t : TState, t.pc = pc → t.sub = 0 → t.acc = [] → t.fault = none → P t.regs →
      (∃ f, execLocalA Assumptions.all L g t op = .error f) ∨
      ∃ u, execLocalA Assumptions.all L g t op = .ok u ∧ u.pc = pc + 1 ∧ u.sub = 0 ∧
        u.acc = [] ∧ u.fault = none ∧ Q u.regs) :
    Seg L g pc (pc + 1) P Q := by
  intro t hpc hs ha hf hp
  have hc' : kernel.code[t.pc]? = some ⟨none, op⟩ := hpc ▸ hc
  rcases h t hpc hs ha hf hp with ⟨f, he⟩ | ⟨u, he, h1, h2, h3, h4, h5⟩
  · exact reaches_ub (f := f) (by simp [out, hf, hc', guardHolds, pure, Except.pure, hl, he])
  · exact reaches_tau (u := u) (by simp [out, hf, hc', guardHolds, pure, Except.pure, hl, he])
      ⟨u, .refl, .inl ⟨h1, h2, h3, h4, h5⟩⟩

/-- An unconditional branch. -/
theorem seg_jmp {pc target : Nat} {uni : Bool} {P : (Nat → Option Value) → Prop}
    (hc : kernel.code[pc]? = some ⟨none, .bra target uni⟩)
    (hemu : Assumptions.emuSites.contains pc = false) : Seg L g pc target P P := by
  intro t hpc hs ha hf hp
  have hc' : kernel.code[t.pc]? = some ⟨none, .bra target uni⟩ := hpc ▸ hc
  have he : execLocalA Assumptions.all L g t (.bra target uni) = .ok { t with pc := target } :=
    (execLocalA_plain (hpc ▸ hemu) rfl).trans rfl
  exact reaches_tau (u := { t with pc := target })
    (by simp [out, hf, hc', guardHolds, pure, Except.pure, Op.isLocal, he])
    ⟨_, .refl, .inl ⟨rfl, hs, ha, hf, hp⟩⟩

/-- A guarded branch whose predicate is known. -/
theorem seg_bra {pc target p : Nat} {neg uni : Bool} {P : (Nat → Option Value) → Prop} (b : Bool)
    (hc : kernel.code[pc]? = some ⟨some (p, neg), .bra target uni⟩)
    (hemu : Assumptions.emuSites.contains pc = false)
    (hP : ∀ R, P R → R p = some (.pred b)) :
    Seg L g pc (if (b != neg) = true then target else pc + 1) P P := by
  intro t hpc hs ha hf hp
  have hc' : kernel.code[t.pc]? = some ⟨some (p, neg), .bra target uni⟩ := hpc ▸ hc
  have hg : guardHolds t (some (p, neg)) = .ok (b != neg) := by
    simp [guardHolds, readReg, hP _ hp, bind, Except.bind, pure, Except.pure]
  cases hb : (b != neg)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact reaches_tau (u := skip t) (by simp [out, hf, hc', hg, hb])
      ⟨_, .refl, .inl ⟨by simp [skip, hpc], rfl, rfl, by simp [skip, hf], by simpa [skip]⟩⟩
  · have he : execLocalA Assumptions.all L g t (.bra target uni) = .ok { t with pc := target } :=
      (execLocalA_plain (hpc ▸ hemu) rfl).trans rfl
    simp only [↓reduceIte]
    exact reaches_tau (u := { t with pc := target })
      (by simp [out, hf, hc', hg, hb, Op.isLocal, he])
      ⟨_, .refl, .inl ⟨rfl, hs, ha, hf, hp⟩⟩

/-- A straight path of plain instructions evaluated by `execPath`. -/
theorem seg_path {a b : Nat} {p : List (Nat × Instr)} {P Q : (Nat → Option Value) → Prop}
    (htab : checkCodeTable kernel p)
    (hplain : p.all (fun e => !(Assumptions.emuSites.contains e.1) && plainOp e.2.op) = true)
    (h : ∀ t : TState, t.pc = a → t.sub = 0 → t.acc = [] → t.fault = none → P t.regs →
      ∃ u, execPath [] L g p t = some u ∧ u.pc = b ∧ u.sub = 0 ∧ u.acc = [] ∧
        u.fault = none ∧ Q u.regs) :
    Seg L g a b P Q := by
  intro t hpc hs ha hf hp
  obtain ⟨u, hx, h1, h2, h3, h4, h5⟩ := h t hpc hs ha hf hp
  have hx' : execPath Assumptions.all L g p t = some u := by
    rw [← hx]
    clear hx h hpc hs ha hf hp
    induction p generalizing t with
    | nil => rfl
    | cons e rest ih =>
      obtain ⟨pc, ins⟩ := e
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hplain
      obtain ⟨⟨h1, h2⟩, h3⟩ := hplain
      have htab' : checkCodeTable kernel rest := by
        simp only [checkCodeTable, List.map_cons, List.cons.injEq] at htab; exact htab.2
      simp only [execPath]
      split_ifs with hpc
      · have : execInstr Assumptions.all L g ins t = execInstr [] L g ins t := by
          simp only [execInstr, execLocalA_plain (L := L) (g := g) (hpc ▸ h1) h2,
            execLocalA_nil]
        rw [this]
        cases execInstr [] L g ins t with
        | none => rfl
        | some t1 => exact ih htab' h3 t1
      · rfl
  exact ⟨u, run_rtg (runPath_generic htab hx'), .inl ⟨h1, h2, h3, h4, h5⟩⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end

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

/-- The sign extension of a 32-bit word to 64 bits, as a natural number. -/
@[expose] def sx (n : Nat) : Nat := n % 2^32 + n % 2^32 / 2^31 * (2^64 - 2^32)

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

/-! ## Ref.EpiPack -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue

open PTX PTX.V5.Cert
open PTX.V5.Core (tau_det out_tau)

noncomputable section

/-- The reciprocal and the words returned by the accumulator load. -/
@[expose] def PackInput (r : Nat) : Prop := r = 1761 ∨ (1763 ≤ r ∧ r < 1827)

/-- The 32 accumulator pairs followed by the two copies of the reciprocal. -/
@[expose] def packSources (j : Nat) : Nat × Nat :=
  if j < 32 then (1763 + 2 * j, 1764 + 2 * j) else (1761, 1761)

theorem packSources_input (j : Nat) :
    PackInput (packSources j).1 ∧ PackInput (packSources j).2 := by
  unfold packSources PackInput
  split
  · simp
    omega
  · simp

@[expose] def packValue (V : Nat → Value) (j : Nat) : Value :=
  joinValue (V (packSources j).1) (V (packSources j).2)

private def packOp (j : Nat) : Op :=
  .move ⟨.pack, .int .b 64, [some (2346 + j)], [.reg (packSources j).1, .reg (packSources j).2]⟩

private theorem packFetch (j : Fin 33) :
    kernel.code[2609 + j.val]? = some ⟨none, packOp j.val⟩ :=
  shard_code_fin Cert.Shard5.shardCode_ok
    (pc := fun j : Fin 33 => 2609 + j.val) (ins := fun j => ⟨none, packOp j.val⟩)
    (by kernel_rfl) j

theorem afterLoad_noSegment {pc : Nat} (hp : 2609 ≤ pc) :
    Assumptions.emuSites.contains pc = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [List.contains_iff_mem, Assumptions.emuSites, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, eq⟩ := h
  omega

private theorem packStep {L : Launch} {g : Nat} {t : TState} {V : Nat → Value}
    {j : Nat} (hj : j < 33) (hp : t.pc = 2609 + j) (hf : t.fault = none)
    (hr : ∀ r, PackInput r → t.regs r = some (V r))
    (hw : ∀ r, PackInput r → (V r).bytes = 4) :
    Tau kernel Assumptions.all L g t (next (setReg t (2346 + j) (packValue V j))) := by
  have hc := packFetch ⟨j, hj⟩
  have he := afterLoad_noSegment (pc := t.pc) (by omega)
  refine out_tau hf (hp ▸ hc) rfl rfl ?_
  rw [Softmax.execLocalA_plain he rfl]
  have ha := (packSources_input j).1
  have hb := (packSources_input j).2
  simp [packOp, packValue, execLocal, Op.rule, MoveInstr.rule, execMove, DType.width, readValue,
    readReg, hr _ ha, hr _ hb, hw _ ha, hw _ hb, bind, Except.bind, pure, Except.pure]

private theorem packPrefix {L : Launch} {g : Nat} {t z : TState} {V : Nat → Value}
    (hp : t.pc = 2609) (hf : t.fault = none)
    (hr : ∀ r, PackInput r → t.regs r = some (V r))
    (hw : ∀ r, PackInput r → (V r).bytes = 4)
    (path : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t z) :
    ∀ n ≤ 33, 2609 + n ≤ z.pc →
      ∃ u, u.pc = 2609 + n ∧ u.fault = none ∧
        (∀ r, PackInput r → u.regs r = some (V r)) ∧
        (∀ j < n, u.regs (2346 + j) = some (packValue V j)) ∧
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) u z := by
  intro n
  induction n with
  | zero =>
    intro _ _
    exact ⟨t, hp, hf, hr, fun j hj => (Nat.not_lt_zero j hj).elim, path⟩
  | succ n ih =>
    intro hn hz
    obtain ⟨u, hpc, hft, hR, hpack, htail⟩ := ih (by omega) (by omega)
    have hs := packStep (L := L) (g := g) (by omega : n < 33) hpc hft hR hw
    rcases Relation.ReflTransGen.cases_head htail with rfl | ⟨w, huw, hwz⟩
    · omega
    · obtain rfl := tau_det huw hs
      refine ⟨_, by simp [next, setReg, hpc, Nat.add_assoc],
        by simpa [next, setReg] using hft, ?_, ?_, hwz⟩
      · intro r h
        have hne : r ≠ 2346 + n := by unfold PackInput at h; omega
        simpa [next, setReg, Function.update_of_ne hne] using hR r h
      · intro j hj
        by_cases h : j = n
        · subst j
          simp [next, setReg]
        · have hne : 2346 + j ≠ 2346 + n := by omega
          simpa [next, setReg, Function.update_of_ne hne] using hpack j (by omega)

/-- Along any local path that reaches the products, the packs have written all 33 pairs. -/
theorem packBefore {L : Launch} {g : Nat} {t z : TState} {V : Nat → Value}
    (hp : t.pc = 2609) (hf : t.fault = none)
    (hr : ∀ r, PackInput r → t.regs r = some (V r))
    (hw : ∀ r, PackInput r → (V r).bytes = 4)
    (path : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t z) (hz : 2642 ≤ z.pc) :
    ∃ u, u.pc = 2642 ∧ u.fault = none ∧
      (∀ j < 33, u.regs (2346 + j) = some (packValue V j)) ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u z := by
  obtain ⟨u, hpc, hft, -, hout, htail⟩ := packPrefix hp hf hr hw path 33 le_rfl hz
  exact ⟨u, hpc, hft, hout, htail⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue

end
end

/-! ## Ref.SoftmaxV5SegL -/

section

public section

/-! # Local crossings with local undefined behaviour (`Ref/SoftmaxV5SegL.lean`)

`Reaches` and `Seg` (`Ref/SoftmaxV5Seg.lean`) end a crossing either at its target or at a state
whose next event is undefined behaviour. Every such state the control layer builds is *local*:
the state has faulted, or its instruction is local, or its guard cannot be read (`LocUb`). In
particular the undefined behaviour is never a site event of the next site. `ReachesL` and `SegL`
carry this locality; `ReachesL.weak` and `SegL.weak` forget it. The combinators of this file are
the strict copies of those of `Ref/SoftmaxV5Seg.lean`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert

noncomputable section

variable {L : Launch} {g : Nat}

/-! ## Local undefined behaviour -/

/-- A state whose undefined behaviour is local: it has faulted, or its instruction is local, or
its guard cannot be read. -/
@[expose] def LocUb (u : TState) : Prop :=
  u.fault ≠ none ∨ ∃ ins, kernel.code[u.pc]? = some ins ∧
    (ins.op.isLocal = true ∨ ∃ f, guardHolds u ins.guard = .error f)

theorem locUb_fault {u : TState} {f : Fault} (h : u.fault = some f) : LocUb u :=
  .inl (by simp [h])

theorem locUb_local {u : TState} {ins : Instr} (hc : kernel.code[u.pc]? = some ins)
    (hl : ins.op.isLocal = true) : LocUb u :=
  .inr ⟨ins, hc, .inl hl⟩

theorem locUb_guard {u : TState} {ins : Instr} {f : Fault} (hc : kernel.code[u.pc]? = some ins)
    (hg : guardHolds u ins.guard = .error f) : LocUb u :=
  .inr ⟨ins, hc, .inr ⟨f, hg⟩⟩

/-! ## Strict crossings -/

/-- `Reaches` whose undefined behaviour is local. -/
@[expose] def ReachesL (L : Launch) (g : Nat) (t : TState) (b : Nat)
    (Q : (Nat → Option Value) → Prop) : Prop :=
  ∃ u, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t u ∧
    ((u.pc = b ∧ u.sub = 0 ∧ u.acc = [] ∧ u.fault = none ∧ Q u.regs) ∨
      ∃ f, out kernel Assumptions.all L g u = .ev (.ub f) ∧ LocUb u)

/-- `Seg` whose undefined behaviour is local. -/
@[expose] def SegL (L : Launch) (g : Nat) (a b : Nat) (P Q : (Nat → Option Value) → Prop) :
    Prop :=
  ∀ t : TState, t.pc = a → t.sub = 0 → t.acc = [] → t.fault = none → P t.regs →
    ReachesL L g t b Q

theorem ReachesL.weak {t : TState} {b : Nat} {Q : (Nat → Option Value) → Prop}
    (h : ReachesL L g t b Q) : Reaches L g t b Q := by
  obtain ⟨u, hu, hq | ⟨f, hf, -⟩⟩ := h
  · exact ⟨u, hu, .inl hq⟩
  · exact ⟨u, hu, .inr ⟨f, hf⟩⟩

theorem SegL.weak {a b : Nat} {P Q : (Nat → Option Value) → Prop} (h : SegL L g a b P Q) :
    Seg L g a b P Q :=
  fun t hpc hs ha hf hp => (h t hpc hs ha hf hp).weak

theorem SegL.refl {a : Nat} {P Q : (Nat → Option Value) → Prop} (h : ∀ r, P r → Q r) :
    SegL L g a a P Q :=
  fun t hpc hs ha hf hp => ⟨t, .refl, .inl ⟨hpc, hs, ha, hf, h _ hp⟩⟩

theorem ReachesL.comp {t : TState} {b c : Nat} {Q R : (Nat → Option Value) → Prop}
    (h : ReachesL L g t b Q) (h' : SegL L g b c Q R) : ReachesL L g t c R := by
  obtain ⟨u, hu, hq | hub⟩ := h
  · obtain ⟨hpc, hs, ha, hf, hq⟩ := hq
    obtain ⟨v, hv, hr⟩ := h' u hpc hs ha hf hq
    exact ⟨v, hu.trans hv, hr⟩
  · exact ⟨u, hu, .inr hub⟩

theorem SegL.comp {a b c : Nat} {P Q R : (Nat → Option Value) → Prop}
    (h : SegL L g a b P Q) (h' : SegL L g b c Q R) : SegL L g a c P R :=
  fun t hpc hs ha hf hp => (h t hpc hs ha hf hp).comp h'

theorem SegL.mono {a b : Nat} {P P' Q Q' : (Nat → Option Value) → Prop}
    (h : SegL L g a b P Q) (hp : ∀ r, P' r → P r) (hq : ∀ r, Q r → Q' r) :
    SegL L g a b P' Q' := by
  intro t hpc hs ha hf hp'
  obtain ⟨u, hu, ⟨h1, h2, h3, h4, h5⟩ | hub⟩ := h t hpc hs ha hf (hp _ hp')
  · exact ⟨u, hu, .inl ⟨h1, h2, h3, h4, hq _ h5⟩⟩
  · exact ⟨u, hu, .inr hub⟩

/-- A crossing that ends in a case split on its inputs. -/
theorem SegL.cases {a b : Nat} {P Q : (Nat → Option Value) → Prop} (c : Prop)
    (h1 : c → SegL L g a b P Q) (h2 : ¬ c → SegL L g a b P Q) : SegL L g a b P Q := by
  by_cases hc : c
  · exact h1 hc
  · exact h2 hc

/-- Local undefined behaviour at the current state. -/
theorem reachesL_ub {t : TState} {b : Nat} {Q : (Nat → Option Value) → Prop} {f : Fault}
    (h : out kernel Assumptions.all L g t = .ev (.ub f)) (hl : LocUb t) : ReachesL L g t b Q :=
  ⟨t, .refl, .inr ⟨f, h, hl⟩⟩

/-- A faulted state. -/
theorem reachesL_fault {t : TState} {b : Nat} {Q : (Nat → Option Value) → Prop} {f : Fault}
    (h : t.fault = some f) : ReachesL L g t b Q :=
  reachesL_ub (f := f) (by simp [out, h]) (locUb_fault h)

/-- One local step, then a crossing. -/
theorem reachesL_tau {t u : TState} {b : Nat} {Q : (Nat → Option Value) → Prop}
    (h : out kernel Assumptions.all L g t = .tau u) (hu : ReachesL L g u b Q) :
    ReachesL L g t b Q := by
  obtain ⟨v, hv, hr⟩ := hu
  exact ⟨v, .head h hv, hr⟩

/-! ## The havoc crossing -/

private theorem landsL {op : Op} {t u : TState} {b : Nat} (hs : forward op t.pc b = true)
    (h : Proof.LocalFrame op t u) : t.pc < u.pc ∧ u.pc ≤ b ∨ u.pc = t.pc + 1 := by
  rcases h.pc with h | h
  · unfold Proof.nextPc at h
    split at h
    · simp only [forward, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact .inl ⟨h ▸ hs.1, h ▸ hs.2⟩
    · exact .inr h
  · unfold Proof.BrxTarget at h
    split at h
    · simp [forward] at hs
    · exact h.elim

private theorem not_mem_of_allL {keep : List Nat} {l : List Nat}
    (h : l.all (fun r => !keep.contains r) = true) {r : Nat} (hr : r ∈ keep) : r ∉ l := by
  intro hm
  have := List.all_eq_true.mp h r hm
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rw [List.contains_iff_mem.mpr hr] at this
  cases this

/-- **The havoc crossing**, strict. -/
theorem havocL_from {tab : Nat → Option Hook} {keep W : List Nat} {offs : List (Nat × Bool)}
    {a b : Nat} {P : (Nat → Option Value) → Prop}
    (hh : Hooks L g tab) (hlen : b ≤ kernel.code.length)
    (hc : check tab keep offs a b ((kernel.code.drop a).take (b - a)) = true)
    (hW : ∀ pc, a ≤ pc → pc < b → ∀ r ∈ Proof.writesRegs (instrAt pc).op, r ∈ W)
    (hWh : ∀ pc h, a ≤ pc → pc < b → tab pc = some h → ∀ r ∈ h.writes, r ∈ W)
    (hP : Stable keep W P) (hoff : ∀ R, P R → ∀ x ∈ offs, R x.1 = some (.pred x.2))
    {t : TState} (ha : a ≤ t.pc) (hb : t.pc ≤ b) (hs : t.sub = 0) (hacc : t.acc = [])
    (hf : t.fault = none) (hp : P t.regs) : ReachesL L g t b P := by
  by_cases he : t.pc = b
  · exact ⟨t, .refl, .inl ⟨he, hs, hacc, hf, hp⟩⟩
  have hlt : t.pc < b := by omega
  let ins := kernel.code[t.pc]'(by omega)
  have hcode : kernel.code[t.pc]? = some ins := List.getElem?_eq_getElem (by omega)
  have hinstr : instrAt t.pc = ins := by simp [instrAt, hcode]
  have hm : (ins, t.pc) ∈ (((kernel.code.drop a).take (b - a)).zipIdx a) := by
    apply List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr
    refine ⟨ha, ?_⟩
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le ha]
    exact hcode
  have hck := List.all_eq_true.mp hc _ hm
  simp only [checkIns] at hck
  have hWt : ∀ r ∈ Proof.writesRegs ins.op, r ∈ W := hinstr ▸ hW t.pc ha hlt
  have cont : ∀ u : TState, out kernel Assumptions.all L g t = .tau u → t.pc < u.pc →
      u.pc ≤ b → u.sub = 0 → u.acc = [] → u.fault = none → P u.regs → ReachesL L g t b P := by
    intro u hout h1 h2 h3 h4 h5 h6
    exact reachesL_tau hout
      (havocL_from hh hlen hc hW hWh hP hoff (by omega) h2 h3 h4 h5 h6)
  split at hck
  · rename_i hloc
    obtain ⟨⟨hfw, hwk⟩, hhook⟩ := by simpa only [Bool.and_eq_true] using hck
    cases hg : guardHolds t ins.guard with
    | error f =>
      exact reachesL_ub (f := f) (by simp [out, hf, hcode, hg]) (locUb_guard hcode hg)
    | ok gb =>
      cases gb with
      | false =>
        refine cont (skip t) (by simp [out, hf, hcode, hg]) (by simp [skip]) (by simp [skip]; omega)
          rfl rfl (by simp [skip, hf]) (by simpa [skip] using hp)
      | true =>
        cases hex : execLocalA Assumptions.all L g t ins.op with
        | error f =>
          exact reachesL_ub (f := f) (by simp [out, hf, hcode, hg, hloc, hex])
            (locUb_local hcode hloc)
        | ok u =>
          have hout : out kernel Assumptions.all L g t = .tau u := by
            simp [out, hf, hcode, hg, hloc, hex]
          unfold execLocalA at hex
          split at hex
          · rename_i v hv
            obtain ⟨asmp, ham, hr⟩ := List.exists_of_findSome?_eq_some hv
            obtain ⟨h, htab, hpc, hsub, hacc', hfu, hreg⟩ :=
              hh t asmp u hs hacc ham (hex ▸ hr)
            simp only [htab, Bool.and_eq_true, decide_eq_true_eq] at hhook
            refine cont u hout (hpc ▸ hhook.1.1) (hpc ▸ hhook.1.2) hsub hacc' (hfu.trans hf) ?_
            refine hP _ _ (fun r hr => hreg r (not_mem_of_allL hhook.2 hr)) (fun r hr => ?_) hp
            exact hreg r (fun hm => hr (hWh t.pc h ha hlt htab r hm))
          · have frame := localFrameOfRule hex
            have hregs : P u.regs := by
              refine hP _ _ (fun r hr => frame.regs r (not_mem_of_allL hwk hr))
                (fun r hr => ?_) hp
              exact frame.regs r (fun hm => hr (hWt r hm))
            rcases landsL hfw frame with ⟨h1, h2⟩ | h1
            · exact cont u hout h1 h2 (frame.sub.trans hs) (frame.acc.trans hacc)
                (frame.fault.trans hf) hregs
            · exact cont u hout (by omega) (by omega) (frame.sub.trans hs) (frame.acc.trans hacc)
                (frame.fault.trans hf) hregs
  · rename_i hloc
    split at hck
    · rename_i x hx
      have hr := hoff _ hp x (List.contains_iff_mem.mp hck)
      obtain ⟨p, neg⟩ := x
      have hg : guardHolds t ins.guard = .ok false := by
        simp [hx, guardHolds, readReg, hr, bind, Except.bind, pure, Except.pure]
      refine cont (skip t) (by simp [out, hf, hcode, hg]) (by simp [skip]) (by simp [skip]; omega)
        rfl rfl (by simp [skip, hf]) (by simpa [skip] using hp)
    · cases hck
termination_by b - t.pc
decreasing_by omega

/-- **The havoc crossing** of a checked stretch from its first pc, strict. -/
theorem havocL {tab : Nat → Option Hook} {keep W : List Nat} {offs : List (Nat × Bool)}
    {a b : Nat} {P : (Nat → Option Value) → Prop}
    (hh : Hooks L g tab) (hab : a ≤ b) (hlen : b ≤ kernel.code.length)
    (hc : check tab keep offs a b ((kernel.code.drop a).take (b - a)) = true)
    (hW : ∀ pc, a ≤ pc → pc < b → ∀ r ∈ Proof.writesRegs (instrAt pc).op, r ∈ W)
    (hWh : ∀ pc h, a ≤ pc → pc < b → tab pc = some h → ∀ r ∈ h.writes, r ∈ W)
    (hP : Stable keep W P) (hoff : ∀ R, P R → ∀ x ∈ offs, R x.1 = some (.pred x.2)) :
    SegL L g a b P P :=
  fun _ hpc hs ha hf hp =>
    havocL_from hh hlen hc hW hWh hP hoff (by omega) (by omega) hs ha hf hp

/-! ## Single steps and branches -/

/-- One unguarded local instruction whose outcome is known on the states of `P`, strict. -/
theorem seg_oneL {pc : Nat} {op : Op} {P Q : (Nat → Option Value) → Prop}
    (hc : kernel.code[pc]? = some ⟨none, op⟩) (hl : op.isLocal = true)
    (h : ∀ t : TState, t.pc = pc → t.sub = 0 → t.acc = [] → t.fault = none → P t.regs →
      (∃ f, execLocalA Assumptions.all L g t op = .error f) ∨
      ∃ u, execLocalA Assumptions.all L g t op = .ok u ∧ u.pc = pc + 1 ∧ u.sub = 0 ∧
        u.acc = [] ∧ u.fault = none ∧ Q u.regs) :
    SegL L g pc (pc + 1) P Q := by
  intro t hpc hs ha hf hp
  have hc' : kernel.code[t.pc]? = some ⟨none, op⟩ := hpc ▸ hc
  rcases h t hpc hs ha hf hp with ⟨f, he⟩ | ⟨u, he, h1, h2, h3, h4, h5⟩
  · exact reachesL_ub (f := f) (by simp [out, hf, hc', guardHolds, pure, Except.pure, hl, he])
      (locUb_local hc' hl)
  · exact reachesL_tau (u := u) (by simp [out, hf, hc', guardHolds, pure, Except.pure, hl, he])
      ⟨u, .refl, .inl ⟨h1, h2, h3, h4, h5⟩⟩

/-- An unconditional branch, strict. -/
theorem seg_jmpL {pc target : Nat} {uni : Bool} {P : (Nat → Option Value) → Prop}
    (hc : kernel.code[pc]? = some ⟨none, .bra target uni⟩)
    (hemu : Assumptions.emuSites.contains pc = false) : SegL L g pc target P P := by
  intro t hpc hs ha hf hp
  have hc' : kernel.code[t.pc]? = some ⟨none, .bra target uni⟩ := hpc ▸ hc
  have he : execLocalA Assumptions.all L g t (.bra target uni) = .ok { t with pc := target } :=
    (execLocalA_plain (hpc ▸ hemu) rfl).trans rfl
  exact reachesL_tau (u := { t with pc := target })
    (by simp [out, hf, hc', guardHolds, pure, Except.pure, Op.isLocal, he])
    ⟨_, .refl, .inl ⟨rfl, hs, ha, hf, hp⟩⟩

/-- A guarded branch whose predicate is known, strict. -/
theorem seg_braL {pc target p : Nat} {neg uni : Bool} {P : (Nat → Option Value) → Prop}
    (b : Bool) (hc : kernel.code[pc]? = some ⟨some (p, neg), .bra target uni⟩)
    (hemu : Assumptions.emuSites.contains pc = false)
    (hP : ∀ R, P R → R p = some (.pred b)) :
    SegL L g pc (if (b != neg) = true then target else pc + 1) P P := by
  intro t hpc hs ha hf hp
  have hc' : kernel.code[t.pc]? = some ⟨some (p, neg), .bra target uni⟩ := hpc ▸ hc
  have hg : guardHolds t (some (p, neg)) = .ok (b != neg) := by
    simp [guardHolds, readReg, hP _ hp, bind, Except.bind, pure, Except.pure]
  cases hb : (b != neg)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact reachesL_tau (u := skip t) (by simp [out, hf, hc', hg, hb])
      ⟨_, .refl, .inl ⟨by simp [skip, hpc], rfl, rfl, by simp [skip, hf], by simpa [skip]⟩⟩
  · have he : execLocalA Assumptions.all L g t (.bra target uni) = .ok { t with pc := target } :=
      (execLocalA_plain (hpc ▸ hemu) rfl).trans rfl
    simp only [↓reduceIte]
    exact reachesL_tau (u := { t with pc := target })
      (by simp [out, hf, hc', hg, hb, Op.isLocal, he])
      ⟨_, .refl, .inl ⟨rfl, hs, ha, hf, hp⟩⟩

/-- A straight path of plain instructions evaluated by `execPath`, strict. -/
theorem seg_pathL {a b : Nat} {p : List (Nat × Instr)} {P Q : (Nat → Option Value) → Prop}
    (htab : checkCodeTable kernel p)
    (hplain : p.all (fun e => !(Assumptions.emuSites.contains e.1) && plainOp e.2.op) = true)
    (h : ∀ t : TState, t.pc = a → t.sub = 0 → t.acc = [] → t.fault = none → P t.regs →
      ∃ u, execPath [] L g p t = some u ∧ u.pc = b ∧ u.sub = 0 ∧ u.acc = [] ∧
        u.fault = none ∧ Q u.regs) :
    SegL L g a b P Q := by
  intro t hpc hs ha hf hp
  obtain ⟨u, hx, h1, h2, h3, h4, h5⟩ := h t hpc hs ha hf hp
  have hx' : execPath Assumptions.all L g p t = some u := by
    rw [← hx]
    clear hx h hpc hs ha hf hp
    induction p generalizing t with
    | nil => rfl
    | cons e rest ih =>
      obtain ⟨pc, ins⟩ := e
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hplain
      obtain ⟨⟨h1, h2⟩, h3⟩ := hplain
      have htab' : checkCodeTable kernel rest := by
        simp only [checkCodeTable, List.map_cons, List.cons.injEq] at htab; exact htab.2
      simp only [execPath]
      split_ifs with hpc
      · have : execInstr Assumptions.all L g ins t = execInstr [] L g ins t := by
          simp only [execInstr, execLocalA_plain (L := L) (g := g) (hpc ▸ h1) h2,
            execLocalA_nil]
        rw [this]
        cases execInstr [] L g ins t with
        | none => rfl
        | some t1 => exact ih htab' h3 t1
      · rfl
  exact ⟨u, run_rtg (runPath_generic htab hx'), .inl ⟨h1, h2, h3, h4, h5⟩⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end
