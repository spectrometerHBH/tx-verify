-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Contracts
public import Lemmas.V5.Core.Values
public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.V5.Machine
public import Lemmas.V5.Arith
public import Lemmas.Isa.Rule
public import Lemmas.Execution.EventFrameSource
public import Lemmas.V5.Cert.SymExec
public import Kernels.InklingRelDecode.Proof.Ref.PrologueKit
public import Lemmas.V5.Cert.TypedRun
public import Lemmas.Register.EventRegFrame
public import Kernels.InklingRelDecode.Proof.Ref.Softmax
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Cert.Paths1
import Mathlib.Tactic.FinCases
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Regs
public import Kernels.InklingRelDecode.Proof.Ref.Epilogue
import Kernels.InklingRelDecode.Proof.Cert.Shard0
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
import Kernels.InklingRelDecode.Proof.Cert.Paths0
public import Kernels.InklingRelDecode.Spec
import Lemmas.Cluster.Unit

/-! ## Ref.Mma -/

section

public section

/-! # The MMA warp of the Inkling decode kernel: register-table-free definitions (`Ref/Mma.lean`)

The MMA role runs on warp 7 of the worker warpgroup. It is entered from the worker dispatch loop
(`Dispatch.Site.mmaEntry`, the `brx.idx` target pc 2422) and returns to the dispatch head (pc 2337,
`setmaxnreg.inc 256`). The transition system (`D`, `Site.pc`, `next`, `Inv`, `init`) is the one of
the legacy register-table machine; the concrete-state predicate `AtD` states explicit register
equalities through anchors that read the register numbers out of `Decoded.kernel`.

**Entry contract (pc 2422, `Site.setMaxReg`).** `AtD L R ⟨.setMaxReg, 0, _⟩ t`: the thread is at
pc 2422 with no pending sub-step, accumulator or fault, the registers `keepRegs` (the registers live
at the dispatch head) hold `R`, and `regSmem` (`%r73`) holds `b32 L.sharedBase`. The dispatch hands
over its register file `R`; the TMEM base word (`regTmem`, `%r2`) and the warp word read by the
broadcasts (`regWarpWord`, `%r3`) are among `keepRegs` and need no further form.

**Exit contract (pc 2337, `Site.dispatch`).** `AtD L R ⟨.dispatch, _, _⟩ t`: the thread is at the
dispatch head with no sub-step, accumulator or fault, `regSmem` still holds `b32 L.sharedBase` and
every register of `keepRegs` holds its entry value `R`: the role writes none of them.

Inside the role `AtD` names, per site, the loaded iteration count (`regNum`), the loop bound and
counter (`regNumP1`, `regIter`), the five address cursors of the loop, the mbarrier addresses and
parities of the `kv_ready` (`regKvBar`, `regKvPar`) and `p_ready` (`regPBar`, `regPPar`) waits, the
`s_ready`, `kv_empty`, `o_done` and `o_final` commit addresses, the broadcast predicates and the
election predicates that guard the MMAs and commits. At each MMA issue it names the operands the
issue reads: the Q, K and V shared-memory descriptors, the instruction descriptor, the enable
predicate and the TMEM columns (as `TmemReg`, relative to the TMEM base word). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX PTX.V5.Core

/-- The abstract state: the site, the iteration index and the loaded iteration-count word. -/
structure D where
  site : Site := .setMaxReg
  i : Nat := 0
  word : Value := b32 0

end PTX.Kernels.InklingRelDecode.Proof.Mma

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Mma
open PTX PTX.V5.Core PTX.V5

noncomputable section

/-- The sites of the MMA role (`Contracts.lean`). -/
abbrev Site := Proof.Mma.Site

/-! ## Register anchors read from `Decoded.kernel` -/

/-- First destination register of the instruction at `pc`. -/
@[expose] def dstRegAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .move m => match m.dsts with | some r :: _ => r | _ => 0
    | .int i => match i.dsts with | some r :: _ => r | _ => 0
    | .warp w => match w.dsts with | some r :: _ => r | _ => 0
    | .mem m => match m.dsts with | some r :: _ => r | _ => 0
    | .cvt c => c.d
    | _ => 0
  | none => 0

/-- Register source `k` of the integer instruction at `pc`. -/
@[expose] def intSrcAt (pc k : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .int i => match i.srcs[k]? with | some (.reg r) => r | _ => 0
    | _ => 0
  | none => 0

/-- First register source of the warp instruction at `pc`. -/
@[expose] def warpSrcAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .warp w => match w.srcs with | .reg r :: _ => r | _ => 0
    | _ => 0
  | none => 0

/-- Second (predicate) destination of the warp instruction at `pc` (`elect.sync`). -/
@[expose] def warpDst1At (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .warp w => (w.dsts[1]?).join.getD 0
    | _ => 0
  | none => 0

/-- The shared-memory base word `%r73` (the first source of `add.s32 %r76, %r73, 196608`). -/
abbrev regSmem : Nat := intSrcAt 2428 0
/-- The TMEM base word `%r2` (the first source of `add.s32 %r103, %r2, 256`). -/
abbrev regTmem : Nat := intSrcAt 2427 0
/-- The warp word `%r3` broadcast by the two `shfl.sync.idx`. -/
abbrev regWarpWord : Nat := warpSrcAt 2464
/-- The loaded iteration count `%r10`. -/
abbrev regNum : Nat := dstRegAt 2423
/-- The loop bound `%r11 = %r10 + 1`. -/
abbrev regNumP1 : Nat := dstRegAt 2442
/-- The iteration counter `%r1450`. -/
abbrev regIter : Nat := dstRegAt 2443
/-- The `kv_ready` barrier cursor `%r1449`. -/
abbrev regKvCur : Nat := dstRegAt 2439
/-- The `kv_empty` barrier cursor `%r1447`. -/
abbrev regPvCur : Nat := dstRegAt 2440
/-- The V tile cursor `%r1445`. -/
abbrev regVCur : Nat := dstRegAt 2441
/-- The previous-iteration counter `%r1446`. -/
abbrev regPrev : Nat := dstRegAt 2444
/-- The K tile cursor `%r1448`. -/
abbrev regKCur : Nat := dstRegAt 2445
/-- The ring round `%r12 = i / 3`. -/
abbrev regRing : Nat := dstRegAt 2458
/-- The `kv_ready` mbarrier address `%r13`. -/
abbrev regKvBar : Nat := dstRegAt 2459
/-- The `kv_ready` parity `%r84`. -/
abbrev regKvPar : Nat := dstRegAt 2460
/-- The QK skip predicate `%p8` (the broadcast lane is not 7). -/
abbrev regQkSkip : Nat := dstRegAt 2465
/-- The K tile base `%r14`. -/
abbrev regKBase : Nat := dstRegAt 2469
/-- The `s_ready` commit address `%r88`. -/
abbrev regSReady : Nat := dstRegAt 2476
/-- The QK election predicate `%p10`. -/
abbrev regQkElect : Nat := warpDst1At 2477
/-- The K descriptor base `%rd95`. -/
abbrev regKDesc : Nat := dstRegAt 2479
/-- The PV parity bit `%r16 = (i - 1) % 2`. -/
abbrev regPvPar : Nat := dstRegAt 2503
/-- The shared base word `%r100` of the PV half. -/
abbrev regSmemPv : Nat := dstRegAt 2505
/-- The `p_ready` mbarrier address `%r96`. -/
abbrev regPBar : Nat := dstRegAt 2507
/-- The `p_ready` parity `%r97`. -/
abbrev regPPar : Nat := dstRegAt 2508
/-- The PV skip predicate `%p13`. -/
abbrev regPvSkip : Nat := dstRegAt 2513
/-- The `kv_empty` commit address `%r106`. -/
abbrev regKvEmpty : Nat := dstRegAt 2519
/-- The V tile base `%r15`. -/
abbrev regVBase : Nat := dstRegAt 2521
/-- The PV accumulate predicate `%p14` (`i ≠ 1`). -/
abbrev regPvAcc : Nat := dstRegAt 2524
/-- The PV election predicate `%p15`. -/
abbrev regPvElect : Nat := warpDst1At 2525
/-- The V descriptor base `%rd104`. -/
abbrev regVDesc : Nat := dstRegAt 2527
/-- The `o_done` commit address `%r107`. -/
abbrev regODone : Nat := dstRegAt 2547
/-- The final election predicate `%p18`. -/
abbrev regFinElect : Nat := warpDst1At 2551
/-- The `o_final` commit address `%r111`. -/
abbrev regOFinal : Nat := dstRegAt 2552

/-- The registers live at the dispatch head (pc 2337) and at the role entry (pc 2422): the role
reads `regTmem`, `regWarpWord` and `regSmem` among them and writes none of them. -/
@[expose] def keepRegs : List Nat :=
  [3, 462, regTmem, regWarpWord, 465, 466, 528, 529, 530, 531, 532, regSmem, 1949, 2020]

/-! ## The transition system (as the legacy machine) -/

/-- The instruction index of the QK MMA `j`. -/
@[expose] def qkPc (j : Fin 8) : Nat := if j.val = 0 then 2483 else 2484 + 2 * j.val

/-- The instruction index of the PV MMA `j`. -/
@[expose] def pvPc (j : Fin 8) : Nat := if j.val = 0 then 2530 else 2531 + 2 * j.val

/-- The instruction index of each site. -/
@[expose] def Site.pc : Site → Nat
  | .setMaxReg => 2422 | .ldNum => 2423 | .bar0 => 2424
  | .qkBar => 2461 | .kvWait => 2462 | .qkShfl => 2464
  | .qkBar2 => 2466 | .qkElect => 2477 | .qk j => qkPc j
  | .qkCommit => 2499 | .qkSkip => 2466
  | .pvBar => 2509 | .pWait => 2510 | .pvShfl => 2512
  | .pvBar2 => 2514 | .pvElect => 2525 | .pv j => pvPc j
  | .pvCommit1 => 2546 | .pvCommit2 => 2548 | .pvSkip => 2514
  | .finBar => 2550 | .finElect => 2551 | .finCommit => 2553
  | .bar1 => 2554 | .setMaxRegInc => 2555
  | .dispatch => 2337

abbrev D := Proof.Mma.D

/-- The bits a register holding `v` reads as before truncation (`readBits` of a register): the
integer itself, the bit pattern of a value that has one, none for a pointer. -/
@[expose] def wordBits : Value → Option (BitVec 64)
  | .bits _ x => some x
  | .ptr .. => none
  | v => v.bitPattern.map (BitVec.ofNat 64)

/-- The low 32 bits of a word, as a number. -/
@[expose] def low (v : Value) : Nat := (truncBits 32 ((wordBits v).getD 0)).toNat

/-- The iteration count the role loads. -/
@[expose] def D.limit (d : D) : Nat := low d.word

@[expose] def iterNext (d : D) : D :=
  { d with i := d.i + 1, site := if d.i = d.limit then .finBar
      else if d.i + 1 < d.limit then .qkBar else .pvBar }

@[expose] def afterQk (d : D) : D :=
  if d.i = 0 then iterNext d else { d with site := .pvBar }

@[expose] def issueNext (f : Fin 8 → Site) (commit : Site) (j : Fin 8) : Site :=
  if h : j.val + 1 < 8 then f ⟨j.val + 1, h⟩ else commit

@[expose] def startSite (n : Nat) : Site := if n = 0 ∨ 2147483646 < n then .finBar else .qkBar

@[expose] def next (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  let go := fun s => some (some {d with site := s})
  let emit := fun x => some (some x)
  let poll := fun s => match e.kind with
    | .wait _ _ ok _ _ => if ok then go s else emit d
    | _ => none
  let broadcast := fun yes no => match e.kind with
    | .shfl _ _ _ _ v _ => go (if low v = 7 then yes else no)
    | _ => none
  let elect := fun yes other => match e.kind with
    | .elect _ _ lead => if laneOf L g = lead then go yes else emit other
    | _ => none
  match d.site with
  | .setMaxReg => go .ldNum
  | .ldNum => do
    let .rd _ bs := e.kind | none
    let v ← (rebuild 3 bs).toOption
    emit { d with word := v, site := .bar0 }
  | .bar0 => go (startSite d.limit)
  | .qkBar => go .kvWait
  | .kvWait => poll .qkShfl
  | .qkShfl => broadcast .qkBar2 .qkSkip
  | .qkSkip | .qkCommit => emit (afterQk d)
  | .qkBar2 => go .qkElect
  | .qkElect => elect (.qk 0) (afterQk d)
  | .qk j => go (issueNext .qk .qkCommit j)
  | .pvBar => go .pWait
  | .pWait => poll .pvShfl
  | .pvShfl => broadcast .pvBar2 .pvSkip
  | .pvSkip | .pvCommit2 => emit (iterNext d)
  | .pvBar2 => go .pvElect
  | .pvElect => elect (.pv 0) (iterNext d)
  | .pv j => go (issueNext .pv .pvCommit1 j)
  | .pvCommit1 => go .pvCommit2
  | .finBar => go .finElect
  | .finElect => elect .finCommit {d with site := .bar1}
  | .finCommit => go .bar1
  | .bar1 => go .setMaxRegInc
  | .setMaxRegInc => go .dispatch
  | .dispatch => some none

@[expose] def Inv (d : D) : Prop :=
  match d.site with
  | .setMaxReg | .ldNum | .bar0 => d.i = 0
  | .qkBar | .kvWait | .qkShfl | .qkBar2 | .qkSkip | .qkElect | .qk _ | .qkCommit =>
    d.i < d.limit ∧ d.limit ≤ 2147483646
  | .pvBar | .pWait | .pvShfl | .pvBar2 | .pvSkip | .pvElect | .pv _ | .pvCommit1 | .pvCommit2 =>
    0 < d.i ∧ d.i ≤ d.limit ∧ d.limit ≤ 2147483646
  | _ => True

/-- The initial abstract state: the entry at pc 2422. -/
@[expose] def init : D := {}

/-! ## The concrete-state predicate -/

/-- The registers of `keepRegs` hold the dispatch's register file `R`. -/
@[expose] def Keep (R : Nat → Option Value) (t : TState) : Prop :=
  ∀ r ∈ keepRegs, t.regs r = R r

/-! ### MMA operand words -/

/-- A 64-bit shared-memory descriptor of a Q or K operand with start address field `lo`: the high
word `1073758272` (`2^32 · 1073758272 = 4611756662049472512`) over `lo`. (The constant comes first:
`lo + c` against a computed `x + c'` is an offset problem the kernel solves by unary recursion.) -/
@[expose] def desc (lo : Nat) : Value := b64 (4611756662049472512 + lo)

/-- A 64-bit descriptor of a V operand: the same high word with bit 26 of the low word set (the
leading-dimension byte offset field). -/
@[expose] def vdesc (lo : Nat) : Value := b64 (4611756662116581376 + lo)

/-- The start address field of the Q tile's descriptor: `(sharedBase + 196608) >> 4`. -/
@[expose] def qLo (L : Launch) : Nat := (L.sharedBase + 196608) / 16

/-- The start address field of the K tile of ring slot `s`. -/
@[expose] def kLo (L : Launch) (s : Nat) : Nat := (L.sharedBase + 32768 * s) / 16

/-- The start address field of the V tile of ring slot `s`. -/
@[expose] def vLo (L : Launch) (s : Nat) : Nat := (L.sharedBase + 98304 + 32768 * s) / 16

/-- The QK instruction descriptor. -/
abbrev qkIdesc : Nat := 69207184
/-- The PV instruction descriptor. -/
abbrev pvIdesc : Nat := 69272720

/-- A TMEM column word: whenever the TMEM base word `x` is a `b32 a`, the register read `y` is
`b32` of `a + c` (32-bit). The role does not know the base word; its consumers do. -/
@[expose] def TmemReg (x y : Option Value) (c : Nat) : Prop :=
  ∀ a, x = some (b32 a) → y = some (b32 ((a + c) % 2 ^ 32))

/-- The eight Q descriptors, set once before the loop. -/
@[expose] def QRegs (L : Launch) (t : TState) : Prop :=
  t.regs 2027 = some (desc (qLo L)) ∧ t.regs 2029 = some (desc (qLo L + 2)) ∧
  t.regs 2031 = some (desc (qLo L + 4)) ∧ t.regs 2033 = some (desc (qLo L + 6)) ∧
  t.regs 2035 = some (desc (qLo L + 512)) ∧ t.regs 2037 = some (desc (qLo L + 514)) ∧
  t.regs 2039 = some (desc (qLo L + 516)) ∧ t.regs 2041 = some (desc (qLo L + 518))

/-- The loop registers at iteration `d.i`: the loaded count, the bound, the counter, the five
cursors, the Q descriptors and the O accumulator column (`%r564`, TMEM base + 256). -/
@[expose] def LoopRegs (L : Launch) (d : D) (t : TState) : Prop :=
  (wordBits d.word).isSome = true ∧
  t.regs regNum = some d.word ∧
  t.regs regNumP1 = some (b32 (d.limit + 1)) ∧
  t.regs regIter = some (b32 d.i) ∧
  t.regs regKvCur = some (b32 ((L.sharedBase + 213216 + 8 * d.i) % 2 ^ 32)) ∧
  t.regs regPvCur = some (b32 ((L.sharedBase + 213240 + 8 * d.i) % 2 ^ 32)) ∧
  t.regs regKCur = some (b32 ((L.sharedBase + 32768 * d.i) % 2 ^ 32)) ∧
  t.regs regVCur = some (b32 ((L.sharedBase + 65536 + 32768 * d.i) % 2 ^ 32)) ∧
  t.regs regPrev = some (b32 ((d.i + 4294967295) % 2 ^ 32)) ∧
  QRegs L t ∧ TmemReg (t.regs regTmem) (t.regs 564) 256

/-- The `kv_ready` wait registers of iteration `i`: ring round, barrier and parity. -/
@[expose] def KvRegs (L : Launch) (i : Nat) (t : TState) : Prop :=
  t.regs regRing = some (b32 (i / 3)) ∧
  t.regs regKvBar = some (b32 (L.sharedBase + 213216 + 8 * (i % 3))) ∧
  t.regs regKvPar = some (b32 (i / 3 % 2))

/-- The `p_ready` wait registers of iteration `i` (the PV half of block `i - 1`). -/
@[expose] def PRegs (L : Launch) (i : Nat) (t : TState) : Prop :=
  t.regs regPvPar = some (b32 ((i - 1) % 2)) ∧
  t.regs regSmemPv = some (b32 L.sharedBase) ∧
  t.regs regPBar = some (b32 (L.sharedBase + 213296 + 8 * ((i - 1) % 2))) ∧
  t.regs regPPar = some (b32 ((i - 1) / 2 % 2))

/-- Site-specific registers. -/
@[expose] def SiteRegs (L : Launch) (d : D) (t : TState) : Prop :=
  match d.site with
  | .setMaxReg | .ldNum => True
  | .bar0 => t.regs regNum = some d.word
  | .qkBar | .kvWait | .qkShfl => LoopRegs L d t ∧ KvRegs L d.i t
  | .qkBar2 =>
    LoopRegs L d t ∧ t.regs regRing = some (b32 (d.i / 3)) ∧
    t.regs regQkSkip = some (.pred false)
  | .qkSkip => LoopRegs L d t ∧ t.regs regQkSkip = some (.pred true)
  | .qkElect =>
    LoopRegs L d t ∧ t.regs regKBase = some (b32 (L.sharedBase + 32768 * (d.i % 3))) ∧
    t.regs regSReady = some (b32 (L.sharedBase + 213280 + 8 * (d.i % 2))) ∧
    TmemReg (t.regs regTmem) (t.regs 547) (128 * (d.i % 2))
  | .qk j =>
    LoopRegs L d t ∧ (j.val + 1 < 8 → t.regs regKDesc =
      some (b64 ((L.sharedBase + 32768 * (d.i % 3)) / 16))) ∧
    t.regs regSReady = some (b32 (L.sharedBase + 213280 + 8 * (d.i % 2))) ∧
    t.regs regQkElect = some (.pred true) ∧
    TmemReg (t.regs regTmem) (t.regs 547) (128 * (d.i % 2)) ∧
    t.regs 548 = some (b32 qkIdesc) ∧
    t.regs (2028 + 2 * j.val) =
      some (desc (kLo L (d.i % 3) + (2 * (j.val % 4) + 1024 * (j.val / 4)))) ∧
    (if j.val = 0 then t.regs 9 = some (.pred false) else t.regs 11 = some (.pred true))
  | .qkCommit =>
    LoopRegs L d t ∧ t.regs regSReady = some (b32 (L.sharedBase + 213280 + 8 * (d.i % 2))) ∧
    t.regs regQkElect = some (.pred true)
  | .pvBar | .pWait | .pvShfl => LoopRegs L d t ∧ PRegs L d.i t
  | .pvBar2 =>
    LoopRegs L d t ∧ t.regs regPvPar = some (b32 ((d.i - 1) % 2)) ∧
    t.regs regSmemPv = some (b32 L.sharedBase) ∧ t.regs regPvSkip = some (.pred false)
  | .pvSkip => LoopRegs L d t ∧ t.regs regPvSkip = some (.pred true)
  | .pvElect =>
    LoopRegs L d t ∧ t.regs regSmemPv = some (b32 L.sharedBase) ∧
    t.regs regVBase = some (b32 (L.sharedBase + 98304 + 32768 * ((d.i - 1) % 3))) ∧
    t.regs regKvEmpty = some (b32 (L.sharedBase + 213248 + 8 * ((d.i - 1) % 3))) ∧
    TmemReg (t.regs regTmem) (t.regs 565) (128 * ((d.i - 1) % 2)) ∧
    t.regs regPvAcc = some (.pred (decide (d.i ≠ 1)))
  | .pv j =>
    LoopRegs L d t ∧ t.regs regSmemPv = some (b32 L.sharedBase) ∧
    (j.val + 1 < 8 → t.regs regVDesc =
      some (b64 ((L.sharedBase + 98304 + 32768 * ((d.i - 1) % 3)) / 16))) ∧
    t.regs regKvEmpty = some (b32 (L.sharedBase + 213248 + 8 * ((d.i - 1) % 3))) ∧
    t.regs regPvElect = some (.pred true) ∧
    TmemReg (t.regs regTmem) (t.regs 565) (128 * ((d.i - 1) % 2)) ∧
    t.regs 566 = some (b32 pvIdesc) ∧
    t.regs (2044 + j.val) = some (vdesc (vLo L ((d.i - 1) % 3) + 128 * j.val)) ∧
    (if j.val = 0 then t.regs regPvAcc = some (.pred (decide (d.i ≠ 1)))
      else t.regs 16 = some (.pred true))
  | .pvCommit1 =>
    LoopRegs L d t ∧ t.regs regSmemPv = some (b32 L.sharedBase) ∧
    t.regs regKvEmpty = some (b32 (L.sharedBase + 213248 + 8 * ((d.i - 1) % 3))) ∧
    t.regs regPvElect = some (.pred true)
  | .pvCommit2 =>
    LoopRegs L d t ∧ t.regs regODone = some (b32 (L.sharedBase + 213312)) ∧
    t.regs regPvElect = some (.pred true)
  | .finBar | .finElect => True
  | .finCommit =>
    t.regs regOFinal = some (b32 (L.sharedBase + 213328)) ∧ t.regs regFinElect = some (.pred true)
  | .bar1 | .setMaxRegInc | .dispatch => True

/-- **The concrete state of an MMA thread at `d`**: at the site's pc, with no sub-step, accumulator
or fault, the dispatch's registers `R` kept, the shared base in `regSmem` and the site registers. -/
@[expose] def AtD (L : Launch) (R : Nat → Option Value) (d : D) (t : TState) : Prop :=
  t.pc = Site.pc d.site ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Keep R t ∧
  t.regs regSmem = some (b32 L.sharedBase) ∧ SiteRegs L d t

theorem atD_pc {L : Launch} {R : Nat → Option Value} {d : D} {t : TState} (h : AtD L R d t) :
    t.pc = Site.pc d.site := h.1

theorem atD_sub {L : Launch} {R : Nat → Option Value} {d : D} {t : TState} (h : AtD L R d t) :
    t.sub = 0 := h.2.1

theorem atD_acc {L : Launch} {R : Nat → Option Value} {d : D} {t : TState} (h : AtD L R d t) :
    t.acc = [] := h.2.2.1

theorem atD_fault {L : Launch} {R : Nat → Option Value} {d : D} {t : TState} (h : AtD L R d t) :
    t.fault = none := h.2.2.2.1

theorem atD_keep {L : Launch} {R : Nat → Option Value} {d : D} {t : TState} (h : AtD L R d t) :
    Keep R t := h.2.2.2.2.1

theorem atD_smem {L : Launch} {R : Nat → Option Value} {d : D} {t : TState} (h : AtD L R d t) :
    t.regs regSmem = some (b32 L.sharedBase) := h.2.2.2.2.2.1

/-! ## The anchors' register numbers -/

theorem anchors :
    regSmem = 534 ∧ regTmem = 463 ∧ regWarpWord = 464 ∧ regNum = 471 ∧ regNumP1 = 472 ∧
    regIter = 1911 ∧ regKvCur = 1910 ∧ regPvCur = 1908 ∧ regVCur = 1906 ∧ regPrev = 1907 ∧
    regKCur = 1909 ∧ regRing = 473 ∧ regKvBar = 474 ∧ regKvPar = 545 ∧ regQkSkip = 8 ∧
    regKBase = 475 ∧ regSReady = 549 ∧ regQkElect = 10 ∧ regKDesc = 2043 ∧ regPvPar = 477 ∧
    regSmemPv = 561 ∧ regPBar = 557 ∧ regPPar = 558 ∧ regPvSkip = 13 ∧ regKvEmpty = 567 ∧
    regVBase = 476 ∧ regPvAcc = 14 ∧ regPvElect = 15 ∧ regVDesc = 2052 ∧ regODone = 568 ∧
    regFinElect = 18 ∧ regOFinal = 572 := by
  decide +kernel

/-! ### The machine -/

/-- **The MMA role as a deferred V5 site machine**, for the dispatch's register file `R` at the
role entry: the states, successors and invariant of `Ref/Mma.lean`, the concrete states `AtD`. -/
@[expose, reducible] def machine (R : Nat → Option Value) (L : Launch) (g : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g where
  D := D
  init := init
  pc d := Site.pc d.site
  AtD := AtD L R
  atD_pc h := h.1
  atD_fault h := h.2.2.2.1
  guardOk d gd := ∀ t, AtD L R d t → guardHolds t gd = .ok true
  guardOk_sound h hg := hg _ h
  inv := Inv
  next := next L g

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Mma

end
end

/-! ## Ref.MmaV5Exec -/

section

public section

/-! # The MMA role's local and event steps (`Ref/MmaV5Exec.lean`)

Infrastructure of the V5 machine of the MMA role (`Ref/MmaV5.lean`):
* the anchors' register numbers (`regSmem_eq`, ...) and `keepRegs_eq`;
* `local_core`: at a pc of the role, `Assumptions.all` runs the role's integer, move, conversion
  and branch instructions by Core's rule;
* exact Core results (`ex_*`): `execLocal` of one integer, move or conversion form of the role on
  registers holding `b32` / `b64` numbers (or the loaded word, through `wordBits`) as
  `next (setReg t d v)` with `v` a `b32` / `b64` of an explicit natural number or a predicate of
  an explicit proposition; `ex_add_any`: an `add.s32` of unknown operands fails or writes;
* the continuations of the role's event templates (`fires_mma`, `fires_commit`,
  `fires_warpBar`, `fires_elect`, `fires_shfl`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Mma
open PTX PTX.V5.Core

noncomputable section

variable {L : Launch} {g : Nat} {t : TState}

/-! ## Anchor numerals -/

theorem regSmem_eq : regSmem = 534 := anchors.1
theorem regTmem_eq : regTmem = 463 := anchors.2.1
theorem regWarpWord_eq : regWarpWord = 464 := anchors.2.2.1
theorem regNum_eq : regNum = 471 := anchors.2.2.2.1
theorem regNumP1_eq : regNumP1 = 472 := anchors.2.2.2.2.1
theorem regIter_eq : regIter = 1911 := anchors.2.2.2.2.2.1
theorem regKvCur_eq : regKvCur = 1910 := anchors.2.2.2.2.2.2.1
theorem regPvCur_eq : regPvCur = 1908 := anchors.2.2.2.2.2.2.2.1
theorem regVCur_eq : regVCur = 1906 := anchors.2.2.2.2.2.2.2.2.1
theorem regPrev_eq : regPrev = 1907 := anchors.2.2.2.2.2.2.2.2.2.1
theorem regKCur_eq : regKCur = 1909 := anchors.2.2.2.2.2.2.2.2.2.2.1
theorem regRing_eq : regRing = 473 := anchors.2.2.2.2.2.2.2.2.2.2.2.1
theorem regKvBar_eq : regKvBar = 474 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regKvPar_eq : regKvPar = 545 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regQkSkip_eq : regQkSkip = 8 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regKBase_eq : regKBase = 475 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regSReady_eq : regSReady = 549 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regQkElect_eq : regQkElect = 10 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regKDesc_eq : regKDesc = 2043 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regPvPar_eq : regPvPar = 477 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regSmemPv_eq : regSmemPv = 561 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regPBar_eq : regPBar = 557 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regPPar_eq : regPPar = 558 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regPvSkip_eq : regPvSkip = 13 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regKvEmpty_eq : regKvEmpty = 567 :=
  anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regVBase_eq : regVBase = 476 :=
  anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regPvAcc_eq : regPvAcc = 14 :=
  anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regPvElect_eq : regPvElect = 15 :=
  anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regVDesc_eq : regVDesc = 2052 :=
  anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regODone_eq : regODone = 568 :=
  anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regFinElect_eq : regFinElect = 18 :=
  anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regOFinal_eq : regOFinal = 572 :=
  anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem keepRegs_eq :
    keepRegs = [3, 462, 463, 464, 465, 466, 528, 529, 530, 531, 532, 534, 1949, 2020] := by
  simp only [keepRegs, regTmem_eq, regWarpWord_eq, regSmem_eq]

/-! ## `Assumptions.all` on the role's local code -/

/-- The instruction indices of the role (and its neighbours). -/
abbrev InRole (pc : Nat) : Prop := 2400 ≤ pc ∧ pc < 2560

/-- No assumption takes a segment in the role: the software `exp2` instances end at pc 2088. -/
theorem segFree {L : Launch} {g : Nat} {t : TState} (hpc : InRole t.pc) :
    PTX.V5.Core.SegFreeAt Assumptions.all L g t := by
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (simp only [Assumptions.swExp2]
       rw [ite_eq_right_iff.mpr (fun h => absurd h ?_)]
       rintro ⟨h, -⟩
       simp only [Assumptions.emuSites, List.contains_iff_mem, List.mem_map,
         List.mem_range] at h
       obtain ⟨i, hi, he⟩ := h
       omega)

/-- **Core reading of the role's local instructions**: at a pc of the role, an instruction that
is neither an ideal floating form, nor an approximate form, nor a `bf16` conversion runs by
Core's rule under `Assumptions.all`. -/
theorem local_core {L : Launch} {g : Nat} {t : TState} {op : Op} (hpc : InRole t.pc)
    (hf : Assumption.FloatForm.ofOp op = none) (ha : Assumption.ApproxForm.ofOp op = none)
    (hb : Assumptions.bf16Exact.localRule L g t op = none) :
    execLocalA Assumptions.all L g t op = execLocal L g t op := by
  refine PTX.V5.Cert.execLocalA_of_noSeg_noRule (segFree hpc) ?_
  intro a hm
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PTX.V5.Cert.idealReal_localRule_of_none hf
  · exact PTX.V5.Cert.approxExact_localRule_of_none ha
  · rfl
  · simp only [Assumptions.lg2Exact]
    rw [ite_eq_right_iff.mpr (fun h => absurd h ?_)]
    intro h
    simp [Assumptions.lg2Sites] at h
    omega
  · simp only [Assumptions.divFullExact]
    rw [ite_eq_right_iff.mpr (fun h => absurd h ?_)]
    intro h
    simp [Assumptions.divFullSites] at h
    omega
  · simp only [Assumptions.negExact]
    rw [ite_eq_right_iff.mpr (fun h => absurd h ?_)]
    intro h
    simp [Assumptions.negSites] at h
    omega
  · exact hb
  · rfl
  · rfl
  · rfl
  · rfl

/-! ## Bit fields -/

theorem bitsFrom_add_aux (f : Nat → Bool) (l : List Nat) (a : Nat) :
    l.foldr (fun j acc => if f j then acc + 2 ^ j else acc) a =
      a + l.foldr (fun j acc => if f j then acc + 2 ^ j else acc) 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons]
    rw [ih]
    split <;> omega

theorem bitsFrom_succ (w : Nat) (f : Nat → Bool) :
    bitsFrom (w + 1) f = bitsFrom w f + (if f w then 2 ^ w else 0) := by
  unfold bitsFrom
  rw [List.range_succ, List.foldr_append]
  simp only [List.foldr_cons, List.foldr_nil]
  rw [bitsFrom_add_aux]
  split <;> omega

theorem bitsFrom_lt (w : Nat) (f : Nat → Bool) : bitsFrom w f < 2 ^ w := by
  induction w with
  | zero => simp [bitsFrom]
  | succ w ih =>
    rw [bitsFrom_succ, Nat.pow_succ]
    split <;> omega

theorem bitsFrom_testBit (w : Nat) (f : Nat → Bool) (j : Nat) :
    (bitsFrom w f).testBit j = (decide (j < w) && f j) := by
  induction w with
  | zero => simp [bitsFrom]
  | succ w ih =>
    rw [bitsFrom_succ]
    have hlt := bitsFrom_lt w f
    by_cases hf : f w
    · simp only [hf, ↓reduceIte]
      rw [Nat.add_comm]
      rcases Nat.lt_trichotomy j w with hj | hj | hj
      · rw [Nat.testBit_two_pow_add_gt hj, ih]
        simp [hj, show j < w + 1 by omega]
      · subst hj
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        simp [hf]
      · have h2 : 2 ^ w + bitsFrom w f < 2 ^ j := by
          have : 2 ^ (w + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.pow_succ] at this
          omega
        rw [Nat.testBit_lt_two_pow h2]
        simp [show ¬ j < w + 1 by omega]
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [ih]
      rcases Nat.lt_trichotomy j w with hj | hj | hj
      · simp [hj, show j < w + 1 by omega]
      · subst hj; simp [hf]
      · simp [show ¬ j < w by omega, show ¬ j < w + 1 by omega]

/-- `bfe.u32 d, a, pos, len`: the `len` bits of the operand from bit `pos`, when they are
within the 32 bits. -/
theorem bfe_u32 (x pos len : Nat) (h : pos + len ≤ 32) :
    bfeBits .u 32 x pos len = x % 2 ^ 32 / 2 ^ pos % 2 ^ len := by
  apply Nat.eq_of_testBit_eq
  intro j
  unfold bfeBits
  simp only [bitsFrom_testBit]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  rw [Nat.add_comm j pos]
  by_cases h1 : j < len
  · have h4 : j < 32 := by omega
    have h5 : pos + j ≤ 31 := by omega
    have h6 : pos + j < 32 := by omega
    simp [h1, h4, h5, h6]
  · simp [h1]

theorem trunc_imm_pos (n : Nat) :
    truncBits 32 (BitVec.ofInt 64 (Int.ofNat n)) = BitVec.ofNat 64 (n % 4294967296) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, Int.ofNat_eq_natCast, BitVec.ofInt_natCast]
  omega

theorem trunc_imm_m1 : truncBits 32 (BitVec.ofInt 64 (-1)) = BitVec.ofNat 64 4294967295 := by
  apply BitVec.eq_of_toNat_eq
  simp [truncBits]

theorem trunc_imm_m24 : truncBits 32 (BitVec.ofInt 64 (-24)) = BitVec.ofNat 64 4294967272 := by
  apply BitVec.eq_of_toNat_eq
  simp [truncBits]

theorem trunc_imm_third :
    truncBits 32 (BitVec.ofInt 64 (-1431655765)) = BitVec.ofNat 64 2863311531 := by
  apply BitVec.eq_of_toNat_eq
  simp [truncBits]

theorem trunc32_ofNat' (n : Nat) :
    truncBits 32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 (n % 4294967296) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  omega

local macro "ex_open" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | rw [execLocal_int (by rfl)]
      | rw [execLocal_move (by rfl)]
      | rw [execLocal_cvt (by rfl)]
    simp only [execInt, execMove, execCvt, readValue, readBits, readReg, readPred, b32, b64,
      bind, Except.bind, pure, Except.pure, DType.width, DType.kind?, Option.getD, Value.bytes,
      beq_iff_eq, Option.some.injEq, reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff,
      Bool.false_eq_true, ite_true, ite_false, ge_iff_le, Nat.reduceLeDiff,
      trunc_imm_m1, trunc_imm_m24, trunc_imm_third, BitVec.ofInt_ofNat, trunc32_ofNat',
      BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, trunc_imm_pos, $ts,*]))

local macro "bv_close" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| first | done | (
    refine congrArg (fun x => (Except.ok (PTX.next (setReg _ _ (Value.bits _ x))) : Exec TState)) ?_
    apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      BitVec.toNat_or, Int.ofNat_eq_natCast, BitVec.ofInt_natCast, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.reducePow, Nat.reduceMod,
      Nat.reduceMul, $ts,*]
    simp (disch := omega) only [Nat.mod_eq_of_lt, Nat.mod_mod_of_dvd]
    try omega))

local macro "pred_close" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| first | done | (
    refine congrArg (fun b => (Except.ok (PTX.next (setReg _ _ (Value.pred b))) : Exec TState)) ?_
    simp only [compare, BitVec.toNat_ofNat, Nat.reducePow, BitVec.ofInt_natCast, trunc32_ofNat',
      Int.ofNat_eq_natCast, Bool.not_eq_eq_eq_not, Bool.not_not, decide_not, ne_eq,
      decide_eq_decide, $ts,*]
    constructor <;> intro <;> omega))

/-! ## `b32` arithmetic -/

theorem ex_add_ri {d r a k : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t (.int ⟨.add, .int .s 32, false, [some d], [.reg r, .imm (Int.ofNat k)]⟩) =
      .ok (PTX.next (setReg t d (b32 ((a + k) % 4294967296)))) := by
  ex_open [h]
  bv_close []

theorem ex_add_rm1 {d r a : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t (.int ⟨.add, .int .s 32, false, [some d], [.reg r, .imm (-1)]⟩) =
      .ok (PTX.next (setReg t d (b32 ((a + 4294967295) % 4294967296)))) := by
  ex_open [h]
  refine congrArg (fun x => (Except.ok (PTX.next (setReg _ _ (Value.bits _ x))) : Exec TState)) ?_
  apply BitVec.eq_of_toNat_eq
  rw [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem ex_add_rr {d r s a b : Nat} (h : t.regs r = some (b32 a)) (h' : t.regs s = some (b32 b)) :
    execLocal L g t (.int ⟨.add, .int .s 32, false, [some d], [.reg r, .reg s]⟩) =
      .ok (PTX.next (setReg t d (b32 ((a + b) % 4294967296)))) := by
  ex_open [h, h']
  bv_close []

theorem ex_sub_rr {d r s a b : Nat} (h : t.regs r = some (b32 a)) (h' : t.regs s = some (b32 b)) :
    execLocal L g t (.int ⟨.sub, .int .s 32, false, [some d], [.reg r, .reg s]⟩) =
      .ok (PTX.next (setReg t d
        (b32 ((a % 4294967296 + 4294967296 - b % 4294967296) % 4294967296)))) := by
  ex_open [h, h']
  bv_close []

theorem ex_mul_lo_98304 {d r a : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t (.int ⟨.mul .lo, .int .s 32, false, [some d], [.reg r, .imm 98304]⟩) =
      .ok (PTX.next (setReg t d (b32 (a % 4294967296 * 98304 % 4294967296)))) := by
  ex_open [h]
  bv_close []

theorem ex_mul_lo_24 {d r a : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t (.int ⟨.mul .lo, .int .s 32, false, [some d], [.reg r, .imm 24]⟩) =
      .ok (PTX.next (setReg t d (b32 (a % 4294967296 * 24 % 4294967296)))) := by
  ex_open [h]
  bv_close []

theorem ex_mul_hi_third {d r a : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t
      (.int ⟨.mul .hi, .int .u 32, false, [some d], [.reg r, .imm (-1431655765)]⟩) =
      .ok (PTX.next (setReg t d (b32 (a % 4294967296 * 2863311531 / 4294967296)))) := by
  ex_open [h]
  rw [show ∀ x : Nat, ((x : Int) * ((2863311531 : Nat) : Int) / 2 ^ 32) =
      ((x * 2863311531 / 2 ^ 32 : Nat) : Int) from fun x => by push_cast; rfl,
    BitVec.ofInt_natCast]
  bv_close []

theorem ex_shr_r1 {d r a : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t (.int ⟨.shr, .int .u 32, false, [some d], [.reg r, .imm 1]⟩) =
      .ok (PTX.next (setReg t d (b32 (a % 4294967296 / 2)))) := by
  ex_open [h]
  bv_close []

theorem ex_mad_m24 {d r s a c : Nat} (h : t.regs r = some (b32 a)) (h' : t.regs s = some (b32 c)) :
    execLocal L g t
      (.int ⟨.mad .lo, .int .s 32, false, [some d], [.reg r, .imm (-24), .reg s]⟩) =
      .ok (PTX.next (setReg t d
        (b32 ((a % 4294967296 * 4294967272 + c % 4294967296) % 4294967296)))) := by
  ex_open [h, h']
  refine congrArg (fun x => (Except.ok (PTX.next (setReg _ _ (Value.bits _ x))) : Exec TState)) ?_
  apply BitVec.eq_of_toNat_eq
  rw [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  simp (disch := omega) only [Nat.mod_eq_of_lt]

theorem ex_and_r1 {d r a : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t (.int ⟨.and, .int .b 32, false, [some d], [.reg r, .imm 1]⟩) =
      .ok (PTX.next (setReg t d (b32 (a % 2)))) := by
  ex_open [h]
  bv_close []

theorem ex_shl_r3 {d r a : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t (.int ⟨.shl, .int .b 32, false, [some d], [.reg r, .imm 3]⟩) =
      .ok (PTX.next (setReg t d (b32 (a % 4294967296 * 8 % 4294967296)))) := by
  ex_open [h]
  bv_close []

theorem ex_shl_r7 {d r a : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t (.int ⟨.shl, .int .b 32, false, [some d], [.reg r, .imm 7]⟩) =
      .ok (PTX.next (setReg t d (b32 (a % 4294967296 * 128 % 4294967296)))) := by
  ex_open [h]
  bv_close []

theorem ex_setp_ne_rr {p r s a b : Nat} (h : t.regs r = some (b32 a))
    (h' : t.regs s = some (b32 b)) :
    execLocal L g t (.int ⟨.setp .ne none, .int .b 32, false, [some p], [.reg r, .reg s]⟩) =
      .ok (PTX.next (setReg t p (.pred (decide (a % 4294967296 ≠ b % 4294967296))))) := by
  ex_open [h, h']
  pred_close []

theorem ex_setp_eq_ri {p r a k : Nat} (h : t.regs r = some (b32 a)) (hk : k < 4294967296) :
    execLocal L g t
      (.int ⟨.setp .eq none, .int .b 32, false, [some p], [.reg r, .imm (Int.ofNat k)]⟩) =
      .ok (PTX.next (setReg t p (.pred (decide (a % 4294967296 = k))))) := by
  ex_open [h]
  pred_close []

theorem ex_setp_ne_ri {p r a k : Nat} (h : t.regs r = some (b32 a)) (hk : k < 4294967296) :
    execLocal L g t
      (.int ⟨.setp .ne none, .int .b 32, false, [some p], [.reg r, .imm (Int.ofNat k)]⟩) =
      .ok (PTX.next (setReg t p (.pred (decide (a % 4294967296 ≠ k))))) := by
  ex_open [h]
  pred_close []

theorem ex_mov_imm {d k : Nat} (hk : k < 4294967296) :
    execLocal L g t (.move ⟨.scalar, .int .b 32, [some d], [.imm (Int.ofNat k)]⟩) =
      .ok (PTX.next (setReg t d (b32 k))) := by
  ex_open []
  bv_close []

theorem ex_mov_m1 {d : Nat} :
    execLocal L g t (.move ⟨.scalar, .int .b 32, [some d], [.imm (-1)]⟩) =
      .ok (PTX.next (setReg t d (b32 4294967295))) := by
  ex_open []

theorem ex_mov_reg {d r : Nat} {a : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t (.move ⟨.scalar, .int .b 32, [some d], [.reg r]⟩) =
      .ok (PTX.next (setReg t d (b32 a))) := by
  ex_open [h]

theorem ex_mov_pred {d : Nat} {k : Int} :
    execLocal L g t (.move ⟨.scalar, .pred, [some d], [.imm k]⟩) =
      .ok (PTX.next (setReg t d (.pred (k ≠ 0)))) := by
  ex_open []

theorem ex_mov_smem {d off : Nat} :
    execLocal L g t (.move ⟨.scalar, .int .b 32, [some d], [.sharedSym off]⟩) =
      .ok (PTX.next (setReg t d (b32 ((L.sharedBase + off) % 4294967296)))) := by
  ex_open []

theorem ex_cvt_u64 {d r a : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t (.cvt { dst := .int .u 64, src := .int .u 32, d := d, srcs := [.reg r] }) =
      .ok (PTX.next (setReg t d (b64 (a % 4294967296)))) := by
  ex_open [h]
  bv_close []

theorem ex_or64 {d r a k : Nat} (h : t.regs r = some (b64 a)) :
    execLocal L g t (.int ⟨.or, .int .b 64, false, [some d], [.reg r, .imm (Int.ofNat k)]⟩) =
      .ok (PTX.next (setReg t d
        (b64 (a % 18446744073709551616 ||| k % 18446744073709551616)))) := by
  ex_open [h]
  refine congrArg (fun x => (Except.ok (PTX.next (setReg _ _ (Value.bits _ x))) : Exec TState)) ?_
  apply BitVec.eq_of_toNat_eq
  have hlt := Nat.or_lt_two_pow (n := 64) (Nat.mod_lt a (by decide)) (Nat.mod_lt k (by decide))
  simp only [Nat.reducePow] at hlt
  simp [truncBits, BitVec.toNat_or, BitVec.ofInt_natCast]

/-- An `or.b64` of a word below `2^26` with an immediate whose low 26 bits are zero: the sum. -/
theorem ex_or64_lo {d r a k : Nat} (h : t.regs r = some (b64 a)) (ha : a < 67108864)
    (hk : k % 67108864 = 0) (hk' : k < 18446744073709551616) :
    execLocal L g t (.int ⟨.or, .int .b 64, false, [some d], [.reg r, .imm (Int.ofNat k)]⟩) =
      .ok (PTX.next (setReg t d (b64 (a + k)))) := by
  rw [ex_or64 h, Nat.mod_eq_of_lt (show a < 18446744073709551616 by omega), Nat.mod_eq_of_lt hk']
  obtain ⟨q, rfl⟩ : ∃ q, k = 2 ^ 26 * q := ⟨k / 2 ^ 26, by omega⟩
  rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (show a < 2 ^ 26 by omega), Nat.add_comm]

theorem ex_add64 {d r a k : Nat} (h : t.regs r = some (b64 a)) :
    execLocal L g t (.int ⟨.add, .int .s 64, false, [some d], [.reg r, .imm (Int.ofNat k)]⟩) =
      .ok (PTX.next (setReg t d (b64 (a + k)))) := by
  ex_open [h]
  bv_close []

theorem ex_bfe {d r a pos len : Nat} (h : t.regs r = some (b32 a)) (hpl : pos + len ≤ 32) :
    execLocal L g t (.int ⟨.bfe, .int .u 32, false, [some d],
      [.reg r, .imm (Int.ofNat pos), .imm (Int.ofNat len)]⟩) =
      .ok (PTX.next (setReg t d (b32 (a % 4294967296 / 2 ^ pos % 2 ^ len)))) := by
  ex_open [h, intResult, DType.intLanes?]
  have h1 : a % 4294967296 % 18446744073709551616 = a % 4294967296 := Nat.mod_eq_of_lt (by omega)
  have h2 : pos % 4294967296 % 18446744073709551616 % 256 = pos := by omega
  have h3 : len % 4294967296 % 18446744073709551616 % 256 = len := by omega
  rw [h1, h2, h3, bfe_u32 _ _ _ hpl, Nat.mod_mod_of_dvd _ (by decide)]
  rfl

/-! ## The loaded word -/

theorem readBits_word {w r : Nat} {v : Value} {x : BitVec 64} (hr : t.regs r = some v)
    (hv : wordBits v = some x) : readBits L g t w (.reg r) = .ok (truncBits w x) := by
  cases v with
  | bits w' y =>
    simp only [wordBits, Option.some.injEq] at hv
    subst hv
    simp [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
  | ptr => simp [wordBits] at hv
  | policy => simp [wordBits, Value.bitPattern] at hv
  | _ =>
    simp only [wordBits] at hv
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hv
    simp only [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
    rw [hn]

theorem readBits_word_none {w r : Nat} {v : Value} (hr : t.regs r = some v)
    (hv : wordBits v = none) : ∃ f, readBits L g t w (.reg r) = .error f := by
  cases v with
  | bits => simp [wordBits] at hv
  | ptr => exact ⟨_, by simp [readBits, readReg, hr, bind, Except.bind]; rfl⟩
  | policy => exact ⟨_, by simp [readBits, readReg, hr, bind, Except.bind]; rfl⟩
  | _ =>
    simp only [wordBits, Option.map_eq_none_iff] at hv
    refine ⟨.typeMismatch, ?_⟩
    simp only [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
    rw [hv]
    rfl

theorem low_lt (v : Value) : low v < 4294967296 := by
  simp only [low, truncBits, BitVec.toNat_ofNat]
  omega

theorem trunc_low {v : Value} {x : BitVec 64} (hv : wordBits v = some x) :
    truncBits 32 x = BitVec.ofNat 64 (low v) := by
  apply BitVec.eq_of_toNat_eq
  simp only [low, hv, Option.getD_some, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm

theorem readBits_low {r : Nat} {v : Value} (hr : t.regs r = some v) (hv : (wordBits v).isSome) :
    readBits L g t 32 (.reg r) = .ok (BitVec.ofNat 64 (low v)) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hv
  rw [readBits_word hr hx, trunc_low hx]

theorem ex_setp_gt_word {p r : Nat} {v : Value} (hr : t.regs r = some v)
    (hv : (wordBits v).isSome) :
    execLocal L g t
      (.int ⟨.setp .gt none, .int .u 32, false, [some p], [.reg r, .imm 2147483646]⟩) =
      .ok (PTX.next (setReg t p (.pred (decide (2147483646 < low v))))) := by
  have hl := low_lt v
  rw [execLocal_int (by rfl)]
  simp only [execInt, DType.width]
  rw [readBits_low hr hv]
  simp only [readBits, bind, Except.bind, pure, Except.pure, DType.kind?, Option.getD,
    BitVec.ofInt_ofNat, trunc32_ofNat', Nat.reduceMod]
  pred_close []

theorem ex_setp_gt_word_err {p r : Nat} {v : Value} (hr : t.regs r = some v)
    (hv : wordBits v = none) : ∃ f,
    execLocal L g t
      (.int ⟨.setp .gt none, .int .u 32, false, [some p], [.reg r, .imm 2147483646]⟩) =
      .error f := by
  obtain ⟨f, hf⟩ := readBits_word_none (L := L) (g := g) (w := 32) hr hv
  refine ⟨f, ?_⟩
  rw [execLocal_int (by rfl)]
  simp only [execInt, hf, bind, Except.bind, DType.width]

theorem ex_add_word1 {d r : Nat} {v : Value} (hr : t.regs r = some v)
    (hv : (wordBits v).isSome) :
    execLocal L g t (.int ⟨.add, .int .s 32, false, [some d], [.reg r, .imm 1]⟩) =
      .ok (PTX.next (setReg t d (b32 ((low v + 1) % 4294967296)))) := by
  have hl := low_lt v
  have hb := readBits_low (L := L) (g := g) hr hv
  rw [execLocal_int (by rfl)]
  cases v
  case ptr => simp [wordBits] at hv
  all_goals
    simp only [execInt, readValue, readReg, hr, bind, Except.bind, pure, Except.pure,
      DType.width]
    rw [hb]
    simp only [readBits, pure, Except.pure, BitVec.ofInt_ofNat, trunc32_ofNat', Nat.reduceMod]
    bv_close []

theorem ex_setp_ge_word {p r s a : Nat} {v : Value} (hr : t.regs r = some (b32 a))
    (hs : t.regs s = some v) (hv : (wordBits v).isSome) (ha : a < 2147483648)
    (hl : low v < 2147483648) :
    execLocal L g t (.int ⟨.setp .ge none, .int .s 32, false, [some p], [.reg r, .reg s]⟩) =
      .ok (PTX.next (setReg t p (.pred (decide (low v ≤ a))))) := by
  rw [execLocal_int (by rfl)]
  simp only [execInt, DType.width]
  rw [readBits_low hs hv]
  simp only [readBits, readReg, hr, b32, bind, Except.bind, pure,
    Except.pure, DType.kind?, Option.getD, trunc32_ofNat']
  refine congrArg (fun b => (Except.ok (PTX.next (setReg _ _ (Value.pred b))) : Exec TState)) ?_
  simp only [compare, toSigned, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceSub]
  simp only [decide_eq_decide]
  split_ifs <;> omega

theorem ex_setp_ne7_word {p r : Nat} {v : Value} (hr : t.regs r = some v)
    (hv : (wordBits v).isSome) :
    execLocal L g t (.int ⟨.setp .ne none, .int .b 32, false, [some p], [.reg r, .imm 7]⟩) =
      .ok (PTX.next (setReg t p (.pred (decide (low v ≠ 7))))) := by
  have hl := low_lt v
  rw [execLocal_int (by rfl)]
  simp only [execInt, DType.width]
  rw [readBits_low hr hv]
  simp only [readBits, bind, Except.bind, pure, Except.pure, DType.kind?, Option.getD,
    BitVec.ofInt_ofNat, trunc32_ofNat', Nat.reduceMod]
  pred_close []

theorem ex_setp_ne7_word_err {p r : Nat} {v : Value} (hr : t.regs r = some v)
    (hv : wordBits v = none) : ∃ f,
    execLocal L g t (.int ⟨.setp .ne none, .int .b 32, false, [some p], [.reg r, .imm 7]⟩) =
      .error f := by
  obtain ⟨f, hf⟩ := readBits_word_none (L := L) (g := g) (w := 32) hr hv
  refine ⟨f, ?_⟩
  rw [execLocal_int (by rfl)]
  simp only [execInt, hf, bind, Except.bind, DType.width]



/-- An `add.s32` of any operands either fails or writes its destination. -/
theorem ex_add_any {d : Nat} {a b : Opnd} :
    (∃ f, execLocal L g t (.int ⟨.add, .int .s 32, false, [some d], [a, b]⟩) = .error f) ∨
    ∃ v, execLocal L g t (.int ⟨.add, .int .s 32, false, [some d], [a, b]⟩) =
      .ok (PTX.next (setReg t d v)) := by
  rw [execLocal_int (by rfl)]
  have hall : PTX.EventFrame.AllOk (fun s => ∃ v, s = PTX.next (setReg t d v))
      (execInt L g t ⟨.add, .int .s 32, false, [some d], [a, b]⟩) := by
    simp only [execInt]
    apply PTX.EventFrame.allOk_bind; intro va
    apply PTX.EventFrame.allOk_bind; intro vb
    split
    all_goals
      repeat' first
        | exact ⟨_, rfl⟩
        | (apply PTX.EventFrame.allOk_bind; intro _)
  cases hx : execInt L g t ⟨.add, .int .s 32, false, [some d], [a, b]⟩ with
  | error f => exact .inl ⟨f, rfl⟩
  | ok s =>
    rw [hx] at hall
    obtain ⟨v, rfl⟩ := hall
    exact .inr ⟨v, rfl⟩

/-! ## Continuations of the role's event templates -/

section Events
open PTX.EventFrame
variable {A : List Assumption} {pc : Nat} {e : Event} {u : TState}

/-- A firing `tcgen05.mma` continues at the next instruction. -/
theorem fires_mma {m : TcMmaInstr} (hf : Fires pc (eventTmpl A L g t (.tcMma m)) e (some u)) :
    u = PTX.next t := by
  have hm : CallbackFrame (· = PTX.next t) (eventTmpl A L g t (.tcMma m)) := by
    simp only [eventTmpl, tcTmpl, mmaTmpl]
    split
    · simp only [mmaSmemTmpl]
      apply ofExec_frame
      repeat' first
        | rfl
        | exact True.intro
        | (apply allOk_bind; intro _)
        | split
    · simp only [mmaTmemTmpl]
      apply ofExec_frame
      repeat' first
        | rfl
        | exact True.intro
        | (apply allOk_bind; intro _)
        | split
    · exact True.intro
  exact callbackFrame_fires (P := (· = PTX.next t)) hm hf

/-- A firing `tcgen05.commit` continues at the next instruction. -/
theorem fires_commit {grp : CtaGroup} {base : Nat} {off : Int} {mk : Option Opnd}
    (hf : Fires pc (eventTmpl A L g t (.tcCommit grp base off mk)) e (some u)) :
    u = PTX.next t := by
  have hm : CallbackFrame (· = PTX.next t) (eventTmpl A L g t (.tcCommit grp base off mk)) := by
    simp only [eventTmpl, tcCommitTmpl]
    apply ofExec_frame
    repeat' first
      | rfl
      | exact True.intro
      | (apply allOk_bind; intro _)
      | split
  exact callbackFrame_fires (P := (· = PTX.next t)) hm hf

/-- A firing warp barrier continues at the next instruction. -/
theorem fires_warpBar {mask : Opnd}
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.barWarp, none, [], [], some mask⟩)) e (some u)) :
    u = PTX.next t := by
  change Fires pc (warpBarTmpl L g t mask) e (some u) at hf
  unfold warpBarTmpl at hf
  split at hf
  · exact absurd hf.2 nofun
  · split_ifs at hf
    · obtain ⟨_, -, hu⟩ := hf
      exact Option.some.inj hu
    · exact absurd hf.2 nofun

/-- A firing `elect.sync` writes the leader and the election predicate. -/
theorem fires_elect {d p : Nat} {mask : Opnd}
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.elect, none, [some d, some p], [], some mask⟩))
      e (some u)) :
    ∃ m inst leader, e = ⟨pc, .elect m inst leader⟩ ∧
      u = PTX.next (setReg (setReg t d (.bits 32 (BitVec.ofNat 64 leader))) p
        (.pred (laneOf L g == leader))) := by
  change Fires pc (electTmpl L g t (some d) p mask) e (some u) at hf
  unfold electTmpl at hf
  split at hf
  · exact absurd hf.2 nofun
  · split_ifs at hf
    · obtain ⟨inst, leader, rfl, hu⟩ := hf
      exact ⟨_, inst, leader, rfl, Option.some.inj hu⟩
    · exact absurd hf.2 nofun

/-- A firing `shfl.sync.idx.b32` writes the received value. -/
theorem fires_shfl {d : Nat} {a b c mask : Opnd}
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.shfl .idx, some (.int .b 32), [some d],
      [a, b, c], some mask⟩)) e (some u)) :
    ∃ av bv cv recv ok, e = ⟨pc, .shfl .idx av bv cv recv ok⟩ ∧
      u = PTX.next (setReg t d recv) := by
  change Fires pc (shflTmpl L g t .idx d none a b c mask) e (some u) at hf
  unfold shflTmpl at hf
  split at hf
  · split_ifs at hf
    · obtain ⟨recv, ok, rfl, hu⟩ := hf
      exact ⟨_, _, _, recv, ok, rfl, Option.some.inj hu⟩
    all_goals exact absurd hf.2 nofun
  all_goals exact absurd hf.2 nofun

end Events

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Mma

end
end

/-! ## Ref.PrologueStrictV5Tab -/

section

public section

/-! # The register tags of the prologue by program counter (pure V5)

`tab pc` lists the registers the local instructions of the prologue read from `pc` on, with the
type tags (`V5.Cert.VTag`) they hold there: the launch words the startup hands over, the words
the prologue computes and loads, the predicates of its guards and the query halves. The table is
given by intervals of program counters (`ivs`). `okAt pc` checks one instruction against the
table: a local instruction reads typed operands (`absStepOp`, `absStepOpExt`, or the pack of two
two-byte halves `packStep`) and its typed result entails the next position's tags; a branch and
a skipped guarded event keep them. The local instructions at the `partialPc` positions (the
signed divisions and the parameter loads, whose success depends on values) are checked only for
the type of their result (`exactStep`). `ok_all`: every position from 27 to 573 checks. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict
open PTX PTX.V5.Cert PTX.EventFrame

/-- A tag of a register on positions `[lo, hi)`. -/
abbrev Ent := Nat × VTag × Nat × Nat

/-- A predicate. -/
@[expose] def p (r lo hi : Nat) : Ent := (r, .pred, lo, hi)
/-- A 16-bit word. -/
@[expose] def h (r lo hi : Nat) : Ent := (r, .bits 16, lo, hi)
/-- A 32-bit word. -/
@[expose] def w (r lo hi : Nat) : Ent := (r, .bits 32, lo, hi)
/-- A 64-bit word. -/
@[expose] def x (r lo hi : Nat) : Ent := (r, .bits 64, lo, hi)
/-- A two-byte datum (a query half). -/
@[expose] def q (r lo hi : Nat) : Ent := (r, .dat 2, lo, hi)

/-- The tagged registers of the prologue, by intervals of positions. -/
@[expose] def ivs : List Ent := [
  (x 2022 27 33), (x 2055 33 36), (w 611 38 39), (x 2021 27 40), (x 2058 32 40), (w 625 44 45),
  (w 626 45 46), (w 627 47 48), (w 482 43 49), (w 628 48 49), (w 629 49 50), (w 612 42 51),
  (w 631 52 53), (w 630 51 54), (w 632 53 54), (w 633 54 56), (w 635 57 58), (w 634 55 59),
  (w 637 59 60), (w 486 60 61), (w 640 65 66), (w 638 63 67), (w 639 64 71), (h 184 69 74),
  (h 183 68 76), (w 481 39 83), (p 38 70 84), (p 39 83 84), (w 644 79 85), (w 643 77 86),
  (w 642 75 87), (w 610 35 88), (w 641 73 88), (w 648 88 89), (w 647 87 90), (w 646 86 91),
  (w 526 27 92), (w 645 85 92), (x 2062 92 93), (x 2063 93 94), (x 2061 91 95), (x 2065 95 96),
  (x 2060 90 97), (x 2067 97 98), (x 2059 89 99), (x 2018 27 100), (x 2069 99 100),
  (h 186 72 102), (h 185 71 103), (h 190 102 103), (h 187 74 104), (h 192 104 105),
  (h 188 76 106), (h 194 106 107), (h 189 78 108), (h 182 67 109), (h 196 108 109),
  (h 197 109 110), (w 649 110 111), (h 195 107 112), (w 651 112 113), (h 193 105 114),
  (w 653 114 115), (h 191 103 116), (w 655 116 117), (w 650 111 118), (w 652 113 119),
  (w 654 115 120), (w 490 101 121), (w 656 117 121), (w 657 118 122), (w 658 119 123),
  (w 659 120 124), (w 660 121 125), (x 2064 94 126), (w 661 122 126), (x 2066 96 127),
  (w 662 123 127), (x 2068 98 128), (w 663 124 128), (x 2070 100 129), (w 664 125 129),
  (w 464 27 130), (p 41 131 132), (p 42 136 137), (p 43 140 141), (p 44 144 145), (p 45 148 149),
  (p 46 152 153), (p 47 156 157), (p 48 160 161), (p 49 164 165), (p 50 168 169), (p 51 172 173),
  (p 40 130 177), (p 52 176 177), (w 484 50 182), (w 636 58 182), (w 678 182 183),
  (w 679 183 184), (w 487 61 185), (w 680 184 185), (p 53 187 190), (w 528 27 191),
  (w 480 31 191), (x 2020 27 192), (w 691 191 192), (w 692 195 196), (w 530 27 199),
  (w 681 198 200), (w 531 27 201), (w 479 30 201), (w 488 62 205), (p 58 204 206),
  (w 693 203 207), (w 696 208 209), (w 695 207 210), (w 697 210 211), (p 60 214 215),
  (w 683 211 217), (x 2071 196 219), (w 687 221 222), (p 61 224 225), (p 62 229 230),
  (w 682 209 231), (p 63 233 234), (w 478 29 235), (w 711 235 236), (w 712 236 239),
  (w 713 239 240), (w 701 242 243), (p 68 246 247), (w 714 245 248), (w 717 249 250),
  (w 716 248 252), (w 719 252 253), (p 69 256 257), (w 703 253 259), (x 2073 240 261),
  (w 707 263 264), (p 70 266 267), (p 71 271 272), (w 718 250 273), (w 492 185 275),
  (p 72 275 276), (w 532 27 277), (w 1912 188 278), (w 733 277 278), (w 734 278 281),
  (x 1955 192 282), (w 735 281 282), (w 723 284 285), (p 77 288 289), (w 736 287 290),
  (w 739 291 292), (w 738 290 294), (w 495 201 295), (w 741 294 295), (p 78 298 299),
  (w 725 295 301), (x 2075 282 303), (w 529 27 306), (w 494 199 306), (w 729 305 306),
  (p 79 308 309), (p 59 205 314), (p 80 313 314), (w 740 292 315), (w 463 27 320),
  (w 489 66 322), (x 1951 126 323), (x 2077 323 338), (x 1952 127 339), (x 2093 339 354),
  (x 1953 128 355), (x 2109 355 370), (x 1954 129 371), (x 2205 322 371), (x 2125 371 386),
  (h 198 388 389), (h 200 390 391), (h 201 392 393), (h 202 394 395), (h 203 396 397),
  (h 204 398 399), (h 205 400 401), (h 206 402 403), (h 207 404 405), (h 208 406 407),
  (h 209 408 409), (h 210 410 411), (h 211 412 413), (h 212 414 415), (h 213 416 417),
  (h 214 418 419), (h 215 420 421), (h 216 422 423), (h 217 424 425), (h 218 426 427),
  (h 219 428 429), (h 220 430 431), (h 221 432 433), (h 222 434 435), (h 223 436 437),
  (h 224 438 439), (h 225 440 441), (h 226 442 443), (h 227 444 445), (h 228 446 447),
  (h 229 448 449), (h 230 450 451), (h 231 452 453), (h 232 454 455), (h 233 456 457),
  (h 234 458 459), (h 235 460 461), (h 236 462 463), (h 237 464 465), (h 238 466 467),
  (h 239 468 469), (h 240 470 471), (h 241 472 473), (h 242 474 475), (h 243 476 477),
  (h 244 478 479), (h 245 480 481), (h 246 482 483), (h 247 484 485), (h 248 486 487),
  (h 249 488 489), (h 250 490 491), (h 251 492 493), (h 252 494 495), (h 253 496 497),
  (h 254 498 499), (h 255 500 501), (h 256 502 503), (h 257 504 505), (h 258 506 507),
  (h 259 508 509), (h 260 510 511), (h 261 512 513), (h 199 387 514), (h 262 514 515),
  (w 786 516 517), (w 462 27 518), (w 788 518 519), (w 787 517 520), (w 789 519 520),
  (w 790 520 521), (q 198 389 523), (q 200 391 523), (q 201 393 524), (q 202 395 524),
  (q 203 397 525), (q 204 399 525), (q 205 401 526), (q 206 403 526), (q 207 405 529),
  (q 208 407 529), (q 209 409 530), (q 210 411 530), (q 211 413 531), (q 212 415 531),
  (q 213 417 532), (q 214 419 532), (q 215 421 535), (q 216 423 535), (q 217 425 536),
  (q 218 427 536), (q 219 429 537), (q 220 431 537), (q 221 433 538), (q 222 435 538),
  (q 223 437 541), (q 224 439 541), (q 225 441 542), (q 226 443 542), (q 227 445 543),
  (q 228 447 543), (q 229 449 544), (q 230 451 544), (q 231 453 547), (q 232 455 547),
  (q 233 457 548), (q 234 459 548), (q 235 461 549), (q 236 463 549), (q 237 465 550),
  (q 238 467 550), (q 239 469 553), (q 240 471 553), (q 241 473 554), (q 242 475 554),
  (q 243 477 555), (q 244 479 555), (q 245 481 556), (q 246 483 556), (q 247 485 559),
  (q 248 487 559), (q 249 489 560), (q 250 491 560), (q 251 493 561), (q 252 495 561),
  (q 253 497 562), (q 254 499 562), (w 791 521 564), (q 255 501 565), (q 256 503 565),
  (q 257 505 566), (q 258 507 566), (q 259 509 567), (q 260 511 567), (q 261 513 568),
  (q 262 515 568), (w 666 133 573)]

/-- **The tags of the registers at position `pc`.** -/
@[expose] def tab (pc : Nat) : List (Nat × VTag) :=
  ivs.filterMap fun e => if Nat.ble e.2.2.1 pc && Nat.blt pc e.2.2.2 then some (e.1, e.2.1)
    else none

/-- A register that holds a two-byte datum. -/
@[expose] def hasDat2 (env : List (Nat × VTag)) : Opnd → Bool
  | .reg r => (env.lookup r).any (·.sub (.dat 2))
  | _ => false

/-- The pack of two two-byte data into an untagged 32-bit register (its result stays untagged). -/
@[expose] def packStep (env : List (Nat × VTag)) : Op → Option (List (Nat × VTag) × List Nat)
  | .move m =>
    match m.kind, m.dsts, m.srcs with
    | .pack, [some d], [a, b] =>
      if m.rule == some .threadMove && m.ty.width == 32 && hasDat2 env a && hasDat2 env b &&
          (env.lookup d).isNone then some (env, [d])
      else none
    | _, _, _ => none
  | _ => none

/-- The typed transfer of a local instruction. -/
@[expose] def stepL (env : List (Nat × VTag)) (op : Op) : Option (List (Nat × VTag) × List Nat) :=
  match absStepOp env op with
  | some r => some r
  | none => match absStepOpExt env op with
    | some r => some r
    | none => packStep env op

/-- The positions whose local instruction is checked only for the type of its result: the
signed divisions (pcs 59 and 182) and the parameter loads (`exactPc`). -/
@[expose] def partialPc (pc : Nat) : Bool := pc == 59 || pc == 182 || Ref.Prologue.exactPc pc

/-- The result tag of the local instructions at the `partialPc` positions. -/
@[expose] def exactStep (env : List (Nat × VTag)) : Op → Option (List (Nat × VTag) × List Nat)
  | .int ⟨.div, .int .s 32, false, [some d], [_, _]⟩ => some ((d, .bits 32) :: env, [d])
  | .mem ⟨.load, some .param, .weak, none, .int .b w, 1, .same, false, false,
      ⟨none, none, none, none, none⟩, ⟨.param _ false, 0⟩, [some d], [], false⟩ =>
    if w == 32 || w == 64 then some ((d, .bits w) :: env, [d]) else none
  | _ => none

/-- The tags of the registers an event writes: a global load's word (a 16-bit load returns a bf16
query half), an election's leader and predicate, a shuffle's received word. -/
@[expose] def evTags : Op → List (Nat × VTag)
  | .mem a => match a.space, a.kind, a.dsts with
    | some .global, .load, [some d] =>
      [(d, if a.elem.width == 16 then .float .bf16 else .bits a.elem.width)]
    | _, _, _ => []
  | .warp wi => match wi.kind, wi.dsts with
    | .elect, [some d, some pr] => [(pr, .pred), (d, .bits 32)]
    | .shfl _, [some d] => [(d, .bits 32)]
    | _, _ => []
  | _ => []

/-- The tags after an event: its writes' tags, and the others' tags kept. -/
@[expose] def evAfter (env : List (Nat × VTag)) (op : Op) : List (Nat × VTag) :=
  evTags op ++ env.filter fun e => !(eventWrites op).contains e.1

/-- **One instruction checks against the table.** -/
@[expose] def okAt (pc : Nat) : Bool :=
  match kernel.code[pc]? with
  | none => false
  | some ins =>
    if ins.op.isLocal then
      Ref.Prologue.plainAt pc ins && checkGuard (tab pc) ins.guard &&
      match ins.op with
      | .bra tgt _ => Nat.ble 27 tgt && Nat.ble tgt 573 && envEntails (tab pc) (tab tgt) &&
          (ins.guard.isNone || (Nat.blt pc 573 && envEntails (tab pc) (tab (pc + 1))))
      | .brx .. => false
      | op => ins.guard.isNone && Nat.blt pc 573 &&
        match (if partialPc pc then exactStep (tab pc) op else stepL (tab pc) op) with
        | some (env', _) => envEntails env' (tab (pc + 1))
        | none => false
    else (ins.guard.isNone || (Nat.blt pc 573 && envEntails (tab pc) (tab (pc + 1)))) &&
      (pc == 573 || envEntails (evAfter (tab pc) ins.op) (tab (pc + 1)))

theorem ok_all : (List.range' 27 547).all okAt = true := by decide +kernel

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict

end
end

/-! ## Ref.PrologueV5Store -/

section

public section

/-! # The prologue's V5 steps: the query stores and the hand-off

Eight `st.shared.v4.b32` (`Site.stq i j`, one sub-step per element) store the query rows; the
proxy fence (`Site.fnc1`), the role word (`Site.st8`) and the block counts (`Site.st9 j`) follow,
then `barrier.sync 1` (`Site.bar18`) and the softmax's `setmaxnreg` (`Site.exit`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Proof.Prologue
open Proof.Prologue.Control (D)

noncomputable section
set_option maxRecDepth 8192

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

/-! ## The code of the stores -/

private def storeIns : Fin 8 → Instr
  | 0 => Cert.Shard1.instr_store_0 | 1 => Cert.Shard1.instr_store_1
  | 2 => Cert.Shard1.instr_store_2 | 3 => Cert.Shard1.instr_store_3
  | 4 => Cert.Shard1.instr_store_4 | 5 => Cert.Shard1.instr_store_5
  | 6 => Cert.Shard1.instr_store_6 | 7 => Cert.Shard1.instr_store_7

private theorem store_code : ∀ (i : Fin 8) (j : Fin 4),
    kernel.code[Site.pc (.stq i j)]? = some (storeIns i)
  | 0, _ => Cert.Shard1.code_store_0 | 1, _ => Cert.Shard1.code_store_1
  | 2, _ => Cert.Shard1.code_store_2 | 3, _ => Cert.Shard1.code_store_3
  | 4, _ => Cert.Shard1.code_store_4 | 5, _ => Cert.Shard1.code_store_5
  | 6, _ => Cert.Shard1.code_store_6 | 7, _ => Cert.Shard1.code_store_7

private theorem store_shape (i : Fin 8) :
    ∃ a, storeIns i = ⟨none, .mem a⟩ ∧ a.kind = .store ∧ a.srcs.length = 4 ∧
      (Op.mem a).isLocal = false := by
  fin_cases i <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- The local instructions after store `i` (`i < 7`). -/
private def storePath : Fin 8 → List (Nat × Instr)
  | 0 => Cert.Paths1.path_entry_115 | 1 => Cert.Paths1.path_entry_116
  | 2 => Cert.Paths1.path_entry_117 | 3 => Cert.Paths1.path_entry_118
  | 4 => Cert.Paths1.path_entry_119 | 5 => Cert.Paths1.path_entry_120
  | 6 => Cert.Paths1.path_entry_121 | 7 => []

private theorem storePath_ok : ∀ i : Fin 8, checkCodeTable kernel (storePath i)
  | 0 => Cert.Paths1.path_entry_115_ok | 1 => Cert.Paths1.path_entry_116_ok
  | 2 => Cert.Paths1.path_entry_117_ok | 3 => Cert.Paths1.path_entry_118_ok
  | 4 => Cert.Paths1.path_entry_119_ok | 5 => Cert.Paths1.path_entry_120_ok
  | 6 => Cert.Paths1.path_entry_121_ok | 7 => Step.checkCodeTable_nil

private theorem regs_over (regs : Nat → Option Value) : regs = toRegsOver [] regs := rfl

/-- The walk after the last element of store `i`. -/
private def StoreWalk (Q : Params) (L : Launch) (g : Nat) (w : Value) (i : Fin 8) : Prop :=
  ∀ {R0 regs : Nat → Option Value} {cf : Option Bool} {a b c : Value} {e : Bool} {f : Value},
    Entry Q L g w R0 → Frame R0 ⟨Site.pc (.stq i 3) + 1, regs, cf, 0, [], none⟩ →
    Regs Q L g w ⟨.stq i 3, a, b, c, e, f⟩ ⟨Site.pc (.stq i 3) + 1, regs, cf, 0, [], none⟩ →
    Payload ⟨.stq i 3, a, b, c, e, f⟩ →
    Walk L g (storePath i) ⟨Site.pc (.stq i 3) + 1, toRegsOver [] regs, cf, 0, [], none⟩
      (fun t' => AtD Q L g w ⟨afterStore i 3, a, b, c, e, f⟩ t' ∧
        inv L g ⟨afterStore i 3, a, b, c, e, f⟩)

set_option hygiene false in
local macro "store_walk" : tactic => `(tactic| (
  intro R0 regs cf a b c e f hR hF hr hpay
  obtain ⟨⟨hco, hrq, hmb, hpl, htl⟩, h791, -⟩ := hr
  rw [rQBase] at h791
  change regs 791 = _ at h791
  simp only [storePath, Cert.Paths1.path_entry_115, Cert.Paths1.path_entry_116,
    Cert.Paths1.path_entry_117, Cert.Paths1.path_entry_118, Cert.Paths1.path_entry_119,
    Cert.Paths1.path_entry_120, Cert.Paths1.path_entry_121]
  pwalk [h791]
  apply walk_nil
  refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF, ⟨coords_keep hco (by pkeep),
    request_keep hrq (by pkeep), mbars_keep hmb (by pkeep), preload_keep hpl (by pkeep),
    tail_keep htl (by pkeep)⟩, ?_, ?_⟩, trivial, payload_keep hpay (by simp [Site.pc]) rfl rfl⟩
  · rw [rQBase]; pval [h791]
  · rw [rStq]
    pval [h791]
    apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt, qStoreAddr,
      qGroup, Int.reduceToNat, Int.reduceMod, Nat.cast_ofNat, Fin.isValue, Fin.val_zero]
    omega))

set_option linter.unusedSimpArgs false in
private theorem storeWalk0 : StoreWalk Q L g w 0 := by store_walk
set_option linter.unusedSimpArgs false in
private theorem storeWalk1 : StoreWalk Q L g w 1 := by store_walk
set_option linter.unusedSimpArgs false in
private theorem storeWalk2 : StoreWalk Q L g w 2 := by store_walk
set_option linter.unusedSimpArgs false in
private theorem storeWalk3 : StoreWalk Q L g w 3 := by store_walk
set_option linter.unusedSimpArgs false in
private theorem storeWalk4 : StoreWalk Q L g w 4 := by store_walk
set_option linter.unusedSimpArgs false in
private theorem storeWalk5 : StoreWalk Q L g w 5 := by store_walk
set_option linter.unusedSimpArgs false in
private theorem storeWalk6 : StoreWalk Q L g w 6 := by store_walk
private theorem storeWalk7 : StoreWalk Q L g w 7 := by
  intro R0 regs cf a b c e f hR hF hr hpay
  apply walk_nil
  exact ⟨⟨R0, rfl, rfl, rfl, rfl, hR, hF, hr.1⟩, trivial,
    payload_keep hpay (by simp [Site.pc]) rfl rfl⟩

private theorem storeWalk_all : ∀ i : Fin 8, StoreWalk Q L g w i
  | 0 => storeWalk0 | 1 => storeWalk1 | 2 => storeWalk2 | 3 => storeWalk3
  | 4 => storeWalk4 | 5 => storeWalk5 | 6 => storeWalk6 | 7 => storeWalk7

/-- **Element `j` of store `i`**: the next element, or the next store (the fence after the
last). -/
theorem step_stq (i : Fin 8) (j : Fin 4) (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.stq i j, a, b, c, e, f⟩ := by
  obtain ⟨mm, hins, hk, hlen, hloc⟩ := store_shape i
  refine stepAt_reach (store_code i j) (by rw [hins]; exact hloc) (fun _ => .inl (by rw [hins])) ?_
  intro t ev u ha hi hf
  rw [hins] at hf
  obtain ⟨_, _, -, rfl⟩ := fires_st hk hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : sub = j.val := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  obtain rfl : pc = Site.pc (.stq i j) := hpc
  have h130 : 130 ≤ Site.pc (.stq i j) := by simp only [Site.pc]; omega
  by_cases hj : j.val + 1 < 4
  · have hn : next Q L g ⟨.stq i j, a, b, c, e, f⟩ ev =
        some (some ⟨.stq i ⟨j.val + 1, hj⟩, a, b, c, e, f⟩) := by
      simp [next, afterStore, hj]
    have hu : PTX.afterStore ⟨Site.pc (.stq i j), regs, cf, j.val, [], none⟩ mm.srcs =
        ⟨Site.pc (.stq i ⟨j.val + 1, hj⟩), regs, cf, j.val + 1, [], none⟩ := by
      simp [PTX.afterStore, hlen, hj, Site.pc]
    rw [hu]
    exact .inr (.inl ⟨_, hn, reach_here ⟨⟨R0, rfl, rfl, rfl, rfl, hR, hF, hr⟩, trivial,
      payload_keep hi.2 h130 rfl rfl⟩⟩)
  · have hj3 : j = 3 := Fin.ext (by simp; omega)
    subst hj3
    have hn : next Q L g ⟨.stq i 3, a, b, c, e, f⟩ ev =
        some (some ⟨afterStore i 3, a, b, c, e, f⟩) := by
      simp [next]
    have hu : PTX.afterStore ⟨Site.pc (.stq i 3), regs, cf, (3 : Fin 4).val, [], none⟩
        mm.srcs =
        ⟨Site.pc (.stq i 3) + 1, regs, cf, 0, [], none⟩ := by
      simp [PTX.afterStore, hlen]
    rw [hu, regs_over regs]
    exact post_walk hn (storePath_ok i) (storeWalk_all i hR hF hr hi.2)

/-! ## The hand-off -/

theorem step_fnc1 (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.fnc1, a, b, c, e, f⟩ := by
  refine stepAt_reach (ins := Cert.Shard1.instr_fence_1) Cert.Shard1.code_fence_1 rfl
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  rw [tmpl_fence_proxy Cert.Shard1.code_fence_1 Cert.Shard1.code_fence_1] at hf
  obtain ⟨-, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = 569 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  exact .inr (.inl ⟨_, rfl, reach_here ⟨⟨R0, rfl, rfl, rfl, rfl, hR, hF, hr⟩, trivial,
    payload_keep hi.2 (by simp [Site.pc]) rfl rfl⟩⟩)

private theorem store8_shape : ∃ a, Cert.Shard1.instr_store_8 = ⟨none, .mem a⟩ ∧
    a.kind = .store ∧ a.srcs.length = 1 ∧ (Op.mem a).isLocal = false :=
  ⟨_, rfl, rfl, rfl, rfl⟩

private theorem store9_shape : ∃ a, Cert.Shard1.instr_store_9 = ⟨none, .mem a⟩ ∧
    a.kind = .store ∧ a.srcs.length = 2 ∧ (Op.mem a).isLocal = false :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem step_st8 (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.st8, a, b, c, e, f⟩ := by
  obtain ⟨mm, hins, hk, hlen, hloc⟩ := store8_shape
  refine stepAt_reach (ins := ⟨none, .mem mm⟩) (hins ▸ Cert.Shard1.code_store_8) hloc
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  obtain ⟨_, _, -, rfl⟩ := fires_st hk hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = 570 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  have hu : PTX.afterStore ⟨570, regs, cf, 0, [], none⟩ mm.srcs = ⟨571, regs, cf, 0, [], none⟩ := by
    simp [PTX.afterStore, hlen]
  rw [hu]
  exact .inr (.inl ⟨_, rfl, reach_here ⟨⟨R0, rfl, rfl, rfl, rfl, hR, hF, hr⟩, trivial,
    payload_keep hi.2 (by simp [Site.pc]) rfl rfl⟩⟩)

theorem step_st9 (j : Fin 2) (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.st9 j, a, b, c, e, f⟩ := by
  obtain ⟨mm, hins, hk, hlen, hloc⟩ := store9_shape
  refine stepAt_reach (ins := ⟨none, .mem mm⟩) (hins ▸ Cert.Shard1.code_store_9) hloc
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  obtain ⟨_, _, -, rfl⟩ := fires_st hk hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = 571 := hpc
  obtain rfl : sub = j.val := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  fin_cases j
  · have hu : PTX.afterStore ⟨571, regs, cf, 0, [], none⟩ mm.srcs =
        ⟨571, regs, cf, 1, [], none⟩ := by
      simp [PTX.afterStore, hlen]
    rw [hu]
    exact .inr (.inl ⟨_, rfl, reach_here ⟨⟨R0, rfl, rfl, rfl, rfl, hR, hF, hr⟩, trivial,
      payload_keep hi.2 (by simp [Site.pc]) rfl rfl⟩⟩)
  · obtain ⟨hco, hrq, hmb, hpl, htl⟩ := hr
    have h666 : regs 666 = some (u32 L.sharedBase) := (mbars_iff.mp hmb).1
    refine post_walk rfl Cert.Paths1.path_entry_122_ok ?_
    simp only [PTX.afterStore, hlen, Nat.reduceAdd, lt_self_iff_false, ↓reduceIte]
    rw [regs_over regs]
    simp only [Cert.Paths1.path_entry_122]
    pwalk [h666]
    apply walk_nil
    refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF, ?_⟩, trivial,
      payload_keep hi.2 (by simp [Site.pc]) rfl rfl⟩
    refine ⟨⟨coords_keep hco (by pkeep), request_keep hrq (by pkeep), mbars_keep hmb (by pkeep),
      preload_keep hpl (by pkeep), tail_keep htl (by pkeep)⟩, ?_⟩
    rw [final_iff]
    pword [h666]

theorem step_bar18 (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.bar18, a, b, c, e, f⟩ := by
  refine stepAt_reach (ins := Cert.Shard1.instr_bar_18) Cert.Shard1.code_bar_18 rfl
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  rw [tmpl_bar_sync Cert.Shard1.code_bar_18 Cert.Shard1.code_bar_18
    (readBits_imm (n := 1) (by decide)) (by decide)] at hf
  obtain ⟨-, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = 573 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  exact .inr (.inl ⟨_, rfl, reach_here ⟨⟨R0, rfl, rfl, rfl, rfl, hR, hF, hr⟩, trivial,
    payload_keep hi.2 (by simp [Site.pc]) rfl rfl⟩⟩)

theorem step_exit (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.exit, a, b, c, e, f⟩ :=
  stepAt_reach (ins := Cert.Shard1.instr_setMaxReg_1) Cert.Shard1.code_setMaxReg_1 rfl
    (fun _ => .inl rfl) fun _ _ _ => .inl rfl

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue

end

end

/-! ## Ref.SoftmaxStrictV5Even -/

section

public section

/-! # The even 64-bit words of the softmax (pure V5)

`EvenReg t r`: register `r` holds an even 64-bit word. An instruction of the softmax's domain for
which `evenOut` names a destination writes an even word there when the sources `evenOut` reads
are even (`evenOut_sound`): the 64-bit `add` of two even words or of an even word and an even
immediate, the `mad.wide` of 32-bit operands by an even immediate onto an even word, and the
64-bit `shl` by a positive immediate. The arithmetic is modulo `2 ^ 64`, which keeps the parity.

The shift amount of a `shl` is read modulo `2 ^ 32`; the domain's shifts are by less than 64
(`evenFrom`, checked by `decide +kernel`), and no integer instruction is at a software `exp2`
site, so Core's rule runs them (`execLocalA_plain`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert

/-- A register holds an even 64-bit word. -/
@[expose] def EvenReg (t : TState) (r : Nat) : Prop :=
  ∃ x : BitVec 64, t.regs r = some (.bits 64 x) ∧ x.toNat % 2 = 0

/-! ## The domain's integer instructions -/

/-- An integer instruction at no software `exp2` site, a `shl` by an immediate only below 64. -/
@[expose] def evenSafe (pc : Nat) (ins : Instr) : Bool :=
  match ins.op with
  | .int i => !Assumptions.emuSites.contains pc && match i.op, i.srcs with
    | .shl, [_, .imm k] => decide (k < 64)
    | _, _ => true
  | _ => true

/-- The check of the code from position `pc` on. -/
@[expose] def evenFrom : Nat → List Instr → Bool
  | _, [] => true
  | pc, ins :: rest =>
    (!inDom pc || evenSafe pc ins) && (Nat.blt 2565 pc || evenFrom (pc + 1) rest)

set_option maxRecDepth 100000 in
theorem even_from : evenFrom 574 (kernel.code.drop 574) = true := by decide +kernel

theorem evenFrom_get {pc i : Nat} {l : List Instr} {ins : Instr} (h : evenFrom pc l = true)
    (hi : l[i]? = some ins) (hd : inDom (pc + i) = true) : evenSafe (pc + i) ins = true := by
  have hle : pc + i ≤ 2565 := by
    simp only [inDom, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at hd
    omega
  induction l generalizing pc i with
  | nil => simp at hi
  | cons x rest ih =>
    simp only [evenFrom, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp only [Nat.add_zero] at hd ⊢
      rcases h.1 with h1 | h1
      · rw [hd] at h1; cases h1
      · exact h1
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      have h2 := h.2.resolve_left (by omega)
      have := ih h2 hi (by rwa [Nat.add_right_comm, Nat.add_assoc]) (by omega)
      rwa [Nat.add_right_comm, Nat.add_assoc] at this

theorem evenSafe_at {pc : Nat} {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (hd : inDom pc = true) : evenSafe pc ins = true := by
  have h574 : 574 ≤ pc := by
    simp only [inDom, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at hd
    omega
  have hi : (kernel.code.drop 574)[pc - 574]? = some ins := by
    rw [List.getElem?_drop, Nat.add_sub_cancel' h574]; exact hc
  have e : 574 + (pc - 574) = pc := by omega
  have hd' : inDom (574 + (pc - 574)) = true := by rw [e]; exact hd
  have := evenFrom_get even_from hi hd'
  rw [e] at this
  exact this

/-! ## Parity -/

theorem trunc_par {w : Nat} (hw : 0 < w) (z : BitVec 64) :
    (truncBits w z).toNat % 2 = z.toNat % 2 := by
  simp only [truncBits, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 2 ^ 64),
    Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega : w ≠ 0))]

theorem ofInt_par {k : Int} (hk : k % 2 = 0) : (BitVec.ofInt 64 k).toNat % 2 = 0 := by
  rw [BitVec.toNat_ofInt]
  omega

theorem intOf32_par (k : IType) (x : BitVec 64) : intOf k 32 x % 2 = (x.toNat % 2 : Nat) := by
  simp only [intOf, toSigned]
  split_ifs <;> omega

theorem intOf64_par (k : IType) (x : BitVec 64) : intOf k 64 x % 2 = (x.toNat % 2 : Nat) := by
  simp only [intOf, toSigned]
  split_ifs <;> omega

theorem intBits64_par {z : Int} (hz : z % 2 = 0) : (intBits 64 z).toNat % 2 = 0 := by
  rw [intBits, trunc_par (by omega)]; exact ofInt_par hz

variable {L : Launch} {g : Nat}

theorem execLocal_int {t u : TState} {i : IntInstr} (hs : ∀ r, i.rule = some r → r = .threadInt)
    (h : execLocal L g t (.int i) = .ok u) : execInt L g t i = .ok u := by
  cases hr : i.rule with
  | none => simp [execLocal, Op.rule, hr] at h
  | some r =>
    obtain rfl := hs r hr
    simpa [execLocal, Op.rule, hr] using h

theorem readBits_reg {t : TState} {r w : Nat} {x : BitVec 64}
    (h : t.regs r = some (.bits 64 x)) : readBits L g t w (.reg r) = .ok (truncBits w x) := by
  simp [readBits, readReg, h, bind, Except.bind, pure, Except.pure]

theorem evenReg_next {t : TState} {d : Nat} {x : BitVec 64} (hx : x.toNat % 2 = 0) :
    EvenReg (PTX.next (setReg t d (.bits 64 x))) d :=
  ⟨x, by simp [PTX.next, setReg], hx⟩

theorem add_even {t u : TState} {k : IType} {d a : Nat} {b : Opnd} {x y z : BitVec 64}
    (ha : t.regs a = some (.bits 64 x)) (hx : x.toNat % 2 = 0)
    (hv : readValue L g t 64 b = .ok (.bits 64 y)) (hb : readBits L g t 64 b = .ok z)
    (hz : z.toNat % 2 = 0)
    (h : execLocal L g t (.int ⟨.add, .int k 64, false, [some d], [.reg a, b]⟩) = .ok u) :
    EvenReg u d := by
  have h := execLocal_int (by
    intro r hr
    unfold IntInstr.rule at hr
    dsimp only at hr
    split at hr <;> simp_all) h
  have ea : readValue L g t 64 (.reg a) = .ok (.bits 64 x) := by
    simp [readValue, readReg, ha, pure, Except.pure]
  simp only [execInt, DType.width, ea, hv, readBits_reg ha, hb, bind, Except.bind, pure,
    Except.pure, Except.ok.injEq] at h
  subst h
  refine evenReg_next ?_
  have h1 := trunc_par (w := 64) (by omega) x
  rw [trunc_par (by omega), BitVec.toNat_add]
  omega

theorem readBits_imm {t : TState} {w : Nat} {v : Int} :
    readBits L g t w (.imm v) = .ok (truncBits w (BitVec.ofInt 64 v)) := rfl

theorem mad_even {t u : TState} {k : IType} {d c : Nat} {a0 : Opnd} {kk : Int} {z : BitVec 64}
    (hc : t.regs c = some (.bits 64 z)) (hz : z.toNat % 2 = 0) (hk : kk % 2 = 0)
    (h : execLocal L g t (.int ⟨.mad .wide, .int k 32, false, [some d], [a0, .imm kk, .reg c]⟩)
      = .ok u) :
    EvenReg u d := by
  have h := execLocal_int (by
    intro r hr
    unfold IntInstr.rule at hr
    dsimp only at hr
    split at hr <;> simp_all) h
  cases ha : readBits L g t 32 a0 with
  | error e =>
    simp [execInt, intResult, DType.width, DType.intLanes?, ha, bind, Except.bind] at h
  | ok x =>
  simp only [execInt, intResult, DType.width, DType.intLanes?, ha, readBits_reg hc, readBits_imm,
    bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
  simp only [Nat.reduceMul] at h
  subst h
  refine evenReg_next (intBits64_par ?_)
  have hB : (2 : Int) ∣ intOf k 32 (truncBits 32 (BitVec.ofInt 64 kk)) := by
    apply Int.dvd_of_emod_eq_zero
    have h1 := trunc_par (w := 32) (by omega) (BitVec.ofInt 64 kk)
    have h2 := ofInt_par hk
    rw [intOf32_par]
    omega
  have hC : (2 : Int) ∣ intOf k 64 (truncBits 64 z) := by
    apply Int.dvd_of_emod_eq_zero
    have h1 := trunc_par (w := 64) (by omega) z
    rw [intOf64_par]
    omega
  exact Int.emod_eq_zero_of_dvd (dvd_add (Dvd.dvd.mul_left hB _) hC)

theorem shl_even {t u : TState} {k : IType} {d : Nat} {a0 : Opnd} {kk : Int}
    (hk0 : 0 < kk) (hk : kk < 64)
    (h : execLocal L g t (.int ⟨.shl, .int k 64, false, [some d], [a0, .imm kk]⟩) = .ok u) :
    EvenReg u d := by
  have h := execLocal_int (by
    intro r hr
    unfold IntInstr.rule at hr
    dsimp only at hr
    split at hr <;> simp_all) h
  cases ha : readBits L g t 64 a0 with
  | error e => simp [execInt, DType.width, ha, bind, Except.bind] at h
  | ok x =>
  simp only [execInt, DType.width, ha, readBits_imm, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at h
  subst h
  refine evenReg_next ?_
  have hs : (truncBits 32 (BitVec.ofInt 64 kk)).toNat = kk.toNat := by
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  have hlt : ¬(truncBits 32 (BitVec.ofInt 64 kk)).toNat ≥ 64 := by omega
  simp only [hlt, ↓reduceIte]
  obtain ⟨m, hm⟩ : ∃ m, kk.toNat = m + 1 := ⟨kk.toNat - 1, by omega⟩
  rw [trunc_par (w := 64) (by omega), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hs, hm,
    pow_succ, Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 2 ^ 64), ← Nat.mul_assoc,
    Nat.mul_mod_left]

/-! ## The theorem -/

theorem evenOut_sound {L : Launch} {g pc : Nat} {t u : TState} {ev : List Nat} {op : Op} {d : Nat}
    (hc : kernel.code[pc]? = some ⟨none, op⟩) (hpc : t.pc = pc) (hd : inDom pc = true)
    (hev : ∀ r ∈ ev, EvenReg t r)
    (hex : execLocalA Assumptions.all L g t op = .ok u) (ho : evenOut ev op = some d) :
    EvenReg u d := by
  have hs := evenSafe_at hc hd
  cases op with
  | int i =>
    simp only [evenSafe, Bool.and_eq_true, Bool.not_eq_true'] at hs
    rw [Ref.Prologue.execLocalA_plain (hpc ▸ hs.1) rfl] at hex
    unfold evenOut at ho
    split at ho
    · rename_i a b heq
      injection heq with heq
      subst heq
      cases b with
      | reg b =>
        dsimp only at ho
        split at ho
        · rename_i hcond
          cases ho
          simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
          obtain ⟨x, hx, hxe⟩ := hev a hcond.1
          obtain ⟨y, hy, hye⟩ := hev b hcond.2
          exact add_even (y := y) hx hxe (by simp [readValue, readReg, hy, pure, Except.pure])
            (readBits_reg hy) (by rw [trunc_par (by omega)]; exact hye) hex
        · cases ho
      | imm kk =>
        dsimp only at ho
        split at ho
        · rename_i hcond
          cases ho
          simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hcond
          obtain ⟨x, hx, hxe⟩ := hev a hcond.1
          refine add_even hx hxe rfl readBits_imm ?_ hex
          rw [trunc_par (by omega)]
          exact ofInt_par hcond.2
        · cases ho
      | _ => simp at ho
    · rename_i kk c heq
      injection heq with heq
      subst heq
      split at ho
      · rename_i hcond
        cases ho
        simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hcond
        obtain ⟨z, hz, hze⟩ := hev c hcond.2
        exact mad_even hz hze hcond.1 hex
      · cases ho
    · rename_i kk heq
      injection heq with heq
      subst heq
      split at ho
      · rename_i hk0
        cases ho
        have hk : kk < 64 := by simpa using hs.2
        exact shl_even hk0 hk hex
      · cases ho
    · cases ho
  | _ => simp [evenOut] at ho

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end

/-! ## Ref.PrologueStrictV5Typed -/

section

public section

/-! # The typed invariant of the prologue's concrete states (pure V5)

`Inv t`: the thread is at a position of the prologue (27 to 573) without a fault, and its registers
have the tags of the table at that position (`tab`). Every local step keeps the invariant
(`tau_inv`, from `ok_all`): a local instruction with typed operands runs and types its result, a
branch and a skipped guard keep the registers. A state of the invariant is never the undefined
behaviour of a local step (`not_localUb`), but at the positions whose success depends on values
(`exactPc`). So local steps from a state of the invariant reach a state of `P` whenever the
prologue's walks reach `P` or local undefined behaviour (`reach_strict`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Ref.Prologue (exactPc plainAt LocalUb Reach)

noncomputable section

variable {L : Launch} {g : Nat}

/-- **The typed invariant** of the prologue's concrete states. -/
@[expose] def Inv (t : TState) : Prop :=
  27 ≤ t.pc ∧ t.pc ≤ 573 ∧ t.fault = none ∧ EnvTyped (tab t.pc) t

theorem okAt_of {pc : Nat} (h1 : 27 ≤ pc) (h2 : pc ≤ 573) : okAt pc = true :=
  List.all_eq_true.mp ok_all pc (List.mem_range'_1.mpr ⟨h1, by omega⟩)

/-! ## The typed transfers -/

theorem hasDat2_sound {env : List (Nat × VTag)} {t : TState} {o : Opnd}
    (h : hasDat2 env o = true) (ht : EnvTyped env t) :
    ∃ r v, o = .reg r ∧ t.regs r = some v ∧ v.bytes = 2 := by
  cases o with
  | reg r =>
    simp only [hasDat2, Option.any_eq_true] at h
    obtain ⟨tg, hl, hs⟩ := h
    obtain ⟨v, hv, hsat⟩ := ht r tg hl
    exact ⟨r, v, rfl, hv, (VTag.sub_sound hs hsat).1⟩
  | _ => simp [hasDat2] at h

theorem packStep_sound {env env' : List (Nat × VTag)} {ws : List Nat} {op : Op} {t : TState}
    (hs : packStep env op = some (env', ws)) (hf : t.fault = none) (ht : EnvTyped env t) :
    ∃ t1, execLocal L g t op = .ok t1 ∧ t1.pc = t.pc + 1 ∧ t1.fault = none ∧
      EnvTyped env' t1 := by
  cases op with
  | move m =>
    obtain ⟨k, ty, ds, srcs⟩ := m
    simp only [packStep] at hs
    split at hs <;> try cases hs
    rename_i d a b
    split at hs <;> try cases hs
    rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
    obtain ⟨⟨⟨⟨hr, hw⟩, ha⟩, hb⟩, hd⟩ := hc
    obtain ⟨ra, va, rfl, hva, hba⟩ := hasDat2_sound ha ht
    obtain ⟨rb, vb, rfl, hvb, hbb⟩ := hasDat2_sound hb ht
    have hex : execLocal L g t (.move ⟨.pack, ty, [some d], [.reg ra, .reg rb]⟩) =
        .ok (PTX.next (setReg t d (joinValue va vb))) := by
      simp only [execLocal, Op.rule] at hr ⊢
      rw [hr]
      simp only [execMove, readValue, readReg, hva, hvb, hw, hba, hbb, bind, Except.bind, pure,
        Except.pure]
      simp
    refine ⟨_, hex, rfl, hf, fun r tg hl => ?_⟩
    have hne : r ≠ d := by rintro rfl; rw [hd] at hl; cases hl
    obtain ⟨v, hv, hsat⟩ := ht r tg hl
    exact ⟨v, by simp [PTX.next, setReg, Function.update, hne, hv], hsat⟩
  | _ => simp [packStep] at hs


theorem stepL_sound {env env' : List (Nat × VTag)} {ws : List Nat} {op : Op} {t : TState}
    (hs : stepL env op = some (env', ws)) (hf : t.fault = none) (ht : EnvTyped env t) :
    ∃ t1, execLocal L g t op = .ok t1 ∧ t1.pc = t.pc + 1 ∧ t1.fault = none ∧
      EnvTyped env' t1 := by
  unfold stepL at hs
  cases h1 : absStepOp env op with
  | some r =>
    rw [h1] at hs
    obtain rfl := Option.some.inj hs
    obtain ⟨t1, a, b, c, d, -⟩ := absStepOp_sound h1 hf ht
    exact ⟨t1, a, b, c, d⟩
  | none =>
    rw [h1] at hs
    cases h2 : absStepOpExt env op with
    | some r =>
      rw [h2] at hs
      obtain rfl := Option.some.inj hs
      obtain ⟨t1, a, b, c, d, -⟩ := absStepOpExt_sound h2 hf ht
      exact ⟨t1, a, b, c, d⟩
    | none =>
      rw [h2] at hs
      exact packStep_sound hs hf ht


/-! ## The positions checked only for their result -/

theorem div_shape {t t1 : TState} {d : Nat} {a b : Opnd}
    (h : execLocal L g t (.int ⟨.div, .int .s 32, false, [some d], [a, b]⟩) = .ok t1) :
    ∃ x, t1 = PTX.next (setReg t d (.bits 32 x)) := by
  have e1 : execLocal L g t (.int ⟨.div, .int .s 32, false, [some d], [a, b]⟩) =
      (do let v ← intResult L g t ⟨.div, .int .s 32, false, [some d], [a, b]⟩
          pure (PTX.next (setReg t d v))) := rfl
  have e2 : intResult L g t ⟨.div, .int .s 32, false, [some d], [a, b]⟩ =
      (do pure (.bits 32 (intBits 32 (← intDiv .s 32 (← readBits L g t 32 a)
        (← readBits L g t 32 b))))) := rfl
  rw [e1, e2] at h
  cases ha : readBits L g t 32 a <;> cases hb : readBits L g t 32 b <;>
    simp only [ha, hb, bind, Except.bind, pure, Except.pure, reduceCtorEq] at h
  rename_i x y
  cases hd : intDiv .s 32 x y <;> simp only [hd, reduceCtorEq, Except.ok.injEq] at h
  exact ⟨_, h.symm⟩

theorem param_shape32 {t t1 : TState} {d : Nat} {p : String}
    (h : execLocal L g t (.mem ⟨.load, some .param, .weak, none, .int .b 32, 1, .same, false,
      false, ⟨none, none, none, none, none⟩, ⟨.param p false, 0⟩, [some d], [], false⟩) = .ok t1) :
    ∃ x, t1 = PTX.next (setReg t d (.bits 32 x)) := by
  have e1 : execLocal L g t (.mem ⟨.load, some .param, .weak, none, .int .b 32, 1, .same, false,
      false, ⟨none, none, none, none, none⟩, ⟨.param p false, 0⟩, [some d], [], false⟩) =
      match L.params p with
        | some x => pure (PTX.next (setReg t d (MemExt.same.extendBits 32 x)))
        | none => throw .badParam := rfl
  rw [e1] at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

theorem param_shape64 {t t1 : TState} {d : Nat} {p : String}
    (h : execLocal L g t (.mem ⟨.load, some .param, .weak, none, .int .b 64, 1, .same, false,
      false, ⟨none, none, none, none, none⟩, ⟨.param p false, 0⟩, [some d], [], false⟩) = .ok t1) :
    ∃ x, t1 = PTX.next (setReg t d (.bits 64 x)) := by
  have e1 : execLocal L g t (.mem ⟨.load, some .param, .weak, none, .int .b 64, 1, .same, false,
      false, ⟨none, none, none, none, none⟩, ⟨.param p false, 0⟩, [some d], [], false⟩) =
      match L.params p with
        | some x => pure (PTX.next (setReg t d (MemExt.same.extendBits 64 x)))
        | none => throw .badParam := rfl
  rw [e1] at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

theorem exactStep_sound {env env' : List (Nat × VTag)} {ws : List Nat} {op : Op}
    {t t1 : TState} (hs : exactStep env op = some (env', ws))
    (hex : execLocal L g t op = .ok t1) (hf : t.fault = none) (ht : EnvTyped env t) :
    t1.pc = t.pc + 1 ∧ t1.fault = none ∧ EnvTyped env' t1 := by
  unfold exactStep at hs
  split at hs
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    obtain ⟨x, rfl⟩ := div_shape hex
    exact ⟨rfl, hf, envTyped_next_setReg ht ⟨x, rfl⟩⟩
  · rename_i w d _
    split at hs
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      rename_i hw
      simp only [Bool.or_eq_true, beq_iff_eq] at hw
      rcases hw with rfl | rfl
      · obtain ⟨x, rfl⟩ := param_shape32 hex
        exact ⟨rfl, hf, envTyped_next_setReg ht ⟨x, rfl⟩⟩
      · obtain ⟨x, rfl⟩ := param_shape64 hex
        exact ⟨rfl, hf, envTyped_next_setReg ht ⟨x, rfl⟩⟩
    · cases hs
  · cases hs


/-! ## Local steps keep the invariant -/

theorem guard_typed {env : List (Nat × VTag)} {t : TState} {gd : Option (Nat × Bool)}
    (hc : checkGuard env gd = true) (ht : EnvTyped env t) : ∃ b, guardHolds t gd = .ok b := by
  cases gd with
  | none => exact ⟨true, rfl⟩
  | some pn =>
    obtain ⟨p, neg⟩ := pn
    have hp : env.lookup p = some .pred := by simpa [checkGuard] using hc
    obtain ⟨_, hreg, b, rfl⟩ := ht p .pred hp
    exact ⟨b != neg, by simp [guardHolds, readReg, hreg, bind, Except.bind, pure, Except.pure]⟩

theorem skip_typed {env env' : List (Nat × VTag)} {t : TState} (he : envEntails env env' = true)
    (ht : EnvTyped env t) : EnvTyped env' (skip t) :=
  envEntails_sound he (fun r tg hl => by simpa [skip] using ht r tg hl)

/-- The step of a typed state at a local instruction. -/
theorem local_step {t : TState} {ins : Instr} (hi : Inv t) (hc : kernel.code[t.pc]? = some ins)
    (hl : ins.op.isLocal = true) :
    (∃ b, guardHolds t ins.guard = .ok b) ∧
    (guardHolds t ins.guard = .ok false → Inv (skip t)) ∧
    (guardHolds t ins.guard = .ok true → ∀ t1,
      execLocalA Assumptions.all L g t ins.op = .ok t1 → Inv t1) ∧
    (guardHolds t ins.guard = .ok true → partialPc t.pc = false →
      ∃ t1, execLocalA Assumptions.all L g t ins.op = .ok t1) := by
  obtain ⟨h27, h573, hf, hty⟩ := hi
  have hok := okAt_of h27 h573
  unfold okAt at hok
  rw [hc] at hok
  simp only [hl, ↓reduceIte, Bool.and_eq_true] at hok
  obtain ⟨⟨hpl, hgd⟩, hop⟩ := hok
  have hA : ∀ op, ins.op = op → execLocalA Assumptions.all L g t op = execLocal L g t op := by
    intro op hop'
    simp only [plainAt, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hpl
    subst hop'
    exact Ref.Prologue.execLocalA_plain hpl.1 hpl.2
  refine ⟨guard_typed hgd hty, fun hg => ?_, fun hg t1 he => ?_, fun hg hpart => ?_⟩
  · -- a skipped guard: the instruction is a guarded branch
    have hgs : ins.guard.isSome := by
      cases hgi : ins.guard with
      | none => rw [hgi] at hg; simp [guardHolds, pure, Except.pure] at hg
      | some _ => rfl
    split at hop
    · simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none,
        Nat.ble_eq, Nat.blt_eq] at hop
      obtain ⟨-, hr⟩ := hop
      rcases hr with hn | ⟨hlt, he⟩
      · rw [hn] at hgs; cases hgs
      · exact ⟨by simp [skip]; omega, by simp [skip]; omega, by simpa [skip] using hf,
          by simpa [skip] using skip_typed he hty⟩
    · cases hop
    · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hop
      rw [hop.1.1] at hgs; cases hgs
  · rw [hA _ rfl] at he
    split at hop
    · rename_i tgt uni hbra
      rw [hbra] at he
      simp only [Bool.and_eq_true, Nat.ble_eq] at hop
      obtain ⟨⟨⟨h1, h2⟩, hent⟩, -⟩ := hop
      have he' : t1 = { t with pc := tgt } := by
        have : execLocal L g t (.bra tgt uni) = .ok { t with pc := tgt } := rfl
        rw [this] at he; exact (Except.ok.inj he).symm
      subst he'
      exact ⟨h1, h2, hf, envEntails_sound hent (fun r tg hl => by simpa using hty r tg hl)⟩
    · cases hop
    · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Nat.blt_eq] at hop
      obtain ⟨⟨-, hlt⟩, hm⟩ := hop
      split at hm
      · rename_i env' ws hs
        split at hs
        · obtain ⟨hpc, hf1, ht1⟩ := exactStep_sound hs he hf hty
          exact ⟨by omega, by omega, hf1, hpc ▸ envEntails_sound hm ht1⟩
        · obtain ⟨t2, he2, hpc, hf2, ht2⟩ := stepL_sound (L := L) (g := g) hs hf hty
          rw [he] at he2
          obtain rfl := Except.ok.inj he2
          exact ⟨by omega, by omega, hf2, hpc ▸ envEntails_sound hm ht2⟩
      · cases hm
  · rw [hA _ rfl]
    split at hop
    · rename_i tgt _ hbra
      rw [hbra]
      exact ⟨_, rfl⟩
    · cases hop
    · simp only [Bool.and_eq_true] at hop
      obtain ⟨-, hm⟩ := hop
      split at hm
      · rename_i env' ws hs
        split at hs
        · rename_i hp; rw [hp] at hpart; cases hpart
        · obtain ⟨t2, he2, -⟩ := stepL_sound (L := L) (g := g) hs hf hty
          exact ⟨t2, he2⟩
      · cases hm

/-- **A local step keeps the typed invariant.** -/
theorem tau_inv {t t' : TState} (hi : Inv t) (ht : Tau kernel Assumptions.all L g t t') :
    Inv t' := by
  have hf := hi.2.2.1
  unfold Tau out at ht
  rw [hf] at ht
  cases hc : kernel.code[t.pc]? with
  | none => rw [hc] at ht; cases ht
  | some ins =>
    rw [hc] at ht
    simp only at ht
    by_cases hl : ins.op.isLocal = true
    · obtain ⟨-, hskip, hrun, -⟩ := local_step (L := L) (g := g) hi hc hl
      cases hg : guardHolds t ins.guard with
      | error f => rw [hg] at ht; cases ht
      | ok b =>
        rw [hg] at ht
        cases b with
        | false => cases ht; exact hskip hg
        | true =>
          simp only [hl, ↓reduceIte] at ht
          cases he : execLocalA Assumptions.all L g t ins.op with
          | error f => rw [he] at ht; cases ht
          | ok t1 =>
            rw [he] at ht
            injection ht with ht
            subst ht
            exact hrun hg _ he
    · cases hg : guardHolds t ins.guard with
      | error f => rw [hg] at ht; cases ht
      | ok b =>
        rw [hg] at ht
        cases b with
        | true => simp only [hl, ↓reduceIte, Bool.false_eq_true] at ht; cases ht
        | false =>
          cases ht
          obtain ⟨h27, h573, -, hty⟩ := hi
          have hok := okAt_of h27 h573
          unfold okAt at hok
          rw [hc] at hok
          simp only [hl, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
            Option.isNone_iff_eq_none, Bool.and_eq_true, Nat.blt_eq] at hok
          rcases hok with hn | ⟨hlt, he⟩
          · rw [hn] at hg; simp [guardHolds, pure, Except.pure] at hg
          · exact ⟨by simp [skip]; omega, by simp [skip]; omega, by simpa [skip] using hf,
              by simpa [skip] using skip_typed he hty⟩

/-- **Local steps keep the typed invariant.** -/
theorem tauStar_inv {t t' : TState} (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g)
    t t') (hi : Inv t) : Inv t' := by
  induction h with
  | refl => exact hi
  | tail _ ht ih => exact tau_inv ih ht

/-- **A typed state is the undefined behaviour of a local step only at a signed division.** -/
theorem localUb_div {t : TState} (hi : Inv t) (hu : LocalUb L g t) : t.pc = 59 ∨ t.pc = 182 := by
  obtain ⟨⟨f, hout⟩, hloc⟩ := hu
  have hf := hi.2.2.1
  rcases hloc with hfl | ⟨ins, hc, hl, hex⟩
  · exact absurd hf hfl
  · by_contra hne
    have hpart : partialPc t.pc = false := by
      simp only [partialPc, hex, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      omega
    obtain ⟨⟨b, hg⟩, -, -, hok⟩ := local_step (L := L) (g := g) hi hc hl
    unfold out at hout
    rw [hf, hc] at hout
    simp only [hg] at hout
    cases b with
    | false => cases hout
    | true =>
      obtain ⟨t1, he⟩ := hok hg hpart
      simp only [hl, ↓reduceIte, he] at hout
      cases hout

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict

end
end

/-! ## Ref.PrologueValsV5Base -/

section

public section

/-! # The prologue's value machine over its control machine (pure V5)

`Ref.PrologueVals.machine` lies over the native control machine `Ref.Prologue.machine`
(`over`, `erases`): same sites, invariants and guards, and the concrete states of a value state
are the control machine's plus the data predicate `DataAt`. Its step obligations then follow from
the control machine's and a data step at each state (`SiteMachine.Over.stepAt`).

This file holds the tools of the data steps:

* `dataStep_of`: a data step from a state that the event's continuation reaches by local steps,
  at which the successor's data facts hold, and from which no local instruction writes them;
* `region_tags`: every data register is written once by a local instruction of the prologue, at
  `tagPc` (`writers_tag`), so the code from any later position keeps it;
* `dataStep_carry`: the data step of a site whose event and code write none of its data facts and
  whose successors keep only facts it has (`carrySite`, checked on the code by `carry_all`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals
open PTX PTX.Proof PTX.EventFrame PTX.V5 PTX.V5.Core
open Proof.Prologue Proof.Prologue.Data Ref.Prologue

noncomputable section

variable {Q : Params} {L : Launch} {g : Nat} {w : Value}

/-! ## The value machine over the control machine -/

theorem succ_split {d d' : Data.D} {e : Event} (h : succ Q L g d e = some (some d')) :
    ∃ c, Ref.Prologue.next Q L g d.c e = some (some c) ∧ d' = ⟨c, record d e⟩ := by
  unfold succ at h
  cases hn : Ref.Prologue.next Q L g d.c e with
  | none => rw [hn] at h; cases h
  | some o => cases o <;> simp_all

/-- **The value machine lies over the control machine.** -/
theorem over (Q : Params) (L : Launch) (g : Nat) (w : Value) :
    SiteMachine.Over (machine Q L g w) (Ref.Prologue.machine Q L g w) Data.D.c
      (DataAt Q L g) where
  pc _ := rfl
  inv _ := Iff.rfl
  atD _ _ := Iff.rfl
  guard _ _ h := h
  next h := by
    obtain ⟨c, hn, rfl⟩ := succ_split h
    exact hn
  stop := by
    intro d e h
    change (Ref.Prologue.next Q L g d.c e).map _ = _ at h
    cases hn : Ref.Prologue.next Q L g d.c e with
    | none => exact hn
    | some o => rw [hn] at h; cases o <;> cases h

/-- **The value machine erases to the control machine.** -/
theorem erases (Q : Params) (L : Launch) (g : Nat) (w : Value) :
    SiteMachine.Erases (machine Q L g w) (Ref.Prologue.machine Q L g w) Data.D.c :=
  (over Q L g w).erases rfl

/-! ## Data steps from a reached state -/

/-- **The data step of a value state, on a concrete state of the control successor**: the
successor's data facts hold there, or the event's continuation reaches the undefined behaviour of
a local step. -/
@[expose] def DataStepS (Q : Params) (L : Launch) (g : Nat) (w : Value) (d : Data.D) : Prop :=
  ∀ {t e u d' t'} ins, (machine Q L g w).AtD d t → inv L g d.c →
    kernel.code[Site.pc d.c.site]? = some ins →
    Fires (Site.pc d.c.site) (eventTmpl Assumptions.all L g t ins.op) e (some u) →
    succ Q L g d e = some (some d') →
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
    Stops kernel Assumptions.all L g t' → Ref.Prologue.AtD Q L g w d'.c t' → inv L g d'.c →
    DataAt Q L g d' t' ∨
      ∃ s, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s ∧ LocalUb L g s

/-- **A data step from a reached state**: after a followed event, the continuation reaches by local
steps (or undefined behaviour) a state where the successor's data facts hold, from whose position
`lo` on no local instruction writes them. -/
theorem dataStep_of {d : Data.D}
    (h : ∀ {t e u d'} ins, (machine Q L g w).AtD d t → inv L g d.c →
      kernel.code[Site.pc d.c.site]? = some ins →
      Fires (Site.pc d.c.site) (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      succ Q L g d e = some (some d') →
      ∃ lo, 27 ≤ lo ∧ regionB kernel lo 574 ((tags d'.c.site).map Tag.reg) = true ∧
        Reach L g u (fun t1 => lo ≤ t1.pc ∧ t1.pc ≤ 574 ∧ DataAt Q L g d' t1)) :
    DataStepS Q L g w d := by
  intro t e u d' t' ins ha hi hc hf hn hr hs _ _
  obtain ⟨lo, hlo, hB, t1, h1, hP | hub⟩ := h ins ha hi hc hf hn
  · refine .inl ?_
    rcases rtg_tau_total h1 hr with h2 | h2
    · have hfr := region_frame rulesFrame hB (fun pc a b => segFree_range (by omega) b) h2
        hP.1 hP.2.1
      intro τ hτ
      rw [hfr τ.reg (List.mem_map_of_mem hτ)]
      exact hP.2.2 τ hτ
    · rcases Relation.ReflTransGen.cases_head h2 with rfl | ⟨x, hx, -⟩
      · exact hP.2.2
      · exact absurd hx (not_tau_of_stops hs)
  · exact .inr ⟨t1, h1, hub⟩

/-! ## The positions of the data registers' writers -/

/-- The position of the local instruction that writes the register of a fact (none for the
launch constants). -/
@[expose] def tagPc : Tag → Nat
  | .oy => 198 | .ox => 200
  | .row b h => [[199, 221], [242, 263], [284, 305]].getD b [] |>.getD h 0
  | .col b h => [[210, 216], [252, 258], [294, 300]].getD b [] |>.getD h 0
  | .zero => 386 | .qh k => 387 + 2 * k.val | .qw i k => 522 + 6 * i.val + k.val
  | _ => 0

/-- Every data fact. -/
@[expose] def allTags : List Tag :=
  [.scale, .stride, .rows, .cols, .oy, .ox] ++ (List.finRange 3).flatMap fun b =>
    (List.finRange 2).flatMap fun h => [.row b h, .col b h]
  ++ [.zero] ++ (List.finRange 64).map .qh ++
    (List.finRange 8).flatMap fun i => (List.finRange 4).map (.qw i)

theorem mem_allTags (τ : Tag) : τ ∈ allTags := by
  cases τ <;> simp [allTags]

/-- **Each data register is written once** in the prologue, by the local instruction at the
position of its fact. -/
theorem writers_tag : scanL (instrOk 574) slice 27 = true ∧
    allTags.all (fun τ => (writersL τ.reg slice 27).all (· == tagPc τ)) = true := by
  decide +kernel

/-- **No local instruction from `lo` on writes a fact defined before `lo`.** -/
theorem region_tags {T : List Tag} {lo : Nat} (h0 : 27 ≤ lo) (h : ∀ τ ∈ T, tagPc τ < lo) :
    regionB kernel lo 574 (T.map Tag.reg) = true := by
  refine regionB_of_scan (lo0 := 27) h0 writers_tag.1 fun r hr' pc hpc => ?_
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hr'
  have h1 := List.all_eq_true.mp writers_tag.2 τ (mem_allTags τ)
  have h2 := beq_iff_eq.mp (List.all_eq_true.mp h1 pc hpc)
  have := h τ hτ
  omega

/-- The data facts of a site are written before it. -/
theorem tags_pc : ∀ s, (tags s).all (fun τ => Nat.blt (tagPc τ) (Site.pc s)) = true := by
  intro s
  cases s <;> repeat' (rename_i j; revert j)
  all_goals decide +kernel

theorem pc_ge : ∀ s, 27 ≤ Site.pc s := by
  intro s
  cases s <;> repeat' (rename_i j; revert j)
  all_goals decide +kernel

theorem tag_before {s : Site} {τ : Tag} (h : τ ∈ tags s) : tagPc τ < Site.pc s :=
  Nat.blt_eq.mp (List.all_eq_true.mp (tags_pc s) τ h)

/-! ## Where a data site goes next -/

/-- A site without data facts but the scale. -/
@[expose] def Bare (s : Site) : Prop := tags s = [.scale]

instance : DecidablePred Bare := fun s => inferInstanceAs (Decidable (tags s = [.scale]))

@[expose] def qSites : List Site := [.ldq 0, .ldq 16, .ldq 32, .ldq 48, .stq 0 0]

/-- The sites after the copy of `(b, j)`. -/
@[expose] def afterC (b : Fin 3) : Fin 4 → List Site
  | 0 => [.pb b 2] | 1 => [.lb b 1] | 2 => [.pb b 4]
  | 3 => (if h : b.val + 1 < 3 then [.pb ⟨b.val + 1, h⟩ 0] else []) ++ qSites

/-- The sites a control step from a data site may reach. -/
@[expose] def succs : Site → List Site
  | .sMax => [.ld 0] | .ld 0 => [.ld 1] | .ld 1 => [.ld 2] | .ld 2 => [.el 0]
  | .el i => [.init i, afterInit i] | .init i => [afterInit i]
  | .fnc0 => [.bar2] | .bar2 => .pb 0 0 :: qSites
  | .pb b 0 => [.arr b, .lb b 0] | .pb b 1 => [.psh b] | .pb b 2 => [.pel b 1]
  | .pb b 3 => [.pel b 2] | .pb b 4 => [.pel b 3] | .arr b => [.lb b 0]
  | .lb b 0 => [.pb b 1] | .lb b 1 => [.pb b 3] | .psh b => [.pel b 0]
  | .pel b j => .ptc b j :: afterC b j | .ptc b j => afterC b j
  | .ldq j => (if h : j.val + 1 < 64 then [.ldq ⟨_, h⟩] else []) ++ qSites
  | .stq i j => [Ref.Prologue.afterStore i j]
  | _ => []

theorem query_mem (d : Control.D) (tid n : Nat) : querySite tid d n ∈ qSites := by
  unfold querySite; split_ifs <;> simp [qSites]

private theorem copy_mem (d : Control.D) (tid n : Nat) (b : Fin 3) (j : Fin 4) :
    afterCopy d tid n b j ∈ afterC b j := by
  fin_cases j <;> simp only [afterCopy, afterC] <;> try simp
  split_ifs <;> simp [query_mem, *]

private theorem copy_pel (d : Control.D) (tid n : Nat) (b : Fin 3) (j : Fin 4) :
    afterCopy d tid n b j ∈ succs (.pel b j) := List.mem_cons_of_mem _ (copy_mem d tid n b j)

private theorem copy_ptc (d : Control.D) (tid n : Nat) (b : Fin 3) (j : Fin 4) :
    afterCopy d tid n b j ∈ succs (.ptc b j) := copy_mem d tid n b j

set_option hygiene false in
local macro "go_site" : tactic => `(tactic| (
  simp only [Ref.Prologue.next, hs] at h
  obtain rfl := Option.some.inj (Option.some.inj h)
  refine ⟨?_, fun _ => rfl⟩
  (try split_ifs) <;> first | exact copy_pel .. | exact copy_ptc .. |
    simp [succs, afterC, qSites, afterInit]))

set_option hygiene false in
local macro "kind_site" : tactic => `(tactic| (
  simp only [Ref.Prologue.next, hs] at h
  split at h
  · obtain rfl := Option.some.inj (Option.some.inj h)
    refine ⟨?_, fun _ => rfl⟩
    (try split_ifs) <;> first | exact copy_pel .. | exact copy_ptc .. |
      simp [succs, afterC, qSites, afterInit]
  · cases h))

/-- **The successor of a data site** is one of `succs`; only the shuffle changes the broadcast. -/
theorem next_succ (Q : Params) (L : Launch) (g : Nat) {d c : Control.D} {e : Event}
    (hb : ¬ Bare d.site) (h : Ref.Prologue.next Q L g d e = some (some c)) :
    c.site ∈ succs d.site ∧ ((∀ b, d.site ≠ .psh b) → c.broadcast = d.broadcast) := by
  rw [Bare] at hb
  cases hs : d.site <;> rw [hs] at hb <;>
    try (exfalso; apply hb; simp [tags, pos, early, oldTags, qTags]; done)
  case sMax => go_site
  case ld k => fin_cases k <;> kind_site
  case el i => kind_site
  case init i => go_site
  case fnc0 => go_site
  case bar2 =>
    simp only [Ref.Prologue.next, hs] at h
    obtain rfl := Option.some.inj (Option.some.inj h)
    refine ⟨?_, fun _ => rfl⟩
    split_ifs <;> simp [succs, query_mem]
  case pb b j => fin_cases j <;> go_site
  case arr b => go_site
  case lb b h' => fin_cases h' <;> go_site
  case psh b =>
    simp only [Ref.Prologue.next, hs] at h
    obtain rfl := Option.some.inj (Option.some.inj h)
    exact ⟨by simp [succs], fun hn => absurd rfl (hn b)⟩
  case pel b j => kind_site
  case ptc b j => go_site
  case ldq j =>
    simp only [Ref.Prologue.next, hs] at h
    obtain rfl := Option.some.inj (Option.some.inj h)
    refine ⟨?_, fun _ => rfl⟩
    unfold afterQuery
    split_ifs
    · exact List.mem_append_right _ (query_mem ..)
    · simp [succs, *]
    · simp [succs, qSites]
  case stq i j =>
    simp only [Ref.Prologue.next, hs] at h
    obtain rfl := Option.some.inj (Option.some.inj h)
    exact ⟨by simp [succs], fun _ => rfl⟩

theorem query_tags : ∀ i j, Tag.qw i 3 ∈ tags (.stq i j) := by decide +kernel

set_option hygiene false in
local macro "bare_site" : tactic => `(tactic| (
  simp only [Ref.Prologue.next, hs] at h
  obtain rfl := Option.some.inj (Option.some.inj h)
  simp [Bare, tags, pos, early, oldTags, qTags]))

/-- **The sites without data facts stay among themselves.** -/
theorem bare_next (Q : Params) (L : Launch) (g : Nat) {d c : Control.D} {e : Event}
    (hb : Bare d.site) (h : Ref.Prologue.next Q L g d e = some (some c)) : Bare c.site := by
  have hb' := hb
  rw [Bare] at hb'
  cases hs : d.site <;> rw [hs] at hb' <;>
    try (exfalso; revert hb'; simp [tags, pos, early, oldTags, qTags]; done)
  case stq i j => have := query_tags i j; rw [hb'] at this; simp at this
  case st9 j => fin_cases j <;> bare_site
  case exit => simp [Ref.Prologue.next, hs] at h
  all_goals bare_site

/-! ## Carried data facts -/

/-- The sites that compute a data fact of their successor. -/
@[expose] def compute : Site → Bool
  | .lb _ _ => true
  | .pel _ 0 | .pel _ 1 => true
  | _ => false

/-- The sites whose successors may be query sites, and the query sites that compute a fact. -/
@[expose] def qside : Site → Bool
  | .bar2 | .pel _ 3 | .ptc _ 3 | .ldq _ | .stq _ 3 => true
  | _ => false

/-- The sites whose successors' data facts are among their own. -/
@[expose] def carrySite (s : Site) : Bool := !compute s && !qside s && s != .exit

/-- The check of one carry site: its successors' facts are among its own, its facts are written
before it, and its event writes none of them. -/
@[expose] def carryOk (s : Site) : Bool :=
  (succs s).all (fun s' => (tags s').all (· ∈ tags s)) && Nat.blt (Site.pc s) 574 &&
    (match kernel.code[Site.pc s]? with
      | some ins => (tags s).all fun τ => !(eventWrites ins.op).contains τ.reg
      | none => false)

theorem carry_all : ∀ s, carrySite s = true → carryOk s = true := by
  intro s
  cases s <;> repeat' (rename_i j; revert j)
  all_goals decide +kernel

theorem old_noq : ∀ s, (∀ k, Tag.qh k ∉ oldTags s) ∧ ∀ i k, Tag.qw i k ∉ oldTags s := by
  intro s
  cases s <;> repeat' (rename_i j; revert j)
  all_goals decide +kernel

theorem record_keep {d : Data.D} {e : Event} (h : ∀ b h', d.c.site ≠ .lb b h')
    (h' : ∀ j, d.c.site ≠ .ldq j) : record d e = d.v := by
  unfold record
  split
  · rename_i heq _
    exact absurd heq (h _ _)
  · rename_i heq _
    exact absurd heq (h' _)
  · rfl

theorem col_psh : ∀ b b' h, Tag.col b h ∉ tags (.psh b') := by decide +kernel

/-- **The facts of a carry site's successor are among its own, with the same values.** -/
theorem carry_sub {d d' : Data.D} {e : Event} (hs : carrySite d.c.site = true)
    (h : succ Q L g d e = some (some d')) :
    ∀ τ ∈ tags d'.c.site, τ ∈ tags d.c.site ∧ tval Q L g d' τ = tval Q L g d τ := by
  obtain ⟨c, hn, rfl⟩ := succ_split h
  have hc := carry_all _ hs
  simp only [carrySite, Bool.and_eq_true, Bool.not_eq_true'] at hs
  have hl : ∀ b h', d.c.site ≠ .lb b h' := fun b h' e => by simp_all [compute]
  have hq : ∀ j, d.c.site ≠ .ldq j := fun j e => by simp_all [compute, qside]
  have hsub : ∀ τ ∈ tags c.site, τ ∈ tags d.c.site ∧
      (¬ Bare d.c.site → (∀ b, d.c.site ≠ .psh b) → c.broadcast = d.c.broadcast) := by
    by_cases hb : Bare d.c.site
    · intro τ hτ
      have := bare_next Q L g hb hn
      simp only [Bare] at hb this
      rw [this] at hτ
      rw [hb]
      exact ⟨hτ, fun h' => absurd hb h'⟩
    · obtain ⟨hm, hbc⟩ := next_succ Q L g hb hn
      simp only [carryOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
      exact fun τ hτ => ⟨hc.1.1 _ hm τ hτ, fun _ => hbc⟩
  intro τ hτ
  obtain ⟨hτ', hbc⟩ := hsub τ hτ
  refine ⟨hτ', ?_⟩
  rw [record_keep hl hq]
  cases τ with
  | col b' h' =>
    have hnb : ¬ Bare d.c.site := fun hb => by simp only [Bare] at hb; rw [hb] at hτ'; simp at hτ'
    have : ∀ b, d.c.site ≠ .psh b := fun b hp => col_psh b' b h' (hp ▸ hτ')
    simp [tval, hbc hnb this]
  | qh _ | qw _ _ =>
    obtain ⟨i, j, hst⟩ : ∃ i j, d.c.site = .stq i j := by
      have hm : _ ∈ qTags d.c.site := (List.mem_append.mp hτ').resolve_left (by
        have := old_noq d.c.site; intro h; first | exact this.1 _ h | exact this.2 _ _ h)
      revert hm hs; cases d.c.site <;> simp [qside, qTags]
    simp only [Ref.Prologue.next, hst, Option.some.injEq] at hn
    have eq : ∀ t grp, queryOn t grp c = queryOn t grp d.c := fun t grp => by rw [← hn]; rfl
    simp [tval, qv, eq]
  | _ => rfl

/-- The event of a state writes none of `R` and leaves the thread at its position or the next. -/
theorem event_keep {t u : TState} {e : Event} {ins : Instr} {pc : Nat} (hpc : t.pc = pc)
    (h1 : 27 ≤ pc) (h2 : pc ≤ 574)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e (some u)) :
    (u.pc = pc ∨ u.pc = pc + 1) ∧ ∀ r, r ∉ eventWrites ins.op → u.regs r = t.regs r := by
  have hloc : ∀ op u, execLocalA Assumptions.all L g t op = .ok u → LocalFrame op t u :=
    fun op u h => execLocalA_frame rulesFrame h (segFree_range (hpc ▸ h1) (hpc ▸ h2))
  rw [← hpc] at hf ⊢
  exact ⟨callbackFrame_fires (eventTmpl_return_frame_at hloc) hf,
    callbackFrame_fires (eventTmpl_kept_at hloc) hf⟩

/-- **The data step of a carry site**, whatever the kind of its event. -/
theorem dataStep_carry (d : Data.D) (hs : carrySite d.c.site = true) :
    DataStepS Q L g w d := by
  have hc := carry_all _ hs
  simp only [carryOk, Bool.and_eq_true] at hc
  obtain ⟨⟨-, hlt⟩, hev⟩ := hc
  have hlt' := Nat.blt_eq.mp hlt
  have h27 := pc_ge d.c.site
  apply dataStep_of
  intro t e u d' ins ha _ hcode hf hn
  rw [hcode] at hev
  obtain ⟨hup, hkept⟩ := event_keep (atD_pc ha.1) h27 hlt'.le hf
  have hsub := carry_sub hs hn
  refine ⟨Site.pc d.c.site, h27, region_tags h27 fun τ hτ => tag_before (hsub τ hτ).1,
    reach_here ⟨by omega, by omega, fun τ hτ => ?_⟩⟩
  obtain ⟨hτ', hv⟩ := hsub τ hτ
  rw [hv, hkept τ.reg (by simpa using List.all_eq_true.mp hev τ hτ')]
  exact ha.2 τ hτ'

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals

end

end

/-! ## Ref.PrologueStrictV5Post -/

section

public section

/-! # The strict post of a prologue site (pure V5)

A site's post-event obligation (`Ref.Prologue.Post`) reaches the successor's concrete states or
the undefined behaviour of a local step. From a post-event state of the typed invariant (`Inv`)
the latter is only a failing signed division (`localUb_div`). The local steps move forward
(`tau_lt`), one position at a time before the first branch (`tau_succ`), and stop at the
unguarded events of pcs 41 and 180 (`stay41`, `stay180`); so a post-event state outside the walks
from 41 to 59 and from 180 to 182 never reaches a division (`noDiv`). `post_strict`: a site's step
then reaches the successor's concrete state, which satisfies the invariant. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Ref.Prologue (LocalUb Reach)
open Proof.Prologue
open Proof.Prologue.Control (D)

noncomputable section

variable {Q : Params} {L : Launch} {g : Nat} {w : Value}

/-- A local step: a skipped guard, or a local instruction that runs. -/
theorem tau_cases {t t' : TState} (ht : Tau kernel Assumptions.all L g t t') :
    ∃ ins, kernel.code[t.pc]? = some ins ∧ t.fault = none ∧
      ((guardHolds t ins.guard = .ok false ∧ t' = skip t) ∨
        (ins.op.isLocal = true ∧ execLocalA Assumptions.all L g t ins.op = .ok t')) := by
  unfold Tau out at ht
  cases hf : t.fault with
  | some f => rw [hf] at ht; cases ht
  | none =>
    rw [hf] at ht
    cases hc : kernel.code[t.pc]? with
    | none => rw [hc] at ht; cases ht
    | some ins =>
      rw [hc] at ht
      simp only at ht
      refine ⟨ins, rfl, rfl, ?_⟩
      cases hg : guardHolds t ins.guard with
      | error f => rw [hg] at ht; cases ht
      | ok b =>
        rw [hg] at ht
        cases b with
        | false => injection ht with ht; exact .inl ⟨rfl, ht.symm⟩
        | true =>
          by_cases hl : ins.op.isLocal = true
          · simp only [hl, ↓reduceIte] at ht
            cases he : execLocalA Assumptions.all L g t ins.op with
            | error f => rw [he] at ht; cases ht
            | ok t1 => rw [he] at ht; injection ht with ht; exact .inr ⟨hl, ht ▸ rfl⟩
          · simp only [hl, Bool.false_eq_true, ↓reduceIte] at ht; cases ht

/-- No local step from an unguarded event. -/
theorem no_tau_event {t t' : TState} {ins : Instr} (hc : kernel.code[t.pc]? = some ins)
    (hg : ins.guard = none) (hl : ins.op.isLocal = false) :
    ¬ Tau kernel Assumptions.all L g t t' := by
  intro ht
  obtain ⟨ins', hc', -, h⟩ := tau_cases ht
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  rcases h with ⟨hg', -⟩ | ⟨hl', -⟩
  · rw [hg] at hg'; simp [guardHolds, pure, Except.pure] at hg'
  · rw [hl] at hl'; cases hl'

/-- The branches of the prologue jump forward, and none is before pc 189. -/
@[expose] def braOk (pc : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨_, .bra tgt _⟩ => Nat.blt pc tgt && Nat.ble 189 pc
  | _ => true

theorem braOk_all : (List.range' 27 547).all braOk = true := by decide +kernel

/-- The result of a non-branch local instruction is at the next position. -/
theorem tau_local_pc {t t' : TState} {ins : Instr} (hi : Inv t)
    (hc : kernel.code[t.pc]? = some ins) (hl : ins.op.isLocal = true)
    (he : execLocalA Assumptions.all L g t ins.op = .ok t') :
    t'.pc = t.pc + 1 ∨ ∃ tgt u, ins.op = .bra tgt u ∧ t'.pc = tgt ∧ t.pc < tgt ∧ 189 ≤ t.pc := by
  obtain ⟨h27, h573, hf, hty⟩ := hi
  have hok := okAt_of h27 h573
  have hb := List.all_eq_true.mp braOk_all t.pc (List.mem_range'_1.mpr ⟨h27, by omega⟩)
  unfold okAt at hok
  unfold braOk at hb
  rw [hc] at hok hb
  simp only [hl, ↓reduceIte, Bool.and_eq_true] at hok
  obtain ⟨⟨hpl, -⟩, hop⟩ := hok
  have hA : execLocalA Assumptions.all L g t ins.op = execLocal L g t ins.op := by
    simp only [Ref.Prologue.plainAt, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hpl
    exact Ref.Prologue.execLocalA_plain hpl.1 hpl.2
  rw [hA] at he
  obtain ⟨gd, op⟩ := ins
  simp only at hop he hb ⊢
  split at hop
  · rename_i _ tgt uni
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hb
    have : execLocal L g t (.bra tgt uni) = .ok { t with pc := tgt } := rfl
    rw [this] at he
    obtain rfl := (Except.ok.inj he)
    exact .inr ⟨tgt, uni, rfl, rfl, hb.1, hb.2⟩
  · cases hop
  · simp only [Bool.and_eq_true] at hop
    obtain ⟨-, hm⟩ := hop
    left
    split at hm
    · rename_i env' ws hs
      split at hs
      · exact (exactStep_sound hs he hf hty).1
      · obtain ⟨t2, he2, hpc, -⟩ := stepL_sound (L := L) (g := g) hs hf hty
        rw [he] at he2
        obtain rfl := Except.ok.inj he2
        exact hpc
    · cases hm

/-- **Local steps move forward**, one position at a time before pc 189. -/
theorem tau_lt {t t' : TState} (hi : Inv t) (ht : Tau kernel Assumptions.all L g t t') :
    t.pc < t'.pc ∧ (t.pc < 189 → t'.pc = t.pc + 1) := by
  obtain ⟨ins, hc, -, h⟩ := tau_cases ht
  rcases h with ⟨-, rfl⟩ | ⟨hl, he⟩
  · exact ⟨by simp [skip], fun _ => by simp [skip]⟩
  · rcases tau_local_pc hi hc hl he with h | ⟨tgt, u, -, h1, h2, h3⟩
    · exact ⟨by omega, fun _ => h⟩
    · exact ⟨by omega, fun h => by omega⟩

theorem code41 : ∃ ins, kernel.code[41]? = some ins ∧ ins.guard = none ∧
    ins.op.isLocal = false := ⟨_, Cert.Shard0.code_load_3, rfl, rfl⟩

theorem code180 : ∃ ins, kernel.code[180]? = some ins ∧ ins.guard = none ∧
    ins.op.isLocal = false := ⟨_, Cert.Shard0.code_bar_2, rfl, rfl⟩

/-- Local steps from a position at most `b` stay at most `b`, when `b` is an unguarded event
before the first branch. -/
theorem stay_le {b : Nat} (hb : ∃ ins, kernel.code[b]? = some ins ∧ ins.guard = none ∧
    ins.op.isLocal = false) (h189 : b < 189) {u s : TState}
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s) (hi : Inv u)
    (hu : u.pc ≤ b) : s.pc ≤ b := by
  induction h with
  | refl => exact hu
  | tail hr ht ih =>
    rename_i x y
    have hx := ih
    have hix := tauStar_inv hr hi
    rcases Nat.eq_or_lt_of_le hx with heq | hlt
    · obtain ⟨ins, hc, hg, hl⟩ := hb
      exact absurd ht (no_tau_event (heq ▸ hc) hg hl)
    · have := (tau_lt hix ht).2 (by omega)
      omega

/-- Local steps never decrease the position. -/
theorem tauStar_le {u s : TState} (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s)
    (hi : Inv u) : u.pc ≤ s.pc := by
  induction h with
  | refl => exact le_rfl
  | tail hr ht ih => exact le_trans ih (tau_lt (tauStar_inv hr hi) ht).1.le

/-- **A post-event state outside the walks to the divisions never reaches one.** -/
theorem noDiv {u s : TState} (hi : Inv u)
    (hu : u.pc ≤ 41 ∨ (60 ≤ u.pc ∧ u.pc ≤ 180) ∨ 183 ≤ u.pc)
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s) :
    s.pc ≠ 59 ∧ s.pc ≠ 182 := by
  have hle := tauStar_le h hi
  rcases hu with hu | ⟨h1, h2⟩ | hu
  · have := stay_le code41 (by decide) h hi hu; omega
  · have := stay_le code180 (by decide) h hi h2; omega
  · omega

/-- **The strict post of a site**: from a post-event state of the invariant whose local steps
never fail at a division, the site's step reaches its successor's concrete state, which satisfies
the invariant (or it gives up, or it is dead). -/
theorem post_strict {d : D} {ins : Instr} {t u : TState} {e : Event}
    (hpost : Ref.Prologue.Post Q L g w d ins) (hat : Ref.Prologue.AtD Q L g w d t)
    (hinv : Ref.Prologue.inv L g d)
    (hf : Fires (Site.pc d.site) (eventTmpl Assumptions.all L g t ins.op) e (some u))
    (hu : Inv u)
    (hdiv : ∀ s, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s → Inv s →
      (s.pc = 59 ∨ s.pc = 182) → ¬ LocalUb L g s) :
    Ref.Prologue.next Q L g d e = some none ∨
    (∃ d' t', Ref.Prologue.next Q L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
      Ref.Prologue.AtD Q L g w d' t' ∧ Ref.Prologue.inv L g d' ∧ Inv t') ∨
    (Ref.Prologue.next Q L g d e = none ∧ UbEnd kernel Assumptions.all L g u) := by
  rcases hpost hat hinv hf with hn | ⟨d', hn, t', hr, hp | hub⟩ | hd
  · exact .inl hn
  · exact .inr (.inl ⟨d', t', hn, hr, hp.1, hp.2, tauStar_inv hr hu⟩)
  · have hi' := tauStar_inv hr hu
    exact absurd hub (hdiv t' hr hi' (localUb_div hi' hub))
  · exact .inr (.inr hd)


/-! ## The invariant after an event -/

theorem lookup_filter {env : List (Nat × VTag)} {q : Nat → Bool} {r : Nat} {tg : VTag}
    (h : (env.filter fun e => q e.1).lookup r = some tg) : env.lookup r = some tg ∧ q r = true := by
  induction env with
  | nil => simp at h
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    by_cases hq : q a = true
    · simp only [List.filter_cons, hq, ↓reduceIte] at h
      by_cases hra : r = a
      · subst hra
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
        subst h
        simp [List.lookup, hq]
      · have hb : (r == a) = false := beq_false_of_ne hra
        simp only [List.lookup, hb] at h ⊢
        exact ih h
    · simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := ih h
      have hra : r ≠ a := fun hra => hq (hra ▸ h2)
      have hb : (r == a) = false := beq_false_of_ne hra
      simp only [List.lookup, hb]
      exact ⟨h1, h2⟩

/-- **The tags after an event** from the kept registers and the tags of its writes. -/
theorem evAfter_typed {env : List (Nat × VTag)} {op : Op} {t u : TState}
    (hk : ∀ r, r ∉ EventFrame.eventWrites op → u.regs r = t.regs r)
    (hw : ∀ r tg, (evTags op).lookup r = some tg → ∃ v, u.regs r = some v ∧ tg.sat v)
    (ht : EnvTyped env t) : EnvTyped (evAfter env op) u := by
  intro r tg hl
  unfold evAfter at hl
  rw [List.lookup_append] at hl
  cases he : (evTags op).lookup r with
  | some tg' =>
    rw [he] at hl
    obtain rfl := Option.some.inj hl
    exact hw r tg' he
  | none =>
    rw [he, Option.none_or] at hl
    obtain ⟨h1, h2⟩ :=
      lookup_filter (q := fun r => !(EventFrame.eventWrites op).contains r) hl
    have hnw : r ∉ EventFrame.eventWrites op := by simpa using h2
    obtain ⟨v, hv, hs⟩ := ht r tg h1
    exact ⟨v, (hk r hnw).trans hv, hs⟩

/-- **The invariant after an event that advances.** -/
theorem inv_post {t u : TState} {ins : Instr} (hi : Inv t) (hc : kernel.code[t.pc]? = some ins)
    (hl : ins.op.isLocal = false) (h573 : t.pc ≠ 573) (hpc : u.pc = t.pc + 1)
    (hf : u.fault = none) (hk : ∀ r, r ∉ EventFrame.eventWrites ins.op → u.regs r = t.regs r)
    (hw : ∀ r tg, (evTags ins.op).lookup r = some tg → ∃ v, u.regs r = some v ∧ tg.sat v) :
    Inv u := by
  obtain ⟨h27, hle, -, hty⟩ := hi
  have hok := okAt_of h27 hle
  unfold okAt at hok
  rw [hc] at hok
  simp only [hl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hok
  rcases hok.2 with h | he
  · exact absurd h h573
  · exact ⟨by omega, by omega, hf, hpc ▸ envEntails_sound he (evAfter_typed hk hw hty)⟩

/-- **The invariant after an event that stays** (a vector store's element) and writes nothing. -/
theorem inv_stay {t u : TState} (hi : Inv t) (hpc : u.pc = t.pc) (hf : u.fault = none)
    (hr : u.regs = t.regs) : Inv u := by
  obtain ⟨h27, hle, -, hty⟩ := hi
  refine ⟨hpc ▸ h27, hpc ▸ hle, hf, ?_⟩
  rw [hpc]
  intro r tg hl
  rw [hr]
  exact hty r tg hl

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict

end
end

/-! ## Ref.PrologueValsV5Pre -/

section

public section

/-! # The prologue's value machine: the data steps of the preload (pure V5)

The sites of a preload block that compute a data fact of their successor:

* the block-table load `(b, h)` (`Site.lb b h`) returns the page word; the code after it computes
  the row of the page (`mad.lo`, the word times the page stride plus the head's row offset) and,
  after the first load of block 0, the head's row and column offsets (`dataStep_lb`);
* the elections of the first two copies of block `b` (`Site.pel b 0`, `Site.pel b 1`) are followed
  by the columns of the two half tiles (the broadcast bit times 64 plus the head's column offset,
  plus 128 for the second half, `dataStep_pel`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert
open Proof.Prologue Proof.Prologue.Data Ref.Prologue

noncomputable section
set_option maxRecDepth 65536

variable {Q : Params} {L : Launch} {g : Nat} {w : Value}

/-! ## Arithmetic of the computed words -/

theorem u32_of_mod {x y : Nat} (h : x % 2 ^ 32 = y % 2 ^ 32) : u32 x = u32 y := by
  simp only [u32, h]

theorem mad_mod (A P Y : Nat) :
    (A % 2 ^ 32 * (P % 2 ^ 32) % 2 ^ 64 + Y % 2 ^ 32) % 2 ^ 32 =
      (A % 2 ^ 32 * P + Y) % 2 ^ 32 := by
  have h1 : A % 2 ^ 32 * (P % 2 ^ 32) % 2 ^ 64 ≡ A % 2 ^ 32 * P [MOD 2 ^ 32] :=
    (Nat.mod_mod_of_dvd _ (by decide) : _ ≡ _ [MOD 2 ^ 32]).trans
      ((Nat.mod_modEq P _).mul_left _)
  exact h1.add (Nat.mod_modEq Y _)

/-- `mad.lo.s32 d, a, b, c` on a loaded word and two 32-bit words. -/
theorem ex_madrow {t u : TState} {d a b c : Nat} {v : Value} {P Y : Nat}
    (ha : t.regs a = some v) (hb : t.regs b = some (u32 P)) (hc : t.regs c = some (u32 Y))
    (h : execLocal L g t (.int ⟨.mad .lo, .int .s 32, false, [some d],
      [.reg a, .reg b, .reg c]⟩) = .ok u) :
    u = PTX.next (setReg t d (u32 ((word v).toNat * P + Y))) := by
  have hrule : (Op.int ⟨.mad .lo, .int .s 32, false, [some d],
      [.reg a, .reg b, .reg c]⟩).rule = some .threadInt := rfl
  have hrb : readBits L g t 32 (.reg b) = .ok (truncBits 32 (BitVec.ofNat 64 (P % 2 ^ 32))) := by
    simp [readBits, readReg, hb, u32, b32, bind, Except.bind, pure, Except.pure]
  have hrc : readBits L g t 32 (.reg c) = .ok (truncBits 32 (BitVec.ofNat 64 (Y % 2 ^ 32))) := by
    simp [readBits, readReg, hc, u32, b32, bind, Except.bind, pure, Except.pure]
  cases hx : bitsOf v with
  | none =>
    obtain ⟨f, hf⟩ := readBits_bitsOf_none (L := L) (g := g) (w := 32) ha hx
    simp only [execLocal, hrule, execInt, hf, bind, Except.bind, DType.width] at h
    cases h
  | some x =>
    have hr := readBits_bitsOf (L := L) (g := g) (w := 32) ha hx
    simp only [execLocal, hrule, execInt, DType.width, hr, hrb, hrc, bind, Except.bind, pure,
      Except.pure, Except.ok.injEq] at h
    subst h
    simp only [word, hx, Option.getD_some, u32, b32]
    congr 3
    apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_add]
    have e1 : ∀ n, n % 2 ^ 32 % 2 ^ 64 = n % 2 ^ 32 := fun n =>
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))
    have e2 : ∀ n, n % 2 ^ 64 % 2 ^ 32 = n % 2 ^ 32 := fun n =>
      Nat.mod_mod_of_dvd n (by decide)
    simp only [e1, e2, Nat.mod_mod]
    exact mad_mod _ _ _

/-- `mul.lo.s32 d, a, c` on two 32-bit words. -/
theorem ex_mul32 {t : TState} {d a c A C : Nat} (ha : t.regs a = some (u32 A))
    (hc : t.regs c = some (u32 C)) :
    execLocal L g t (.int ⟨.mul .lo, .int .s 32, false, [some d], [.reg a, .reg c]⟩) =
      .ok (PTX.next (setReg t d (u32 (A * C)))) := by
  rw [ex_mullo ha hc]
  congr 3
  exact u32_of_mod (by rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod])

/-! ## Data facts through a written state -/

/-- A data register outside an overlay's keys keeps the fact's value. -/
theorem keep_fact {m : List (Nat × Value)} {regs : Nat → Option Value} {τ : Tag} {v : Value}
    (hr : regs τ.reg = some v) (hk : τ.reg ∉ m.map Prod.fst) : toRegsOver m regs τ.reg = some v :=
  (toRegsOver_of_fresh (freshFrom_iff.mpr hk)).trans hr

/-- The values of the data facts other than the rows, columns and query halves depend on the
launch only. -/
theorem tval_congr {d d' : Data.D} {τ : Tag} (hv : d'.v = d.v)
    (hb : d'.c.broadcast = d.c.broadcast) (hq : ∀ t grp, queryOn t grp d'.c = queryOn t grp d.c) :
    tval Q L g d' τ = tval Q L g d τ := by
  cases τ <;> simp [tval, qv, hv, hb, hq]

/-! ## The block-table loads -/

/-- The destination of block-table load `h` of block `k`. -/
@[expose] def lbDst : Fin 3 → Fin 2 → Nat
  | 0, 0 => 681 | 0, 1 => 687 | 1, 0 => 701 | 1, 1 => 707 | 2, 0 => 723 | 2, 1 => 729

private theorem lb_shape (k : Fin 3) (h : Fin 2) :
    ∃ a base, plLbIns k h = ⟨none, .mem a⟩ ∧ a.rule = some .threadAccess ∧
      a.locSpace? = some .global ∧ a.addr.base = .reg base 64 ∧ a.kind = .load ∧
      a.sem = .weak ∧ a.nc = false ∧ a.regs = [lbDst k h] ∧ (Op.mem a).isLocal = false := by
  fin_cases k <;> fin_cases h <;> exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The site after block-table load `h`. -/
@[expose] def afterLb (k : Fin 3) (h : Fin 2) : Site := if h.val = 0 then .pb k 1 else .pb k 3

/-- The local instructions after block-table load `h` of block `k`. -/
private def lbPath : Fin 3 → Fin 2 → List (Nat × Instr)
  | 0, 0 => Cert.Paths0.path_entry_23 | 1, 0 => Cert.Paths0.path_entry_33
  | 2, 0 => Cert.Paths0.path_entry_43 | 0, 1 => Cert.Paths0.path_entry_27
  | 1, 1 => Cert.Paths0.path_entry_37 | 2, 1 => Cert.Paths0.path_entry_47

private theorem lbPath_ok : ∀ (k : Fin 3) (h : Fin 2), checkCodeTable kernel (lbPath k h)
  | 0, 0 => Cert.Paths0.path_entry_23_ok | 1, 0 => Cert.Paths0.path_entry_33_ok
  | 2, 0 => Cert.Paths0.path_entry_43_ok | 0, 1 => Cert.Paths0.path_entry_27_ok
  | 1, 1 => Cert.Paths0.path_entry_37_ok | 2, 1 => Cert.Paths0.path_entry_47_ok

/-- The facts after a block-table load: the row it computes, and facts it carries. -/
private theorem lb_tags : ∀ (k : Fin 3) (h : Fin 2), ∀ τ ∈ tags (afterLb k h),
    τ = .row k h ∨ ((k, h) = (0, 0) ∧ (τ = .oy ∨ τ = .ox)) ∨
      (τ ∈ tags (.lb k h) ∧ τ.reg ≠ lbDst k h ∧ τ.reg ≠ Tag.reg (.row k h) ∧
        ((k, h) = (0, 0) → τ.reg ≠ 494 ∧ τ.reg ≠ 495)) := by
  decide +kernel

private theorem lb_rows : ∀ (k : Fin 3) (h : Fin 2) (k' : Fin 3) (h' : Fin 2),
    Tag.row k' h' ∈ tags (.lb k h) → (k', h') ≠ (k, h) := by
  decide +kernel

private theorem lb_facts : ∀ (k : Fin 3) (h : Fin 2), Tag.stride ∈ tags (.lb k h) ∧
    ((k, h) = (0, 0) → Tag.rows ∈ tags (.lb k h) ∧ Tag.cols ∈ tags (.lb k h)) ∧
    ((k, h) ≠ (0, 0) → Tag.oy ∈ tags (.lb k h)) := by
  decide +kernel

/-- The successor of a block-table load: its word in the record. -/
theorem lb_succ {d d' : Data.D} {k : Fin 3} {h : Fin 2} {acc : Acc} {bs : List (Option Byte)}
    (hs : d.c.site = .lb k h) (hn : succ Q L g d ⟨Site.pc (.lb k h), .rd acc bs⟩ = some (some d')) :
    d'.c = {d.c with site := afterLb k h} ∧
      d'.v = ⟨Function.update d.v.pay k (Function.update (d.v.pay k) h (loadVal bs)), d.v.q⟩ := by
  obtain ⟨c, hc, rfl⟩ := succ_split hn
  obtain ⟨⟨s, a1, a2, a3, a4, a5⟩, vv⟩ := d
  simp only at hs
  subst hs
  refine ⟨?_, by simp [record]⟩
  fin_cases h <;> simp only [Ref.Prologue.next] at hc <;> exact (Option.some.inj
    (Option.some.inj hc)).symm ▸ rfl

/-- The values of the facts a block-table load carries. -/
private theorem lb_tval {d d' : Data.D} {k : Fin 3} {h : Fin 2} {bs : List (Option Byte)}
    (hc : d'.c = {d.c with site := afterLb k h})
    (hv : d'.v = ⟨Function.update d.v.pay k (Function.update (d.v.pay k) h (loadVal bs)), d.v.q⟩)
    {τ : Tag} (hτ : τ ∈ tags (.lb k h)) : tval Q L g d' τ = tval Q L g d τ := by
  cases τ with
  | row k' h' =>
    have hne := lb_rows k h k' h' hτ
    simp only [tval, hv]
    by_cases hk : k' = k
    · subst hk
      have hh : h' ≠ h := fun e => hne (by rw [e])
      simp [Function.update_of_ne hh]
    · simp [Function.update_of_ne hk]
  | col _ _ => simp [tval, hc]
  | qh _ | qw _ _ =>
    have hq : ∀ t grp, queryOn t grp d'.c = queryOn t grp d.c := fun t grp => by rw [hc]; rfl
    simp [tval, qv, hv, hq]
  | _ => rfl

/-- The row a block-table load computes. -/
private theorem lb_row {d d' : Data.D} {k : Fin 3} {h : Fin 2} {bs : List (Option Byte)}
    {v : Value} (hl : loadVal bs = v)
    (hv : d'.v = ⟨Function.update d.v.pay k (Function.update (d.v.pay k) h (loadVal bs)), d.v.q⟩) :
    tval Q L g d' (.row k h) = rowVal Q L g v := by
  simp [tval, hv, hl]

/-- Read a register through an overlay and match the evaluation lemma's operand. -/
local macro "prd" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (pread [$ts,*] <;> try exact rfl))

set_option hygiene false in
/-- Close the facts after a block-table load. -/
local macro "lb_close" : tactic => `(tactic| (
  apply walk_nil
  refine ⟨by dsimp only; decide, by dsimp only; decide, fun τ hτ => ?_⟩
  dsimp only
  rw [hd's] at hτ
  rcases lb_tags _ _ τ hτ with rfl | ⟨hkh, hτo | hτo⟩ | ⟨hτ', hne1, hne2, hne3⟩
  · rw [lb_row hlv hv']
    pread []
    first
      | rfl
      | (simp only [rowVal, Option.some.injEq]
         refine u32_of_mod ?_
         simp only [Nat.add_mod (_ * _), Nat.mul_mod (Q.headRows % _)]
         simp [Nat.mul_mod, Nat.add_mod])
  · first | (cases hkh; done) | (subst hτo; pread []; first | rfl | simp [tval])
  · first | (cases hkh; done) | (subst hτo; pread []; first | rfl | simp [tval])
  · rw [lb_tval hc' hv' hτ']
    refine keep_fact (hD τ hτ') ?_
    simp only [lbDst, Tag.reg, List.getD_cons_zero, List.getD_cons_succ, Fin.isValue,
      Fin.val_zero, Fin.val_one, Nat.reduceMul, Nat.reduceAdd] at hne1 hne2 hne3 ⊢
    simp_all))

/-- **The data step of block-table load `(k, h)`**: the page word, the row it computes and, after
the first load of block 0, the head's row and column offsets. -/
theorem dataStep_lb (k : Fin 3) (h : Fin 2) (d : Data.D) (hs : d.c.site = .lb k h) :
    DataStepS Q L g w d := by
  obtain ⟨mm, base, hins, hr, hl, hb, hk, hsem, hnc, hregs, hloc⟩ := lb_shape k h
  apply dataStep_of
  intro t e u d' ins ha hi hc hf hn
  obtain rfl : ins = ⟨none, .mem mm⟩ := by
    rw [hs, pl_lb_code, hins] at hc; exact (Option.some.inj hc).symm
  change Fires (Site.pc d.c.site) _ _ _ at hf
  rw [hs] at hf
  obtain ⟨acc, bs, rfl, rfl⟩ := load_fires hr hl hb hk hsem hnc hf
  obtain ⟨hc', hv'⟩ := lb_succ hs hn
  have hd's : d'.c.site = afterLb k h := by rw [hc']
  refine ⟨Site.pc (afterLb k h), pc_ge _, region_tags (pc_ge _)
    (fun τ hτ => tag_before (hd's ▸ hτ)), ?_⟩
  obtain ⟨⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr5⟩, hD⟩ := ha
  obtain ⟨⟨s, a1, a2, a3, a4, a5⟩, vv⟩ := d
  simp only at hs
  subst hs
  obtain ⟨pc, regs, cf, sub, acc', fault⟩ := t
  obtain rfl : pc = Site.pc (.lb k h) := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc' = [] := hacc
  obtain rfl : fault = none := hfl
  have h479 : regs 479 = some (u32 (ctaY L g)) := (coords_iff.mp hr5.1).2.1
  change ∀ τ ∈ tags (.lb k h), regs τ.reg = some (tval Q L g _ τ) at hD
  obtain ⟨hst, h00, hoy⟩ := lb_facts k h
  have h529 := hD _ hst
  simp only [tval, Tag.reg] at h529
  rw [hregs]
  cases hvb : rebuild 3 bs with
  | error f' => exact reach_fault (afterLoad_fault hvb)
  | ok v =>
    rw [afterLoad_over hvb]
    have hlv : loadVal bs = v := by simp [loadVal, hvb, Except.toOption]
    refine walk_reach (lbPath_ok k h) ?_
    fin_cases k <;> fin_cases h
    · obtain ⟨hrw, hcl⟩ := h00 rfl
      have h530 := hD _ hrw
      have h531 := hD _ hcl
      simp only [tval, Tag.reg] at h530 h531
      dsimp only [lbPath, Cert.Paths0.path_entry_23, lbDst]
      refine walk_det _ rfl (by decide) rfl rfl
        (fun u1 hu => (Except.ok.inj ((ex_mul32 (by prd [h530]) (by prd [h479])).symm.trans
          hu)).symm) ?_
      pnorm
      refine walk_det _ rfl (by decide) rfl rfl
        (fun u1 hu => ex_madrow (by prd []) (by prd [h529]) (by prd []) hu) ?_
      pnorm
      refine walk_det _ rfl (by decide) rfl rfl
        (fun u1 hu => (Except.ok.inj ((ex_mul32 (by prd [h531]) (by prd [h479])).symm.trans
          hu)).symm) ?_
      pnorm
      lb_close
    all_goals
      have h494 := hD _ (hoy (by decide))
      simp only [tval, Tag.reg] at h494
      dsimp only [lbPath, Cert.Paths0.path_entry_33, Cert.Paths0.path_entry_43,
        Cert.Paths0.path_entry_27, Cert.Paths0.path_entry_37, Cert.Paths0.path_entry_47, lbDst]
      refine walk_det _ rfl (by decide) rfl rfl
        (fun u1 hu => ex_madrow (by prd []) (by prd [h529]) (by prd [h494]) hu) ?_
      pnorm
      lb_close


/-! ## The column elections -/

private def pelLane : Fin 3 → Fin 4 → Nat
  | 0, 0 => 694 | 0, 1 => 698 | 1, 0 => 715 | 1, 1 => 720 | 2, 0 => 737 | 2, 1 => 742
  | _, _ => 0

private def pelPred : Fin 3 → Fin 4 → Nat
  | 0, 0 => 58 | 0, 1 => 60 | 1, 0 => 68 | 1, 1 => 69 | 2, 0 => 77 | 2, 1 => 78
  | _, _ => 0

private theorem pel_op (k : Fin 3) (j : Fin 4) (hj : j.val < 2) :
    (plElIns k j).op = .warp ⟨.elect, none, [some (pelLane k j),
      some (pelPred k j)], [], some (.imm (-1))⟩ := by
  revert hj; fin_cases k <;> fin_cases j <;> intro hj <;> first | rfl | (simp at hj)

/-- The local instructions between election `j` of block `k` and its copy. -/
private def pelPath : Fin 3 → Fin 4 → List (Nat × Instr)
  | 0, 0 => Cert.Paths0.path_entry_24 | 0, 1 => Cert.Paths0.path_entry_25
  | 1, 0 => Cert.Paths0.path_entry_34 | 1, 1 => Cert.Paths0.path_entry_35
  | 2, 0 => Cert.Paths0.path_entry_44 | 2, 1 => Cert.Paths0.path_entry_45
  | _, _ => []

private theorem pelPath_ok (k : Fin 3) (j : Fin 4) (hj : j.val < 2) :
    checkCodeTable kernel (pelPath k j) := by
  revert hj
  fin_cases k <;> fin_cases j <;> intro hj <;> try (simp at hj; done)
  · exact Cert.Paths0.path_entry_24_ok
  · exact Cert.Paths0.path_entry_25_ok
  · exact Cert.Paths0.path_entry_34_ok
  · exact Cert.Paths0.path_entry_35_ok
  · exact Cert.Paths0.path_entry_44_ok
  · exact Cert.Paths0.path_entry_45_ok

/-- The facts at the copy after a column election: the column it computes, and facts it
carries. -/
private theorem pel_tags : ∀ (k : Fin 3) (j : Fin 4), j.val < 2 →
    ∀ τ ∈ tags (.ptc k j), τ = .col k ⟨j.val % 2, by omega⟩ ∨ τ ∈ tags (.pel k j) := by
  decide +kernel

private theorem pel_facts : ∀ (k : Fin 3) (j : Fin 4), j.val < 2 → Tag.ox ∈ tags (.pel k j) ∧
    (j.val = 1 → Tag.col k 0 ∈ tags (.pel k j)) := by
  decide +kernel

/-- The successors of a column election: its copy, or the site after it. -/
private theorem pel_sub (k : Fin 3) (j : Fin 4) (hj : j.val < 2) (c : Control.D) (tid n : Nat) :
    ∀ τ ∈ tags (afterCopy c tid n k j), τ ∈ tags (.ptc k j) := by
  revert hj
  fin_cases j <;> intro hj <;> try (simp at hj; done)
  · show ∀ τ ∈ tags (.pb k 2), τ ∈ tags (.ptc k 0)
    revert k; decide +kernel
  · show ∀ τ ∈ tags (.lb k 1), τ ∈ tags (.ptc k 1)
    revert k; decide +kernel

/-- The successor of an election keeps the words and the broadcast. -/
theorem elect_succ {d d' : Data.D} {k : Fin 3} {j : Fin 4} {e : Event}
    (hs : d.c.site = .pel k j) (hn : succ Q L g d e = some (some d')) :
    d'.v = d.v ∧ d'.c.broadcast = d.c.broadcast ∧ d'.c.first = d.c.first ∧
      d'.c.last = d.c.last ∧
      (d'.c.site = .ptc k j ∨ d'.c.site = afterCopy d.c (g % L.block)
        (preload Q.splits ((L.ctaidOf (g / L.block)).get .x) d.c) k j) := by
  obtain ⟨c, hc, rfl⟩ := succ_split hn
  have hv : record d e = d.v := record_keep (by rw [hs]; nofun) (by rw [hs]; nofun)
  obtain ⟨⟨s, a1, a2, a3, a4, a5⟩, vv⟩ := d
  simp only at hs
  subst hs
  simp only [Ref.Prologue.next] at hc
  split at hc
  · obtain rfl := Option.some.inj (Option.some.inj hc)
    refine ⟨hv, rfl, rfl, rfl, ?_⟩
    dsimp only
    split_ifs
    · exact .inl rfl
    · exact .inr rfl
  · cases hc

/-- The query guards of a successor with the same request words. -/
theorem queryOn_congr {c c' : Control.D} (h1 : c'.first = c.first) (h2 : c'.last = c.last) :
    ∀ t grp, queryOn t grp c' = queryOn t grp c := by
  intro t grp
  simp only [queryOn, qlen, h1, h2]

set_option hygiene false in
/-- Close the facts after a column election. -/
local macro "pel_close" : tactic => `(tactic| (
  apply walk_nil
  refine ⟨by dsimp only; decide, by dsimp only; decide, fun τ hτ => ?_⟩
  dsimp only
  rcases pel_tags _ _ hj τ hτ with rfl | hτ'
  · pread []
    simp only [tval, colVal, word] at *
    first
      | rfl
      | (simp only [u32, b32, Option.some.injEq, Value.bits.injEq, true_and]
         apply BitVec.eq_of_toNat_eq
         simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_shiftLeft,
           Nat.shiftLeft_eq, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.reducePow,
           Nat.reduceMod, Nat.reduceMul, Nat.mul_zero, Nat.add_zero, BitVec.toNat_ofInt,
           Int.reduceMod, Int.reduceToNat, Nat.cast_ofNat, Nat.reduceLeDiff, ↓reduceIte]
         omega)
  · refine keep_fact (hD τ hτ') ?_
    simp only [List.map_cons, List.map_nil]
    revert hτ'
    revert τ
    decide +kernel))

/-- **The data step of a column election** (`Site.pel k j`, `j < 2`): the column of half `j` of
block `k`. -/
theorem dataStep_pel (k : Fin 3) (j : Fin 4) (hj : j.val < 2) (d : Data.D)
    (hs : d.c.site = .pel k j) :
    DataStepS Q L g w d := by
  apply dataStep_of
  intro t e u d' ins ha hi hc hf hn
  obtain rfl : ins = plElIns k j := by
    rw [hs, pl_pel_code] at hc; exact (Option.some.inj hc).symm
  change Fires (Site.pc d.c.site) _ _ _ at hf
  rw [hs, pel_op k j hj] at hf
  obtain ⟨mask, inst, leader, rfl, rfl⟩ := elect_fires hf
  obtain ⟨hv, hb, h1', h2', hsite⟩ := elect_succ hs hn
  have hsub : ∀ τ ∈ tags d'.c.site, τ ∈ tags (.ptc k j) := by
    rcases hsite with h' | h'
    · rw [h']; exact fun τ hτ => hτ
    · rw [h']; exact pel_sub k j hj _ _ _
  refine ⟨Site.pc (.ptc k j), pc_ge _, region_tags (pc_ge _) (fun τ hτ => ?_), ?_⟩
  · have := tag_before (hsub τ hτ)
    revert this hj
    generalize tagPc τ = n
    fin_cases k <;> fin_cases j <;> simp [Site.pc, ptcPc]
  refine reach_mono (fun t1 hP => ⟨hP.1, hP.2.1, fun τ hτ => ?_⟩) (P := fun t1 =>
    Site.pc (.ptc k j) ≤ t1.pc ∧ t1.pc ≤ 574 ∧
      ∀ τ ∈ tags (.ptc k j), t1.regs τ.reg = some (tval Q L g d τ)) ?_
  · rw [hP.2.2 τ (hsub τ hτ)]
    exact congrArg some (tval_congr hv hb (queryOn_congr h1' h2')).symm
  obtain ⟨⟨R0, hpc, hsub', hacc, hfl, hR, hF, hr5⟩, hD⟩ := ha
  obtain ⟨⟨s, a1, a2, a3, a4, a5⟩, vv⟩ := d
  simp only at hs
  subst hs
  obtain ⟨pc, regs, cf, sb, acc', fault⟩ := t
  obtain rfl : pc = Site.pc (.pel k j) := hpc
  obtain rfl : sb = 0 := hsub'
  obtain rfl : acc' = [] := hacc
  obtain rfl : fault = none := hfl
  change ∀ τ ∈ tags (.pel k j), regs τ.reg = some (tval Q L g _ τ) at hD
  obtain ⟨hox, hc0⟩ := pel_facts k j hj
  have h495 := hD _ hox
  simp only [tval, Tag.reg] at h495
  rw [next_setReg2_over]
  refine walk_reach (pelPath_ok k j hj) ?_
  revert hj hc0
  fin_cases k <;> fin_cases j <;> intro hj hc0 <;> try (simp at hj; done)
  · have hbc := pre5_key hr5 (.bc 0) (by decide)
    simp only [AKey.regN, AKey.val, List.getD_cons_zero, Fin.isValue, Fin.val_zero] at hbc
    dsimp only [pelPath, Cert.Paths0.path_entry_24, pelLane, pelPred]
    pwalk_step []
    pwalk_step []
    refine walk_local rfl (by decide) rfl rfl fun u1 hu => ?_
    obtain rfl := ex_and1 (by prd [hbc]) hu
    pnorm
    pwalk [h495, u32]
    pel_close
  · have h683 := hD _ (hc0 rfl)
    simp only [tval, Tag.reg, colVal, u32, b32] at h683
    dsimp only [pelPath, Cert.Paths0.path_entry_25, pelLane, pelPred]
    pwalk_step []
    pwalk_step []
    pex_step (ex_addi (by pread []; exact h683))
    pel_close
  · have hbc := pre5_key hr5 (.bc 1) (by decide)
    simp only [AKey.regN, AKey.val, List.getD_cons_zero, List.getD_cons_succ, Fin.isValue,
      Fin.val_one] at hbc
    dsimp only [pelPath, Cert.Paths0.path_entry_34, pelLane, pelPred]
    pwalk_step []
    refine walk_local rfl (by decide) rfl rfl fun u1 hu => ?_
    obtain rfl := ex_and1 (by prd [hbc]) hu
    pnorm
    pwalk [h495, u32]
    pel_close
  · have h683 := hD _ (hc0 rfl)
    simp only [tval, Tag.reg, colVal, u32, b32] at h683
    dsimp only [pelPath, Cert.Paths0.path_entry_35, pelLane, pelPred]
    pwalk_step []
    pwalk_step []
    pex_step (ex_addi (by pread []; exact h683))
    pel_close
  · have hbc := pre5_key hr5 (.bc 2) (by decide)
    simp only [AKey.regN, AKey.val, List.getD_cons_zero, List.getD_cons_succ, Fin.isValue,
      Fin.val_two] at hbc
    dsimp only [pelPath, Cert.Paths0.path_entry_44, pelLane, pelPred]
    pwalk_step []
    refine walk_local rfl (by decide) rfl rfl fun u1 hu => ?_
    obtain rfl := ex_and1 (by prd [hbc]) hu
    pnorm
    pwalk [h495, u32]
    pel_close
  · have h683 := hD _ (hc0 rfl)
    simp only [tval, Tag.reg, colVal, u32, b32] at h683
    dsimp only [pelPath, Cert.Paths0.path_entry_45, pelLane, pelPred]
    pwalk_step []
    pwalk_step []
    pex_step (ex_addi (by pread []; exact h683))
    pel_close

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals

end

end

/-! ## Ref.PrologueStrictV5Div -/

section

public section

/-! # The signed divisions of the prologue never fail (pure V5)

The prologue divides twice by `num_splits` (register 532, the startup's `b32 Q.splits`): pc 59
(`%r486 = %r637 / %r532`, after the third request load, `Site.ld 2`) and pc 182
(`%r679 = %r678 / %r532`, after the gate barrier, `Site.bar2`). Core has no rule for a zero
divisor, a negative inexact quotient or a quotient beyond `2 ^ 31` (`intDiv`), so the native walks
tolerate undefined behaviour there; `post_strict` asks to exclude it (`hdiv`).

Both numerators are `splits + ~split + blocks = splits - 1 - split + p / 128` with `split <
splits` and `p < 2 ^ 31` (`p = seq + 127` at pc 59, `p = seq - qlen` at pc 182), so the division
succeeds (`intDiv_iters_ok`) when the request words are the launch's (`Pre`: `splitsRange`,
`seqRange`, `cuMono`, `qLenSeq`; the CTA bounds `cta_bounds`).

Local steps of a typed state move forward (`tau_lt`) and are deterministic, so the state at a
position reached from the post-event state is unique (`tau_unique`). A run without undefined
behaviour (`Run`, `SWalk`, by `swalk_ev` over the certified paths) reaches the division's state
with known operands (`run59`, `run182`), where the step is `.tau` (`not_localUb_div`). The other
division is out of reach: pc 182 is past the unguarded barrier of pc 180 (`stay_le`), pc 59 is
before pc 181 (`tauStar_le`). `div_ld2` and `div_bar2` are the `hdiv` hypotheses of `post_strict`
for the two sites. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Ref.Prologue
open Proof.Prologue
open Proof.Prologue.Control (D)

noncomputable section

/-! ## The word arithmetic of the numerators -/

theorem r32_ofNat {n : Nat} (h : n < 2 ^ 32) : r32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  omega

theorem add32_ofNat {a b : Nat} (h : a + b < 2 ^ 32) :
    add32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

theorem shift_ofNat {n s : Nat} (hs : s < n) (hn : n < 2 ^ 32) :
    add32 (BitVec.ofNat 64 n) (not32 (BitVec.ofNat 64 s)) = BitVec.ofNat 64 (n - 1 - s) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_not]
  omega

theorem shrs_ofNat {p k : Nat} {kk : Int} (h : p < 2 ^ 31) (e : (i32 kk).toNat = k)
    (hk : k < 32) : shrs (BitVec.ofNat 64 p) kk = BitVec.ofNat 64 (p / 2 ^ k) := by
  have hm : min k 32 = k := by omega
  simp only [shrs]
  rw [e, hm]
  have h2 : toSigned 32 (r32 (BitVec.ofNat 64 p)) = (p : Int) := by
    simp only [toSigned, truncBits, BitVec.toNat_ofNat]
    have : p % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 % 2 ^ 32 = p := by omega
    rw [this]; simp only [show 32 - 1 = 31 from rfl]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  rw [h2]
  have h3 : (p : Int) / 2 ^ k = ((p / 2 ^ k : Nat) : Int) := by
    rw [Int.natCast_div, Nat.cast_pow]; rfl
  rw [h3, BitVec.ofInt_natCast]
  have : p / 2 ^ k ≤ p := Nat.div_le_self _ _
  exact r32_ofNat (by omega)

theorem div128_ofNat {p : Nat} (h : p < 2 ^ 31) :
    div128 (BitVec.ofNat 64 p) = BitVec.ofNat 64 (p / 128) := by
  unfold div128
  rw [shrs_ofNat h (k := 31) rfl (by omega), Nat.div_eq_of_lt h]
  have h25 : shru (BitVec.ofNat 64 0) 25 = BitVec.ofNat 64 0 := rfl
  rw [h25, add32_ofNat (by omega), Nat.add_zero, shrs_ofNat h (k := 7) rfl (by omega)]
  rfl

/-- **The division of a block count by the splits succeeds**: the numerator
`splits - 1 - split + p / 128` is non-negative and below `2 ^ 31`, the divisor positive. -/
theorem intDiv_iters_ok {n s p : Nat} (hs : s < n) (hn : n + 2 ^ 24 < 2 ^ 31) (hp : p < 2 ^ 31) :
    ∃ q, intDiv .s 32 (r32 (add32 (add32 (BitVec.ofNat 64 n) (not32 (BitVec.ofNat 64 s)))
      (div128 (BitVec.ofNat 64 p)))) (r32 (BitVec.ofNat 64 n)) = .ok q := by
  rw [shift_ofNat hs (by omega), div128_ofNat hp, add32_ofNat (by omega), r32_ofNat (by omega),
    r32_ofNat (by omega)]
  have hA : intOf .s 32 (BitVec.ofNat 64 (n - 1 - s + p / 128)) =
      ((n - 1 - s + p / 128 : Nat) : Int) := by
    simp only [intOf, toSigned, BitVec.toNat_ofNat, ite_true]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; congr 1; omega
  have hB : intOf .s 32 (BitVec.ofNat 64 n) = (n : Int) := by
    simp only [intOf, toSigned, BitVec.toNat_ofNat, ite_true]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; congr 1; omega
  simp only [intDiv, hA, hB]
  generalize hA' : n - 1 - s + p / 128 = A
  have hAl : A < 2 ^ 31 := by omega
  have h1 : ¬ ((n : Int) = 0) := by omega
  have h2 : ¬ (((A : Int).tmod n ≠ 0) ∧ ((A : Int) < 0) ≠ ((n : Int) < 0)) := by
    intro ⟨_, h⟩; apply h; simp only [eq_iff_iff]; omega
  have h3 : ¬ ((A : Int).tdiv n ≥ 2 ^ (32 - 1)) := by
    intro h
    have := Int.tdiv_le_self (a := (A : Int)) (b := (n : Int)) (by omega)
    omega
  simp only [h1, h2, ite_false, true_and, h3]
  exact ⟨_, rfl⟩

theorem addi_ofNat {a k : Nat} (h : a + k < 2 ^ 32) :
    addi (BitVec.ofNat 64 a) (k : Int) = BitVec.ofNat 64 (a + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  have : ((k : Int) % ((2 ^ 64 : Nat) : Int)).toNat = k := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
  rw [this]
  omega

/-! ## Runs without undefined behaviour -/

variable {L : Launch} {g : Nat}

/-- From `u` the thread reaches a state of `P` by local steps. -/
@[expose] def Run (L : Launch) (g : Nat) (u : TState) (P : TState → Prop) : Prop :=
  ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧ P t'

/-- From `u`, the local instructions of `path` (if it is the code's) reach `P`. -/
@[expose] def SWalk (L : Launch) (g : Nat) (path : List (Nat × Instr)) (u : TState)
    (P : TState → Prop) : Prop :=
  checkCodeTable kernel path → Run L g u P

theorem swalk_stop {path : List (Nat × Instr)} {u : TState} {P : TState → Prop} (h : P u) :
    SWalk L g path u P :=
  fun _ => ⟨u, .refl, h⟩

/-- A local step that runs. -/
theorem swalk_ev {pc : Nat} {op : Op} {rest : List (Nat × Instr)} {u R : TState}
    {P : TState → Prop} (hpc : u.pc = pc) (hp : plainU pc ⟨none, op⟩ = true)
    (hf : u.fault = none) (hloc : op.isLocal = true) (he : execLocal L g u op = .ok R)
    (hr : SWalk L g rest R P) : SWalk L g ((pc, ⟨none, op⟩) :: rest) u P := by
  intro ht
  have hc : kernel.code[u.pc]? = some ⟨none, op⟩ := hpc ▸ codeTable_getElem? ht (by simp)
  have hp' := plainU_plain hp
  simp only [plainAt, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hp'
  have hA := execLocalA_plain (L := L) (g := g) (t := u) (hpc ▸ hp'.1) hp'.2
  have htl : checkCodeTable kernel rest := by
    simp only [checkCodeTable, List.map_cons, List.cons.injEq] at ht; exact ht.2
  obtain ⟨t', h2, hq⟩ := hr htl
  exact ⟨t', .head (out_tau hf hc rfl hloc (hA.trans he)) h2, hq⟩

/-- One step by an evaluation lemma, then the overlay form. -/
local macro "sex_step" e:term : tactic =>
  `(tactic| (refine swalk_ev rfl (by decide) rfl rfl $e ?_; pnorm))

/-- Read a register through an overlay and match the evaluation lemma's operand. -/
local macro "prd" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (pread [$ts,*] <;> try exact rfl))

theorem ex_sub {t : TState} {d a b w1 w2 : Nat} {x y : BitVec 64}
    (ha : t.regs a = some (.bits w1 x)) (hb : t.regs b = some (.bits w2 y)) :
    execLocal L g t (.int ⟨.sub, .int .s 32, false, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (sub32 x y)))) := by
  have hrule : (Op.int ⟨.sub, .int .s 32, false, [some d], [.reg a, .reg b]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, readValue, readBits, readReg, ha, hb, bind, Except.bind,
    pure, Except.pure, DType.width]


/-- The numerator of an iteration count: `splits + ~split + blocks`. -/
abbrev numer (N X : Nat) (B : BitVec 64) : BitVec 64 :=
  add32 (add32 (BitVec.ofNat 64 N) (not32 (BitVec.ofNat 64 (X % 2 ^ 32)))) B

private abbrev sequenceLengthReg : Nat := dstAt (Site.pc (.ld 2)) 0

private theorem sequenceLengthReg_eq : sequenceLengthReg = 612 := by kernel_rfl

set_option maxRecDepth 65536 in
/-- **pcs 42 to 58**: from the state after the third request load, the numerator of pc 59. -/
private theorem run59 {regs : Nat → Option Value} {cf : Option Bool} {S X N : Nat} {Lw : BitVec 64}
    (h481 : regs 481 = some (.bits 32 Lw)) (h478 : regs 478 = some (u32 X))
    (h532 : regs 532 = some (b32 N)) :
    SWalk L g Cert.Paths0.path_entry_7
      ⟨42, toRegsOver [(sequenceLengthReg, b32 S)] regs, cf, 0, [], none⟩
      (fun t => t.pc = 59 ∧ t.fault = none ∧
        t.regs 637 = some (.bits 32 (numer N X (div128 (addi (BitVec.ofNat 64 S) 127)))) ∧
        t.regs 532 = some (b32 N)) := by
  rw [sequenceLengthReg_eq]
  dsimp only [Cert.Paths0.path_entry_7]
  sex_step (ex_sub (by prd []) (by prd [h481]))
  sex_step (ex_addi (by prd []))
  sex_step (ex_pos (by prd []))
  sex_step (ex_shru (by prd []))
  sex_step (ex_shrs (by prd []))
  sex_step (ex_shru (by prd []))
  sex_step (ex_add (by prd []) (by prd []))
  sex_step (ex_shrs (by prd []))
  sex_step (ex_addi (by prd []))
  sex_step (ex_shrs (by prd []))
  sex_step (ex_shru (by prd []))
  sex_step (ex_add (by prd []) (by prd []))
  sex_step (ex_shrs (by prd []))
  sex_step (ex_andi (by prd []))
  sex_step (ex_not (by prd [h478, u32, b32]))
  sex_step (ex_add (by prd [h532, b32]) (by prd []))
  sex_step (ex_add (by prd []) (by prd []))
  exact swalk_stop ⟨rfl, rfl, by prd [], by prd [h532]⟩

set_option maxRecDepth 65536 in
/-- **pc 181**: from the state after the gate barrier, the numerator of pc 182. -/
private theorem run182 {regs : Nat → Option Value} {cf : Option Bool} {N : Nat}
    {A B : BitVec 64} (h636 : regs 636 = some (.bits 32 A)) (h484 : regs 484 = some (.bits 32 B))
    (h532 : regs 532 = some (b32 N)) :
    SWalk L g Cert.Paths0.path_entry_20 ⟨181, toRegsOver [] regs, cf, 0, [], none⟩
      (fun t => t.pc = 182 ∧ t.fault = none ∧ t.regs 678 = some (.bits 32 (add32 A B)) ∧
        t.regs 532 = some (b32 N)) := by
  dsimp only [Cert.Paths0.path_entry_20]
  sex_step (ex_add (by prd [h636]) (by prd [h484]))
  exact swalk_stop ⟨rfl, rfl, by prd [], by prd [h532]⟩

private theorem code59 : kernel.code[59]? = some ⟨none, .int ⟨.div, .int .s 32, false,
    [some 486], [.reg 637, .reg 532]⟩⟩ :=
  codeTable_getElem? Cert.Paths0.path_entry_7_ok (by simp [Cert.Paths0.path_entry_7])

private theorem code182 : kernel.code[182]? = some ⟨none, .int ⟨.div, .int .s 32, false,
    [some 679], [.reg 678, .reg 532]⟩⟩ :=
  codeTable_getElem? Cert.Paths0.path_entry_20_ok (by simp [Cert.Paths0.path_entry_20])

/-- A signed division whose `intDiv` succeeds is no undefined behaviour. -/
theorem not_localUb_div {s : TState} {pc dst a b n : Nat} {x : BitVec 64} (hpc : s.pc = pc)
    (hf : s.fault = none)
    (hc : kernel.code[pc]? = some ⟨none, .int ⟨.div, .int .s 32, false, [some dst],
      [.reg a, .reg b]⟩⟩)
    (hp : plainU pc ⟨none, .int ⟨.div, .int .s 32, false, [some dst], [.reg a, .reg b]⟩⟩ = true)
    (ha : s.regs a = some (.bits 32 x)) (hb : s.regs b = some (b32 n))
    (hd : ∃ q, intDiv .s 32 (r32 x) (r32 (BitVec.ofNat 64 n)) = .ok q) : ¬ LocalUb L g s := by
  obtain ⟨q, hq⟩ := hd
  have hrule : (Op.int ⟨.div, .int .s 32, false, [some dst], [.reg a, .reg b]⟩).rule =
      some .threadInt := rfl
  have he : execLocal L g s (.int ⟨.div, .int .s 32, false, [some dst], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg s dst (.bits 32 (intBits 32 q)))) := by
    simp only [execLocal, hrule, execInt, intResult, DType.intLanes?, readBits, readReg, ha, hb,
      b32, bind, Except.bind, pure, Except.pure, DType.width]
    rw [hq]
  have hp' := plainU_plain hp
  simp only [plainAt, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hp'
  have hA := execLocalA_plain (L := L) (g := g) (t := s) (hpc ▸ hp'.1) hp'.2
  rintro ⟨⟨f, hout⟩, -⟩
  rw [out_tau hf (hpc ▸ hc) rfl rfl (hA.trans he)] at hout
  cases hout

/-- Local runs from a state of the invariant meet a position at most once. -/
theorem tau_unique {u s0 s : TState} (hu : Inv u)
    (h0 : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s0)
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s) (hpc : s.pc = s0.pc) :
    s = s0 := by
  rcases rtg_tau_total h0 h with h' | h'
  · rcases Relation.ReflTransGen.cases_head h' with rfl | ⟨x, hx, hxs⟩
    · rfl
    · have i0 := tauStar_inv h0 hu
      have := (tau_lt i0 hx).1
      have := tauStar_le hxs (tau_inv i0 hx)
      omega
  · rcases Relation.ReflTransGen.cases_head h' with rfl | ⟨x, hx, hxs⟩
    · rfl
    · have i0 := tauStar_inv h hu
      have := (tau_lt i0 hx).1
      have := tauStar_le hxs (tau_inv i0 hx)
      omega

/-! ## The launch bounds -/

theorem cta_bounds {Q : Params} {m : Mem0} (hp : Pre Q L m) (hg : g < L.threads) :
    ctaX L g < Q.splits ∧ ctaZ L g < Q.b := by
  have hc : g / L.block < L.grid := Nat.div_lt_of_lt_mul (by
    simpa [Launch.threads, Nat.mul_comm] using hg)
  have hs : ∀ k, (L.clusterPlaces k).shape = ⟨1, 1, 1⟩ := by
    intro k
    rw [hp.clusterPlaces, hp.clusterNctaid]
    rfl
  have hcn : g / L.block < L.nclusters := hp.nclusters ▸ hc
  have hco : L.ctaidOf (g / L.block) =
      ⟨g / L.block / (kvHeads * Q.b), g / L.block / Q.b % kvHeads, g / L.block % Q.b⟩ := by
    simp only [Launch.ctaidOf, Launch.placeOf, Launch.clusterCtaidOf,
      Launch.clusterOfCta_unit hs hcn, Launch.rankOfCta_unit hs hcn, hp.clusterPlaces,
      hp.clusterNctaid, hp.gridShape, ClusterPlace.uniform, Dim3.coord]
    simp
  simp only [ctaX, ctaZ, hco]
  refine ⟨Nat.div_lt_of_lt_mul ?_, Nat.mod_lt _ hp.bPos⟩
  simpa [hp.grid, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hc

/-! ## The request words -/

theorem sub32_ofNat {a b : Nat} (hb : b ≤ a) (h : a - b < 2 ^ 32) :
    sub32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [Nat.add_sub_cancel_left] at h ⊢
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_sub, Nat.reducePow]
  omega

/-- The words past the request's first token, from the launch's words. -/
theorem word_prior {S q0 q1 : Nat} (h01 : q0 ≤ q1) (hl : q1 - q0 ≤ S) (hS : S < 2 ^ 31) :
    word (subValue (b32 S) (subValue (b32 q1) (b32 q0))) = BitVec.ofNat 64 (S - (q1 - q0)) := by
  have e1 : word (subValue (b32 q1) (b32 q0)) = BitVec.ofNat 64 (q1 - q0) := by
    show truncBits 32 (sub32 (truncBits 32 (BitVec.ofNat 64 q1))
      (truncBits 32 (BitVec.ofNat 64 q0))) = _
    simp only [sub32, r32, truncBits_idem]
    rw [show truncBits 32 (truncBits 32 (BitVec.ofNat 64 q1) - truncBits 32 (BitVec.ofNat 64 q0))
      = sub32 (BitVec.ofNat 64 q1) (BitVec.ofNat 64 q0) from rfl, sub32_ofNat h01 (by omega)]
  show truncBits 32 (sub32 (truncBits 32 (BitVec.ofNat 64 S)) (word (subValue (b32 q1) (b32 q0))))
    = _
  rw [e1]
  simp only [sub32, r32, truncBits_idem]
  rw [show truncBits 32 (truncBits 32 (BitVec.ofNat 64 S) - truncBits 32 (BitVec.ofNat 64
      (q1 - q0))) = sub32 (BitVec.ofNat 64 S) (BitVec.ofNat 64 (q1 - q0)) from rfl,
    sub32_ofNat hl (by omega)]

/-! ## The two sites -/

variable {Q : Params} {w : Value} {m : Mem0}

/-- The shape of the third request load: a weak global `ld.b32` into register 612. -/
private theorem ld_shape (ins : Instr)
    (h : ins = ⟨none, .mem ⟨.load, some .global, .weak, none, .int .b 32, 1, .same, false, false,
      ⟨none, none, none, none, none⟩, ⟨.reg 2057 64, 0⟩, [some 612], [], false⟩⟩) :
    ∃ a, ins = ⟨none, .mem a⟩ ∧ a.rule = some .threadAccess ∧ a.locSpace? = some .global ∧
      a.addr.base = .reg 2057 64 ∧ a.kind = .load ∧ a.sem = .weak ∧ a.nc = false ∧
      a.regs = [612] := by
  subst h; exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The division of pc 59 never fails** after the third request load (`Site.ld 2`, pc 41),
when the request words are the launch's. -/
theorem div_ld2 (hp : Pre Q L m) (hg : g < L.threads) {d : D} {t u : TState} {e : Event}
    {ins : Instr} (hs : d.site = .ld 2) (hat : AtD Q L g w d t)
    (hc : kernel.code[41]? = some ins)
    (hf : Fires 41 (eventTmpl Assumptions.all L g t ins.op) e (some u))
    (hfirst : d.first = b32 (Q.qStart (ctaZ L g)))
    (hlast : d.last = b32 (Q.qStart (ctaZ L g + 1)))
    (hv : ∀ a bs, e.kind = .rd a bs → rebuild 3 bs = .ok (b32 (Q.seqK (ctaZ L g))))
    (hu : Inv u) :
    ∀ s, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s → Inv s →
      (s.pc = 59 ∨ s.pc = 182) → ¬ LocalUb L g s := by
  obtain ⟨hX, hZ⟩ := cta_bounds hp hg
  have hseq := hp.seqRange _ hZ
  have hsp := hp.splitsRange
  obtain ⟨mm, hins, hr, hl, hb, hk, hss, hnc, hregs⟩ :=
    ld_shape Cert.Shard0.instr_load_3 rfl
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_load_3)
  rw [hins] at hf
  obtain ⟨acc, bs, rfl, rfl⟩ := load_fires hr hl hb hk hss hnc hf
  have hv' := hv acc bs rfl
  obtain ⟨site, a, b, c, el, f⟩ := d
  simp only at hs hfirst hlast
  subst hs hfirst hlast
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hco, -, h481, -⟩ := hat
  obtain ⟨pc, regs, cf, sub, acc', fault⟩ := t
  obtain rfl : pc = 41 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc' = [] := hacc
  obtain rfl : fault = none := hfl
  replace h481 : regs 481 = some (.bits 32 (sub32 (word (b32 (Q.qStart (ctaZ L g + 1))))
      (word (b32 (Q.qStart (ctaZ L g)))))) := by rw [← rLen]; exact h481
  replace hF : ∀ r, r ∉ prologueWrites → regs r = R0 r := hF
  obtain ⟨-, -, -, -, h532, -⟩ := entry_regs (regs := regs) hR hF
  have h478 : regs 478 = some (u32 (ctaX L g)) := (coords_iff.mp hco).1
  rw [hregs, afterLoad_over hv'] at hu ⊢
  obtain ⟨s0, h0, hpc0, hf0, h637, h532'⟩ :=
    run59 (L := L) (g := g) (S := Q.seqK (ctaZ L g)) (cf := cf) h481 h478 h532
      Cert.Paths0.path_entry_7_ok
  intro s hrs his hpc
  rcases hpc with hpc | hpc
  · obtain rfl := tau_unique hu h0 hrs (hpc.trans hpc0.symm)
    refine not_localUb_div hpc0 hf0 code59 (by decide) h637 h532' ?_
    simp only [numer]
    rw [Nat.mod_eq_of_lt (show ctaX L g < 2 ^ 32 by omega),
      show (127 : Int) = ((127 : Nat) : Int) from rfl, addi_ofNat (by omega)]
    exact intDiv_iters_ok hX (by omega) (by omega)
  · have := stay_le code180 (by decide) hrs hu (by simp)
    omega

/-- **The division of pc 182 never fails** after the gate barrier (`Site.bar2`, pc 180), when
the request words are the launch's. -/
theorem div_bar2 (hp : Pre Q L m) (hg : g < L.threads) {d : D} {t u : TState} {e : Event}
    {ins : Instr} (hs : d.site = .bar2) (hat : AtD Q L g w d t)
    (hc : kernel.code[180]? = some ins)
    (hf : Fires 180 (eventTmpl Assumptions.all L g t ins.op) e (some u))
    (hfirst : d.first = b32 (Q.qStart (ctaZ L g)))
    (hlast : d.last = b32 (Q.qStart (ctaZ L g + 1)))
    (hseq : d.seq = b32 (Q.seqK (ctaZ L g)))
    (hu : Inv u) :
    ∀ s, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s → Inv s →
      (s.pc = 59 ∨ s.pc = 182) → ¬ LocalUb L g s := by
  obtain ⟨hX, hZ⟩ := cta_bounds hp hg
  have hsr := hp.seqRange _ hZ
  have hsp := hp.splitsRange
  have hmono := hp.cuMono _ hZ
  have hql : Q.qStart (ctaZ L g + 1) - Q.qStart (ctaZ L g) ≤ Q.seqK (ctaZ L g) :=
    hp.qLenSeq _ hZ
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_2)
  rw [tmpl_bar_sync_n Cert.Shard0.code_bar_2 Cert.Shard0.code_bar_2
    (readBits_imm (n := 0) (by decide)) (by decide) (readBits_imm (n := 128) (by decide))
    (by decide)] at hf
  obtain rfl := Option.some.inj hf.2
  obtain ⟨site, a, b, c, el, f⟩ := d
  simp only at hs hfirst hlast hseq
  subst hs hfirst hlast hseq
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, -, hrq, -⟩ := hat
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = 180 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  replace hF : ∀ r, r ∉ prologueWrites → regs r = R0 r := hF
  obtain ⟨-, -, -, -, h532, -⟩ := entry_regs (regs := regs) hR hF
  obtain ⟨-, -, -, -, h484, -, h636, -⟩ := request_iff.mp hrq
  rw [next_over] at hu ⊢
  obtain ⟨s0, h0, hpc0, hf0, h678, h532'⟩ :=
    run182 (L := L) (g := g) (cf := cf) h636 h484 h532 Cert.Paths0.path_entry_20_ok
  intro s hrs his hpc
  rcases hpc with hpc | hpc
  · have := tauStar_le hrs hu
    simp at this
    omega
  · obtain rfl := tau_unique hu h0 hrs (hpc.trans hpc0.symm)
    refine not_localUb_div hpc0 hf0 code182 (by decide) h678 h532' ?_
    simp only [priorV, lenV]
    rw [word_prior hmono hql (by omega), shiftW]
    exact intDiv_iters_ok hX (by omega) (by omega)

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict

end
end

/-! ## Ref.PrologueStrictV5StepEv -/

section

public section

/-! # The typed invariant after a prologue event (pure V5)

`WfP Q L g e`: the window's well-formedness of an event of a data thread. The request loads
(pcs 34, 37, 41) return the launch's words (`cu_seqlens_q[r]`, `cu_seqlens_q[r + 1]`,
`seq_lens[r]` with `r` the CTA's `%ctaid.z`), the block-table loads a 32-bit word, the query
loads a bf16 half, the warp-index broadcasts a 32-bit word, and the event is not the
`barrier.sync 1` of pc 573.

The prologue's events fall in a few classes (`evCls`): `setmaxnreg`, `mbarrier.init`, the proxy
fence, `bar.sync 0, 128`, `mbarrier.arrive`, the unicast tensor copy (all continue at the next
position), the election, the warp-index broadcast, a store and a weak global load. `evOk_all`
checks on the code that every event from pc 27 to 572 is of a class, and that the loads and
broadcasts are at the pcs `WfP` speaks of. `inv_event`: from a concrete state of the typed
invariant (`Inv`) whose event is well formed, the post-event state satisfies the invariant. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Proof.Prologue Ref.Prologue

noncomputable section

/-! ## Well-formed events -/

/-- The pcs of the block-table loads of the preload. -/
@[expose] def blkPcs : List Nat := [197, 220, 241, 262, 283, 304]

/-- The pcs of the warp-index broadcasts. -/
@[expose] def shflPcs : List Nat := [202, 244, 286]

/-- **The window's well-formedness of an event** of data thread `g`. -/
structure WfP (Q : Params) (L : Launch) (g : Nat) (e : Event) : Prop where
  ne573 : e.pc ≠ 573
  first : e.pc = 34 → ∀ acc bs, e.kind = .rd acc bs →
    rebuild 3 bs = .ok (b32 (Q.qStart (ctaZ L g)))
  last : e.pc = 37 → ∀ acc bs, e.kind = .rd acc bs →
    rebuild 3 bs = .ok (b32 (Q.qStart (ctaZ L g + 1)))
  seq : e.pc = 41 → ∀ acc bs, e.kind = .rd acc bs →
    rebuild 3 bs = .ok (b32 (Q.seqK (ctaZ L g)))
  blk : e.pc ∈ blkPcs → ∀ acc bs, e.kind = .rd acc bs → ∃ p, rebuild 3 bs = .ok (b32 p)
  qry : ∀ j, j < 64 → e.pc = 388 + 2 * j → ∀ acc bs, e.kind = .rd acc bs →
    ∃ x, rebuild 3 bs = .ok (.float .bf16 x)
  shfl : e.pc ∈ shflPcs → ∀ md a b c recv ok, e.kind = .shfl md a b c recv ok →
    ∃ p, recv = .bits 32 p

/-! ## The classes of the prologue's events -/

/-- A weak global scalar load into one register. -/
@[expose] def loadOk (a : MemAccess) : Bool :=
  decide (a.rule = some .threadAccess) && decide (a.locSpace? = some .global) &&
  (match a.addr.base with | .reg _ _ => true | _ => false) && decide (a.kind = .load) &&
  decide (a.sem = .weak) && !a.nc && (match a.dsts with | [some _] => true | _ => false)

/-- The events that continue at the next position: `setmaxnreg`, `mbarrier.init`, the proxy
fence, `bar.sync 0, 128`, `mbarrier.arrive` and the unicast tensor copy. -/
@[expose] def nextCls : Op → Bool
  | .setMaxReg _ n => SetMaxNReg.validCount n
  | .mbarInit .. => true
  | .fence (.proxy _ _ none) => true
  | .barSyncN (.imm 0) (.imm 128) _ => true
  | .mbarArrive _ _ _ _ false _ _ none => true
  | .cpTensor false false _ _ _ _ _ _ none .tile none => true
  | _ => false

/-- The class of an event instruction (0: none of the prologue's). -/
@[expose] def evCls (op : Op) : Nat :=
  if nextCls op then 1 else
  match op with
  | .warp ⟨.elect, none, [some _, some _], [], some (.imm (.negSucc 0))⟩ => 7
  | .warp ⟨.shfl .idx, some (.int .b 32), [some _], [.reg 464, .imm 0, .imm 31],
      some (.imm (.negSucc 0))⟩ => 8
  | .mem a => if a.kind = .store then 9 else if loadOk a then 10 else 0
  | _ => 0

/-- The pcs of the 32-bit loads. -/
@[expose] def w32Pcs : List Nat := [34, 37, 41] ++ blkPcs

/-- The check of the event at `pc`: a local instruction, or an event of a class whose loads and
broadcasts are at the pcs `WfP` speaks of. -/
@[expose] def evOk (pc : Nat) : Bool :=
  match kernel.code[pc]? with
  | none => false
  | some ins => ins.op.isLocal ||
    match ins.op with
    | .mem a =>
      if a.kind = .store then true
      else loadOk a && ((a.elem.width == 32 && w32Pcs.contains pc) ||
        (a.elem.width == 16 && decide (388 ≤ pc) && decide (pc < 516) && pc % 2 == 0))
    | op => evCls op != 0 && (evCls op != 8 || shflPcs.contains pc)

theorem evOk_all : (List.range' 27 546).all evOk = true := by decide +kernel

variable {Q : Params} {L : Launch} {g : Nat}

/-! ## The events that continue at the next position -/

theorem ev_next {pc : Nat} {t u : TState} {e : Event} {op : Op} (h : nextCls op = true)
    (hf : Fires pc (eventTmpl Assumptions.all L g t op) e (some u)) :
    u = PTX.next t := by
  unfold nextCls at h
  split at h <;> try (cases h; done)
  · rename_i inc n
    rw [setMaxReg_tmpl h] at hf
    obtain ⟨_, -, hu⟩ := hf
    exact Option.some.inj hu
  · exact init_fires hf
  · obtain ⟨-, hu⟩ := hf
    exact Option.some.inj hu
  · have h0 : readBits L g t 32 (.imm 0) = .ok 0 := readBits_imm (n := 0) (by decide)
    have h128 : readBits L g t 32 (.imm 128) = .ok 128 := readBits_imm (n := 128) (by decide)
    simp [eventTmpl, barTmpl, h0, h128] at hf
    exact Option.some.inj hf.2
  · exact arrive_fires hf
  · exact copy_fires hf

theorem evTags_next {op : Op} (h : nextCls op = true) : evTags op = [] := by
  unfold nextCls at h
  split at h <;> first | rfl | cases h

theorem cls_warp {wi : WarpInstr} (h : evCls (.warp wi) ≠ 0) :
    (∃ d p, wi = ⟨.elect, none, [some d, some p], [], some (.imm (-1))⟩) ∨
    (∃ d, wi = ⟨.shfl .idx, some (.int .b 32), [some d], [.reg 464, .imm 0, .imm 31],
      some (.imm (-1))⟩) := by
  unfold evCls at h
  simp only [nextCls, Bool.false_eq_true, ↓reduceIte] at h
  generalize hw : Op.warp wi = op at h
  split at h
  · cases hw; exact .inl ⟨_, _, rfl⟩
  · cases hw; exact .inr ⟨_, rfl⟩
  · cases hw
  · exact absurd rfl h

/-! ## The loads and the broadcasts -/

/-- The value of a well-formed load at a load position of the code. -/
theorem load_val {e : Event} {pc wd : Nat} {acc : Acc} {bs : List (Option Byte)}
    (hW : WfP Q L g e) (he : e = ⟨pc, .rd acc bs⟩)
    (h : (wd == 32 && w32Pcs.contains pc) ||
      (wd == 16 && decide (388 ≤ pc) && decide (pc < 516) && pc % 2 == 0) = true) :
    ∃ v, rebuild 3 bs = .ok v ∧ (if wd == 16 then VTag.float .bf16 else .bits wd).sat v := by
  subst he
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨rfl, hm⟩ | ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩
  · have hb : ∀ p, (if (32 == 16) = true then VTag.float .bf16 else .bits 32).sat (b32 p) :=
      fun p => ⟨_, rfl⟩
    simp only [w32Pcs, blkPcs, List.cons_append, List.nil_append, List.contains_cons,
      List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hm
    rcases hm with rfl | rfl | rfl | hm
    · exact ⟨_, hW.first rfl acc bs rfl, hb _⟩
    · exact ⟨_, hW.last rfl acc bs rfl, hb _⟩
    · exact ⟨_, hW.seq rfl acc bs rfl, hb _⟩
    · obtain ⟨p, hp⟩ := hW.blk (by simp only [blkPcs, List.mem_cons, List.not_mem_nil]; omega)
        acc bs rfl
      exact ⟨_, hp, hb _⟩
  · obtain ⟨x, hx⟩ := hW.qry ((pc - 388) / 2) (by omega) (by simp only; omega) acc bs rfl
    exact ⟨_, hx, ⟨x, rfl⟩⟩

/-! ## The invariant after an event -/

/-- **The typed invariant after a well-formed event** of a concrete prologue state. -/
theorem inv_event {m : Mem0} {w : Value} (hp : Pre Q L m) {c : Control.D} {t u : TState}
    {e : Event} {ins : Instr} (hat : Ref.Prologue.AtD Q L g w c t)
    (hc : kernel.code[t.pc]? = some ins) (hl : ins.op.isLocal = false) (hi : Inv t)
    (hW : WfP Q L g e) (hf : Fires t.pc (eventTmpl Assumptions.all L g t ins.op) e (some u)) :
    Inv u := by
  have hepc := PTX.Proof.fires_event_pc hf
  have h573 : t.pc ≠ 573 := fun h => hW.ne573 (hepc.trans h)
  obtain ⟨h27, hle, hfl, hty⟩ := hi
  have hok : evOk t.pc = true :=
    List.all_eq_true.mp evOk_all t.pc (List.mem_range'_1.mpr ⟨h27, by omega⟩)
  obtain ⟨hup, hk⟩ := PrologueVals.event_keep (L := L) (g := g) rfl h27 (by omega) hf
  obtain ⟨R0, -, -, hacc, -, hR, hF, -⟩ := hat
  unfold evOk at hok
  rw [hc] at hok
  simp only [hl, Bool.false_or] at hok
  obtain ⟨gd, op⟩ := ins
  simp only at hok hk hf hl
  have hI : Inv t := ⟨h27, hle, hfl, hty⟩
  by_cases hn : nextCls op = true
  · have hu := ev_next hn hf
    subst hu
    exact inv_post hI hc hl h573 rfl hfl hk (fun r tg h => by rw [evTags_next hn] at h; cases h)
  replace hn : nextCls op = false := by simpa using hn
  cases op with
  | warp wi =>
    have h0 : evCls (.warp wi) ≠ 0 := by
      intro h0; simp [h0] at hok
    rcases cls_warp h0 with ⟨d, pr, rfl⟩ | ⟨d, rfl⟩
    · obtain ⟨mask, inst, leader, rfl, rfl⟩ := elect_fires hf
      refine inv_post hI hc hl h573 rfl hfl hk fun r tg h => ?_
      simp only [evTags, List.lookup] at h
      by_cases h1 : r = pr
      · subst h1
        simp only [beq_self_eq_true, Option.some.injEq] at h
        subst h
        exact ⟨.pred (laneOf L g == leader), by simp [PTX.next, setReg], _, rfl⟩
      · have h1' : (r == pr) = false := beq_false_of_ne h1
        by_cases h2 : r = d
        · subst h2
          simp only [h1', beq_self_eq_true, Option.some.injEq] at h
          subst h
          exact ⟨.bits 32 (BitVec.ofNat 64 leader), by simp [PTX.next, setReg, Function.update, h1],
            _, rfl⟩
        · simp [h1', beq_false_of_ne h2] at h
    · have h8 : evCls (.warp ⟨.shfl .idx, some (.int .b 32), [some d],
          [.reg 464, .imm 0, .imm 31], some (.imm (-1))⟩) = 8 := rfl
      have hpc : t.pc ∈ shflPcs := by simpa [h8] using hok
      have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
        simp only [readBits, pure, Except.pure, Except.ok.injEq]
        decide
      obtain ⟨-, -, -, h464, -⟩ := entry_regs (regs := t.regs) hR hF
      have ha : readValue L g t 32 (.reg 464) = .ok (b32 (g % L.block / 32)) := by
        simp [readValue, readReg, h464, pure, Except.pure]
      obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) hc hc hm (by decide)
        (by rw [hp.block]) ha rfl (readBits_imm (n := 0) (by decide))
        (readBits_imm (n := 31) (by decide)) hf
      obtain rfl := Option.some.inj hu
      obtain ⟨x, rfl⟩ := hW.shfl hpc _ _ _ _ _ _ rfl
      refine inv_post hI hc hl h573 rfl hfl hk fun r tg h => ?_
      simp only [evTags, List.lookup] at h
      by_cases h1 : r = d
      · subst h1
        simp only [beq_self_eq_true, Option.some.injEq] at h
        subst h
        exact ⟨.bits 32 x, by simp [PTX.next, setReg], _, rfl⟩
      · simp [beq_false_of_ne h1] at h
  | mem a =>
    by_cases hks : a.kind = .store
    · obtain ⟨_, _, -, rfl⟩ := fires_st hks hf
      unfold PTX.afterStore
      split_ifs
      · exact inv_stay hI rfl hfl rfl
      · refine inv_post hI hc hl h573 rfl hfl (fun _ _ => rfl) fun r tg h => ?_
        simp [evTags, hks] at h
    simp only [hks, ↓reduceIte, Bool.and_eq_true] at hok
    obtain ⟨hL, hcond⟩ := hok
    simp only [loadOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hL
    obtain ⟨⟨⟨⟨⟨⟨hr, hsp⟩, hbase⟩, hkl⟩, hs⟩, hnc⟩, hds⟩ := hL
    obtain ⟨base, wb, hb⟩ : ∃ b w, a.addr.base = .reg b w := by
      revert hbase; cases a.addr.base <;> simp
    obtain ⟨d, hd⟩ : ∃ d, a.dsts = [some d] := by
      revert hds
      rcases a.dsts with _ | ⟨_ | d, _ | _⟩ <;> simp
    obtain ⟨acc, bs, rfl, rfl⟩ := load_fires hr hsp hb hkl hs hnc hf
    obtain ⟨v, hv, hsat⟩ := load_val hW rfl hcond
    have hregs : a.regs = [d] := by simp [MemAccess.regs, hd]
    rw [hregs] at hk ⊢
    have hu : afterLoad t [d] bs = { setReg t d v with pc := t.pc + 1, sub := 0, acc := [] } := by
      simp [afterLoad, hv, hacc, setRegs]
    rw [hu] at hk ⊢
    refine inv_post hI hc hl h573 rfl hfl hk fun r tg h => ?_
    simp only [evTags, hd] at h
    split at h
    · rename_i d' heq
      simp only [List.cons.injEq, Option.some.injEq, and_true] at heq
      subst heq
      simp only [List.lookup] at h
      by_cases h1 : r = d
      · subst h1
        simp only [beq_self_eq_true, Option.some.injEq] at h
        subst h
        exact ⟨v, by simp [setReg], hsat⟩
      · simp [beq_false_of_ne h1] at h
    · simp at h
  | _ => simp [evCls, hn] at hok


end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict

end

end
