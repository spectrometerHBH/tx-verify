-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Core.Values
public import Lemmas.V5.Machine
public import Lemmas.V5.Arith
public import Lemmas.Hw.Isa.Rule
public import Lemmas.Exec.Execution.EventFrameSource
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Cert.TypedRun
public import Lemmas.Hw.Register.EventRegFrame
import Mathlib.Tactic.FinCases
import Lemmas.Hw.Cluster.Unit
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Contracts
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Proof.Lib.WordBits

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
