-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Contracts
public import Kernels.TmlFa4Fwd.Proof.Lib.Tmem
public import Lemmas.Protocol.NoIncRing
public import Lemmas.Hw.CtaBarrier.CtaBarrierIdSourceCount

public section

/-! # The CTA's layout, by name (milestone-2 interface)

State-free names shared by the thread layer (`Ref/`, `Assembly/`) and the upper layers
(`Protocol/`, `Progress/`, `Top/`): the warps' roles, the 34 mbarrier objects of the startup, the
CTA barriers, the shared-memory regions, the Tensor Memory columns (`Tm.InS`, `Tm.InP`,
`Tm.InO` of `Lib/Tmem.lean`) and the per-thread trace counters the protocols count with.

Every name here is a plain function of the launch, the thread index and a trace prefix. Nothing
here mentions a machine state, a program counter or a register. Offsets are from the CTA's shared
base `L.sharedBase`; `Tm.bar L c o` is the mbarrier at offset `o` of CTA `c`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX PTX.V5 PTX.V5.Domain PTX.MbarRing

noncomputable section

/-! ## Threads, warps and roles -/

/-- The thread's index in its CTA. -/
@[expose] def tid (L : Launch) (g : Nat) : Nat := g % L.block

/-- The thread's CTA. -/
@[expose] def cta (L : Launch) (g : Nat) : Nat := g / L.block

/-- The thread's warp index in its CTA (`Thread.warp` of `Ref/Machine.lean`, by `rfl`). -/
@[expose] def warp (L : Launch) (g : Nat) : Nat := g % L.block / 32

/-- The thread's lane in its warp. -/
@[expose] def lane (L : Launch) (g : Nat) : Nat := g % L.block % 32

/-- The row of a softmax or correction thread: its index modulo 128 (`rowIx` of the old tree). -/
@[expose] def row (L : Launch) (g : Nat) : Nat := g % L.block % 128

/-- The Q stage of a softmax thread (warps 0-3: stage 0, warps 4-7: stage 1). -/
@[expose] def softStage (L : Launch) (g : Nat) : Nat := warp L g / 4

/-- The role of warp `w` of a 512-thread CTA (`Role.ofWarp` of `Ref/Machine.lean`). -/
@[expose] def roleOf (w : Nat) : Role :=
  if w < 8 then .softmax
  else if w < 12 then .correction
  else if w = 12 then .mma
  else if w = 13 then .epilogue
  else if w = 14 then .loader false
  else if w = 15 then .loader true
  else .stub .none

/-- Thread `g` runs the softmax role. -/
@[expose] def IsSoft (L : Launch) (g : Nat) : Prop := warp L g < 8

/-- Thread `g` runs the correction role. -/
@[expose] def IsCorr (L : Launch) (g : Nat) : Prop := 8 ≤ warp L g ∧ warp L g < 12

/-- Thread `g` runs the MMA role (warp 12). -/
@[expose] def IsMma (L : Launch) (g : Nat) : Prop := warp L g = 12

/-- Thread `g` runs the output role (warp 13). -/
@[expose] def IsEpi (L : Launch) (g : Nat) : Prop := warp L g = 13

/-- Thread `g` runs a loader role (warp 14: `Q`, Bias and the drain; warp 15: K/V only). -/
@[expose] def IsLd (L : Launch) (g : Nat) : Prop := warp L g = 14 ∨ warp L g = 15

/-! ## The mbarrier objects -/

/-- The 34 mbarrier objects the startup initializes, by family. Offsets and arrival counts are
those of `Protocol/Mbar/Start.lean` of the old tree (and `DECISIONS.md`, "Actual barrier storage
accesses"). -/
inductive Mb where
  /-- Q stage `st` loaded: warp 14's expect-tx arrival and its two TMA copies (count 1). -/
  | qFull (st : Fin 2)
  /-- Q stage `st` released: the MMA lane's commit (count 1). -/
  | qEmpty (st : Fin 2)
  /-- K/V ring slot `j` loaded: the 64 loader lanes' no-increment arrive-ons (count 64). -/
  | kvFull (j : Fin 3)
  /-- K/V ring slot `j` released: the MMA lane's commit (count 1). -/
  | kvEmpty (j : Fin 3)
  /-- Stage `st`'s scores in Tensor Memory: the MMA lane's QK commit (count 1). -/
  | sFull (st : Fin 2)
  /-- Stage `st`'s probabilities stored: 128 softmax and 128 correction lanes (count 256). -/
  | pFull (st : Fin 2)
  /-- Stage `st`'s high probability columns: the stage's four elected softmax lanes (count 4). -/
  | p2Full (st : Fin 2)
  /-- Stage `st`'s output accumulator final: the MMA lane's last commit (count 1). -/
  | oFull (st : Fin 2)
  /-- Stage `st`'s statistics slot returned: the 128 correction lanes (count 128). -/
  | credit (st : Fin 2)
  /-- Stage `st`'s staging buffer written: the 128 correction lanes (count 128). -/
  | ready (st : Fin 2)
  /-- Stage `st`'s staging buffer stored out: the 32 output lanes (count 32). -/
  | free (st : Fin 2)
  /-- Bias stage `st` loaded: warp 14's expect-tx arrival and its TMA copies (count 1). -/
  | biasFull (st : Fin 2)
  /-- Bias stage `st` released: lane 0 of each of the stage's four softmax warps (count 4). -/
  | biasEmpty (st : Fin 2)
  /-- The six initialized objects no instruction names (offsets 128, 136, 160 ... 184). -/
  | unused (k : Fin 6)
  deriving DecidableEq

namespace Mb

/-- The object's offset from the shared base. -/
@[expose] def off : Mb → Nat
  | qFull st => 8 * st.val
  | qEmpty st => 16 + 8 * st.val
  | kvFull j => 32 + 8 * j.val
  | kvEmpty j => 56 + 8 * j.val
  | sFull st => 80 + 8 * st.val
  | pFull st => 96 + 8 * st.val
  | p2Full st => 112 + 8 * st.val
  | oFull st => 144 + 8 * st.val
  | credit st => 192 + 8 * st.val
  | ready st => 208 + 8 * st.val
  | free st => 224 + 8 * st.val
  | biasFull st => 320 + 8 * st.val
  | biasEmpty st => 336 + 8 * st.val
  | unused k => if k.val < 2 then 128 + 8 * k.val else 160 + 8 * (k.val - 2)

/-- The object's expected arrival count at initialization. -/
@[expose] def count : Mb → Nat
  | qFull _ | qEmpty _ | kvEmpty _ | sFull _ | oFull _ | biasFull _ => 1
  | kvFull _ => 64
  | pFull _ => 256
  | p2Full _ | biasEmpty _ => 4
  | credit _ | ready _ => 128
  | free _ => 32
  | unused k => if k.val < 2 then 1 else 128

/-- The parity offset of the object's polls: a poll of an object whose first phase is owned by
its poller (the producer side of a ring) passes on the fresh object with parity 1, so its parity
is `okPolls + 1`; a consumer-side poll waits for phase 0 with parity `okPolls`. The thread layer
proves these offsets per poll site (`ThreadFacts.poll_parity`); a disagreement found there is a
change request on this definition (design `/tmp/tml_v5_m2_design.md`, section "Change requests"). -/
@[expose] def pollOffset : Mb → Nat
  | qEmpty _ | kvEmpty _ | biasEmpty _ | free _ | credit _ => 1
  | _ => 0

/-- The object of CTA `c`. -/
@[expose] def loc (L : Launch) (c : Nat) (b : Mb) : Loc := Tm.bar L c b.off

/-- The 34 objects, in initialization order. -/
@[expose] def all : List Mb :=
  [qFull 0, qFull 1, qEmpty 0, qEmpty 1, kvFull 0, kvFull 1, kvFull 2, kvEmpty 0, kvEmpty 1,
    kvEmpty 2, sFull 0, sFull 1, pFull 0, pFull 1, p2Full 0, p2Full 1, unused 0, unused 1,
    oFull 0, oFull 1, unused 2, unused 3, unused 4, unused 5, credit 0, credit 1, ready 0,
    ready 1, free 0, free 1, biasFull 0, biasFull 1, biasEmpty 0, biasEmpty 1]

end Mb

/-- The mbarrier objects of CTA `c`. -/
@[expose] def IsMbarOf (L : Launch) (c : Nat) (m : Loc) : Prop := ∃ b : Mb, m = b.loc L c

/-! ## CTA barriers (`bar.sync` / `bar.arrive`) -/

/-- Barrier 0: the startup's CTA-wide barrier (all 512 threads, count omitted). -/
@[expose] def barStart : Nat := 0

/-- Barrier 2: the Tensor Memory allocation and deallocation rendezvous of warps 0-12 (416). -/
@[expose] def barTmem : Nat := 2

/-- The thread count of barrier 2. -/
@[expose] def barTmemCount : Nat := 416

/-- The softmax stage barrier of stage `st` (ids 11, 12; the stage's 128 threads). -/
@[expose] def barSoft (st : Nat) : Nat := 11 + st

/-- The statistics barrier of softmax warp `k + 4 st` and correction warp `8 + k` (ids 3-10,
64 threads: the softmax warp arrives, the correction warp syncs). -/
@[expose] def statId (st k : Nat) : Nat := 3 + k + 4 * st

/-- Whether an event is an arrival on CTA barrier `id` (`Execution.isBarId`). -/
abbrev isBarId (id : Nat) (e : Event) : Bool := Execution.isBarId id e

/-! ## Shared memory regions -/

/-- The regions of a CTA's 232448-byte shared window (`DECISIONS.md`, "Q/output shared-memory
reuse"). Staging stage 0 overlaps both Q stages and staging stage 1 the K/V slots. -/
inductive Sh where
  /-- The mbarrier objects (`[0, 240)` and `[320, 352)`). -/
  | mbar
  /-- The Tensor Memory allocation word `[312, 316)`. -/
  | allocWord
  /-- The statistics words `[368, 2416)`. -/
  | stats
  | q (st : Fin 2)
  | staging (st : Fin 2)
  | kv (j : Fin 3)
  | bias (st : Fin 2)
  deriving DecidableEq

namespace Sh

/-- The first byte of a region (for `mbar`, of its first part). -/
@[expose] def base : Sh → Nat
  | mbar => 0
  | allocWord => 312
  | stats => 368
  | q st => 3072 + 32768 * st.val
  | staging st => 3072 + 65536 * st.val
  | kv j => 68608 + 32768 * j.val
  | bias st => 166912 + 32768 * st.val

/-- The size of a region (for `mbar`, of its first part). -/
@[expose] def size : Sh → Nat
  | mbar => 240
  | allocWord => 4
  | stats => 2048
  | q _ => 32768
  | staging _ => 65536
  | kv _ => 32768
  | bias _ => 32768

/-- Byte `l` lies in region `r` of CTA `c`. -/
@[expose] def Contains (L : Launch) (c : Nat) (r : Sh) (l : Loc) : Prop :=
  l.space = .shared ∧ l.cta = c ∧
    ((L.sharedBase + r.base ≤ l.addr ∧ l.addr < L.sharedBase + r.base + r.size) ∨
      (r = mbar ∧ L.sharedBase + 320 ≤ l.addr ∧ l.addr < L.sharedBase + 352))

end Sh

/-- The statistics word `n` (0: the factor and row sum, 1: the row maximum) of stage `st`'s row
`ρ` in CTA `c`. -/
@[expose] def statLoc (L : Launch) (c st ρ n : Nat) : Loc :=
  ⟨.shared, c, L.sharedBase + 368 + 1024 * n + 4 * (128 * st + ρ)⟩

/-- The staging byte `k` of element `d` of stage `st`'s row `ρ` in CTA `c` (FP32 output): four
16384-byte boxes of 32 columns (`d / 32`, the O map's boxes), 128-byte rows, with the 128-byte
swizzle (the 16-byte chunk `d % 32 / 4` of row `ρ` is stored at chunk `d % 32 / 4 ^^^ ρ % 8`).
This is the old tree's `Values.stageLoc` (`TensorSwizzle.offset .b128` at a 1024-aligned box,
`stageLoc_addr`) and the correction lanes' final stores (`Correction.FstIs`). -/
@[expose] def stageLoc (L : Launch) (c st ρ d k : Nat) : Loc :=
  ⟨.shared, c, L.sharedBase + Sh.base (.staging ⟨st % 2, Nat.mod_lt _ (by decide)⟩) +
    16384 * (d / 32) + 128 * ρ + 16 * (d % 32 / 4 ^^^ ρ % 8) + 4 * (d % 4) + k⟩

/-- The CTA's Tensor Memory allocation word (the allocation's result). -/
@[expose] def wordLoc (L : Launch) (c : Nat) : Loc := ⟨.shared, c, L.sharedBase + 312⟩

/-- Byte `2 (d % 8)` of element `d` of row `r` of K/V ring slot `j` of CTA `c`: two 16384-byte
boxes of 64 columns (`d / 64`), 128-byte rows, with the 128-byte swizzle (the 16-byte chunk
`d % 64 / 8` of row `r` is stored at chunk `d % 64 / 8 ^^^ r % 8`). For `d % 8 = 0` it is the
first byte of the 16-byte copy of the row's elements `d … d + 7` (old `KvCp.dst`,
`Values.blockAddr_eq`). -/
@[expose] def kvSlotLoc (L : Launch) (c j r d : Nat) : Loc :=
  ⟨.shared, c, L.sharedBase + Sh.base (.kv ⟨j % 3, Nat.mod_lt _ (by decide)⟩) +
    16384 * (d / 64) + 1024 * (r / 8) + 128 * (r % 8) + 16 * (d % 64 / 8 ^^^ r % 8) +
    2 * (d % 8)⟩

/-- The shared base of box `q` (columns `64 q … 64 q + 63`) of Q stage `st` of CTA `c`. -/
@[expose] def qBoxLoc (L : Launch) (c st q : Nat) : Loc :=
  ⟨.shared, c, L.sharedBase + Sh.base (.q ⟨st % 2, Nat.mod_lt _ (by decide)⟩) + 16384 * q⟩

/-! ## Trace counters

All counters count the events of thread `g` before its event `k` (`(X.tr g).take k`), on objects
of the thread's own CTA. -/

/-- The events of thread `g` before its event `k`. -/
@[expose] def pre (X : Execution) (g k : Nat) : List Event := (X.tr g).take k

/-- Successful polls of object `b` of `g`'s CTA before event `k`. -/
@[expose] def polls (L : Launch) (X : Execution) (g k : Nat) (b : Mb) : Nat :=
  okPolls (b.loc L (cta L g)) (pre X g k)

/-- Arrivals (`mbarrier.arrive`) of `g` on object `b` of its CTA before event `k`. -/
@[expose] def arrs (L : Launch) (X : Execution) (g k : Nat) (b : Mb) : Nat :=
  arrivals (b.loc L (cta L g)) (pre X g k)

/-- Tensor Core commits of `g` to object `b` of its CTA before event `k`. -/
@[expose] def commits (L : Launch) (X : Execution) (g k : Nat) (b : Mb) : Nat :=
  (pre X g k).countP (commitsTo (b.loc L (cta L g)))

/-- Tensor copies of `g` completing on object `b` of its CTA before event `k`. -/
@[expose] def issues (L : Launch) (X : Execution) (g k : Nat) (b : Mb) : Nat :=
  (pre X g k).countP (issuesTo (b.loc L (cta L g)))

/-- No-increment `cp.async` arrive-ons of `g` on object `b` of its CTA before event `k`. -/
@[expose] def arriveOns (L : Launch) (X : Execution) (g k : Nat) (b : Mb) : Nat :=
  (pre X g k).countP (arriveOnTo (b.loc L (cta L g)))

/-- The K/V packets a loader lane has closed before event `k` (its arrive-ons on the three
K/V-full objects): the index of the packet its next copies belong to. Packet `n` is block
`n / 2` of the tile, K for `n % 2 = 0` and V otherwise, in ring slot `n % 3`. -/
@[expose] def kvPackets (L : Launch) (X : Execution) (g k : Nat) : Nat :=
  arriveOns L X g k (.kvFull 0) + arriveOns L X g k (.kvFull 1) + arriveOns L X g k (.kvFull 2)

/-- Arrivals of `g` on CTA barrier `id` before event `k`. -/
@[expose] def bars (X : Execution) (g k id : Nat) : Nat := (pre X g k).countP (isBarId id)

/-- Whether an event is an ordinary `cp.async` copy issue. -/
@[expose] def isCopy (e : Event) : Bool := match e.kind with | .copy _ => true | _ => false

/-- `cp.async` copies of `g` before event `k`. -/
@[expose] def copies (X : Execution) (g k : Nat) : Nat := (pre X g k).countP isCopy

/-- Whether an event is a `tcgen05.mma`. -/
@[expose] def isMmaEv (e : Event) : Bool := match e.kind with | .tc (.mma ..) => true | _ => false

/-- MMAs of `g` before event `k`. -/
@[expose] def mmas (X : Execution) (g k : Nat) : Nat := (pre X g k).countP isMmaEv

/-! ## Positions

`Pos` names the site a thread's machine is at, by the state-free site enumerations of
`Contracts.lean`. The thread layer reads it off a machine state (`Ref/Trace.lean`, `posOf`); the
upper layers use it only through `Iface.View`. -/

/-- A thread's site: the startup's, a role's, or a stub's (a thread whose dispatch is not its
warp's role; excluded by `ThreadFacts.no_stub`). -/
inductive Pos where
  | start (s : Startup.Site)
  | ld (b : Bool) (s : Loader.Site)
  | mma (s : Mma.Site)
  | soft (s : Softmax.Site)
  | corr (s : Correction.Site)
  | epi (s : Epilogue.Site)
  | stub (r : Startup.Entry)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Iface
