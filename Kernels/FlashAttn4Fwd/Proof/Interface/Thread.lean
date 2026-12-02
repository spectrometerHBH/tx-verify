-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.ThreadDef
public import Kernels.FlashAttn4Fwd.Proof.Ref.TileDef
public import Kernels.FlashAttn4Fwd.Data.TensorMaps
public import Lemmas.V5.Progress.Cluster
public import Lemmas.V5.Machine
public import Lemmas.V5.Domain.Trace
public import Lemmas.V5.Core.Values
public import Lemmas.Hw.Tmem.PairProtocol
public import Lemmas.Protocol.NamedBarWarp
public import Lemmas.Exec.Order.WarpBarOrdinal
public import Lemmas.Exec.Order.ElectOrdinal
public import Lemmas.Arith.Real.Softmax

public section

/-! # What the thread layer exports

This file states every interface structure of the thread layer: it depends only on the thread
machine's definition (`Ref/ThreadDef`) and the schedule and tile definitions (`Ref/TileDef`), so the
protocol layer builds on it without the role proofs.

## The machine, the routing and the prologue

The layers above the thread layer speak of a thread's events through its machine's state before
each event (`Frame.stateAt (code L) X g k`). This draft holds the fields about the machine, the
routing of warps to roles and the prologue (barrier initializations, their fences, the cluster
barrier); the role fields (rings, Tensor Memory, statistics, output staging, exit and rank)
are added with the roles' run invariants.

`PrologueFacts` is proved for every consistent execution (`prologueFacts`, with the role
proofs); `ThreadFacts`
adds the fields that need every role: that the machine follows every thread (`tracked`, which
holds once every role is composed) and that no role initializes a barrier or uses the cluster
barrier (`init_site`, `cluster_ops`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The thread layer's facts about the machine, the routing and the prologue. -/
structure PrologueFacts (L : Launch) (X : Execution) : Prop where
  /-- Every launched thread is simulated by its machine. -/
  sound : ∀ g < L.threads, (code L g).Sound
  /-- A thread in a role runs it on a warp of that role. -/
  role_warp : ∀ {g k : Nat} {r : Role}, g < L.threads → St L X g k = some (some (.inr r)) →
    r.kind.Warp (warpOf L g)
  /-- Along the prologue: the prologue's run invariant (event kinds, the barriers initialized,
  each once, before the second fence, the fences and cluster-barrier operations so far). -/
  prologue_run : ∀ {g k : Nat} {p : Prologue.D}, g < L.threads →
    St L X g k = some (some (.inl p)) → Prologue.Run L g p ((X.tr g).take k)

/-- The thread layer's facts (draft). -/
structure ThreadFacts (L : Launch) (X : Execution) : Prop extends PrologueFacts L X where
  /-- Every thread is followed by its machine at each of its events. -/
  tracked : Frame.Tracked (code L) X
  /-- Every barrier initialization is the prologue's: warp 0's elected lane initializes the 36
  barriers of its CTA, warp 12's elected lane the handshake barrier, each with its count. -/
  init_site : ∀ {g k pc : Nat} {m : Loc} {c : Nat}, g < L.threads →
    X.get (g, k) = some ⟨pc, .mbInit m c⟩ →
      ∃ b : FBar, m = b.loc L (ctaOf L g) ∧ c = b.count ∧
        (b = .dealloc → warpOf L g = 12) ∧ (b ≠ .dealloc → warpOf L g = 0)
  /-- A thread's cluster-barrier operations are the prologue's arrival and wait, in that order,
  and every later event of the thread is its role's. -/
  cluster_ops : ∀ {g : Nat}, g < L.threads →
    ((X.tr g).filter (fun e => Prologue.isCluster e.kind)).length ≤ 2

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the cluster start

Every thread runs the prologue first: shuffles, elections, the barrier initializations of warps
0 and 12 and the two `fence.mbarrier_init.release.cluster`; then the start cluster barrier, a
`barrier.cluster.arrive.relaxed` (`.arrive false false`: relaxed, not aligned) and a
`barrier.cluster.wait` (`.wait false`), its only cluster-barrier operations; every other event
(but undefined behaviour) follows the wait. `clFirst X g` is the index of thread `g`'s first
cluster-barrier operation. The fields are facts of each thread's own events (`ClusterFacts`),
proved from the prologue's run invariant and the roles' (which have no cluster-barrier operation
and start after the wait). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The index of thread `g`'s first cluster-barrier operation (`V5.Progress.clFirst`). -/
scoped notation "clFirst" => V5.Progress.clFirst

/-- The kinds of the prologue's events, which come before the start cluster barrier: shuffles,
elections, barrier initializations, their fences and the cluster-barrier operations. (The roles
also shuffle and elect, after the wait.) -/
@[expose] def PreKind : Kind → Prop
  | .shfl .. | .elect .. | .mbInit .. | .fenceMbarInit | .cluster _ => True
  | _ => False

/-- The cluster start, from the threads' own events. -/
structure ClusterFacts (L : Launch) (X : Execution) : Prop where
  /-- The first cluster-barrier operation is the relaxed, unaligned arrival. -/
  arrive : ∀ {g : Nat}, g < L.threads → clFirst X g < (X.tr g).length →
    ∃ pc, X.get (g, clFirst X g) = some ⟨pc, .cluster (.arrive false false)⟩
  /-- The next event is the unaligned wait. -/
  wait : ∀ {g : Nat}, g < L.threads → clFirst X g + 1 < (X.tr g).length →
    ∃ pc, X.get (g, clFirst X g + 1) = some ⟨pc, .cluster (.wait false)⟩
  /-- These are the thread's only cluster-barrier operations. -/
  cl_only : ∀ {g k pc : Nat} {op : ClusterOp}, g < L.threads →
    X.get (g, k) = some ⟨pc, .cluster op⟩ → k = clFirst X g ∨ k = clFirst X g + 1
  /-- Every event of a kind other than the prologue's (and other than undefined behaviour)
  follows the wait. -/
  post : ∀ {g j : Nat} {ev : Event}, g < L.threads → X.get (g, j) = some ev →
    ¬ PreKind ev.kind → (∀ f, ev.kind ≠ .ub f) → clFirst X g + 1 < j
  /-- A thread that reaches the arrival shuffled first (`shfl_0`, the shared base). -/
  shfl0 : ∀ {g : Nat}, g < L.threads → clFirst X g < (X.tr g).length →
    0 < clFirst X g ∧ ∃ pc md a b c r o, X.get (g, 0) = some ⟨pc, .shfl md a b c r o⟩
  /-- In a thread that reaches the arrival, a barrier initialization is followed by a
  `fence.mbarrier_init` before the arrival. -/
  fence : ∀ {g a pc c : Nat} {m : Loc}, g < L.threads → clFirst X g < (X.tr g).length →
    X.get (g, a) = some ⟨pc, .mbInit m c⟩ →
      ∃ f pcf, a < f ∧ f < clFirst X g ∧ X.get (g, f) = some ⟨pcf, .fenceMbarInit⟩
  /-- Every barrier initialization is of a table barrier of the thread's CTA, with its count:
  warp 12's of the handshake barrier, warp 0's of the others. -/
  init_site : ∀ {g k pc c : Nat} {m : Loc}, g < L.threads →
    X.get (g, k) = some ⟨pc, .mbInit m c⟩ →
      ∃ b : FBar, m = b.loc L (ctaOf L g) ∧ c = b.count ∧
        (b = .dealloc → warpOf L g = 12) ∧ (b ≠ .dealloc → warpOf L g = 0)

/-- The kernel's threads synchronize at a cluster start barrier (`V5.Progress.ClusterStart`). -/
theorem ClusterFacts.toStart {L : Launch} {X : Execution} (hc : ClusterFacts L X) :
    V5.Progress.ClusterStart L X :=
  ⟨hc.arrive, hc.wait, hc.cl_only, fun hg hj => hc.post hg hj id fun _ h => by cases h⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the Q and KV rings

The loader (warp 14) of each CTA of a pair fills two rings that the leader CTA's MMA warp
(warp 12 of the even CTA) reads:

* the **Q ring**: stage `st < 2` holds the item's Q tile half `st`, 32768 bytes per CTA from
  offset `68608 + 32768 st`; full barrier `qFull st` (`+8 st`), empty barrier `qEmpty st`
  (`+16 + 8 st`); one use per item;
* the **KV ring**: slot `s < 6` holds a K or a V block, 16384 bytes per CTA from offset
  `134144 + 16384 s`; full barrier `kvFull s` (`+32 + 8 s`), empty barrier `kvEmpty s`
  (`+80 + 8 s`); `2 n` uses per item, K and V alternating, so the even slots hold K blocks
  (two copies of 8192 bytes per CTA) and the odd slots V blocks (one copy of 16384 bytes).

Per use, the leader CTA's loader arrives once on the leader's full barrier expecting the bytes
of both CTAs' copies (`useBytes`: 65536 for a Q stage, 32768 for a KV slot), and each CTA's
loader issues its copies completing on that barrier (`copies`, `copyBytes`; the odd CTA's
copies name the leader's barrier through the peer bit). The leader's MMA warp polls the full
barrier, reads the slot, and commits once to its CTA's empty barrier, multicast to the empty
barrier of both CTAs, which each CTA's loader polls before its next use of the slot (its first
poll passes on the fresh barrier, `FBar.pollOffset`). After its items, the loader polls the six
KV empty barriers and the Q stage 1 empty barrier once more (the drain), and the leader's loader
arrives once more on `qFull 1`, without copies.

Only the lane an election returned arrives, copies or commits (`LeadAt`: an earlier
`elect.sync` with the full member mask returned the thread's lane); every lane of the loader and
of the leader's MMA warp polls. The fields are event-level facts of single threads, from the
run invariants of the loader (`Loader.Counts`) and of the MMA warp (`Mma.Counts`), and the
placement facts of the copies' and MMAs' shared-memory footprints: a copy is of the use of its
loader's last empty poll (`issue_use`), only copies write a ring region (`only_copies`), and
before the commit of a use the use's MMAs read every byte of the slot in both CTAs (`cover`).
Warp 0's elected lane initializes every ring barrier of its CTA once, before its cluster
arrival (`init`, `init_done`, from the prologue's run invariant).

`RingCopies` names each copy's map, coordinates and destination (`copySpec`) as a function of
its loader's earlier copies on the slot: copy `j` of use `u` loads, for the use's item
(`useItem`) and KV block (`useBlock`), the Q rows `512 m + 256 st + 128 r` or the K rows
`128 blk + 64 r` at head-dimension columns `64 j`, or the V rows `128 blk` at columns `64 r`
(`r` the CTA's rank), into box `j` of the region (from the loader's `loader_copy` fact and the
launch's maps, D-TMAP-BOX). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace FBar

/-- The barriers of the Q and KV rings. -/
@[expose] def ring : FBar → Bool
  | .qFull _ | .qEmpty _ | .kvFull _ | .kvEmpty _ => true
  | _ => false

/-- The full barriers of the rings. -/
@[expose] def isFull : FBar → Bool
  | .qFull _ | .kvFull _ => true
  | _ => false

/-- The empty barriers of the rings. -/
@[expose] def isEmpty : FBar → Bool
  | .qEmpty _ | .kvEmpty _ => true
  | _ => false

/-- A ring barrier's partner: the empty barrier of a full one, and the reverse. -/
@[expose] def partner : FBar → FBar
  | .qFull st => .qEmpty st
  | .qEmpty st => .qFull st
  | .kvFull s => .kvEmpty s
  | .kvEmpty s => .kvFull s
  | b => b

/-- The copies of each CTA per use of a full barrier: two Q boxes, two K boxes (even KV slots),
one V box (odd KV slots). -/
@[expose] def copies : FBar → Nat
  | .qFull _ => 2
  | .kvFull s => if s.val % 2 = 0 then 2 else 1
  | _ => 0

/-- The bytes of each copy on a full barrier. -/
@[expose] def copyBytes : FBar → Nat
  | .qFull _ => 16384
  | .kvFull s => if s.val % 2 = 0 then 8192 else 16384
  | _ => 0

/-- The bytes a use of a full barrier expects: both CTAs' copies. -/
@[expose] def useBytes (b : FBar) : Nat := 2 * b.copies * b.copyBytes

/-- The offset of the shared-memory region a full barrier guards, in each CTA. -/
@[expose] def regionOff : FBar → Nat
  | .qFull st => 68608 + 32768 * st.val
  | .kvFull s => 134144 + 16384 * s.val
  | _ => 0

/-- The size of the region a full barrier guards, in each CTA. -/
@[expose] def regionSize : FBar → Nat
  | .qFull _ => 32768
  | .kvFull _ => 16384
  | _ => 0

theorem useBytes_q (st : Fin 2) : (FBar.qFull st).useBytes = 65536 := by
  simp only [useBytes, copies, copyBytes]

theorem useBytes_kv (s : Fin 6) : (FBar.kvFull s).useBytes = 32768 := by
  simp only [useBytes, copies, copyBytes]
  split_ifs <;> simp

end FBar

/-- Byte `l` lies in the region of full barrier `b` in CTA `cta`. -/
@[expose] def InRegion (L : Launch) (cta : Nat) (b : FBar) (l : Loc) : Prop :=
  l.space = .shared ∧ l.cta = cta ∧ L.sharedBase + b.regionOff ≤ l.addr ∧
    l.addr < L.sharedBase + b.regionOff + b.regionSize

/-- The even CTA of thread `g`'s pair, whose full barriers the copies complete on. -/
@[expose] def pairBase (L : Launch) (g : Nat) : Nat := 2 * (ctaOf L g / 2)

/-- An election of thread `g` before its event `k`, with the full member mask, returned its
lane. -/
@[expose] def LeadAt (L : Launch) (X : Execution) (g k : Nat) : Prop :=
  ∃ j < k, ∃ pc inst, X.Elect (g, j) pc 4294967295 inst (laneOf L g)

/-- The thread layer's facts for the Q and KV rings. -/
structure RingFacts (L : Launch) (X : Execution) : Prop where
  /-- A poll of a ring barrier of CTA `c` is a thread of `c`'s: of the even CTA's MMA warp for a
  full barrier, of the loader for an empty one. Its parity is that of its thread's earlier
  successful polls of the barrier plus the barrier's poll offset, and a successful one
  acquires at cluster scope (every ring poll site is a `.cta`-scoped acquire wait that
  `Assumptions.clusterMbar` widens: `fullWaits`, `commitWaits`). -/
  poll : ∀ {g k pc p c : Nat} {b : FBar} {ok acq : Bool} {sc : MbarScope}, g < L.threads →
    X.get (g, k) = some ⟨pc, .wait (b.loc L c) p ok acq sc⟩ → b.ring →
      c = ctaOf L g ∧ (b.isFull → warpOf L g = 12 ∧ ctaOf L g % 2 = 0) ∧
      (b.isEmpty → warpOf L g = 14) ∧
      p % 2 = (okPolls (b.loc L c) ((X.tr g).take k) + b.pollOffset) % 2 ∧
      (ok = true → acq = true ∧ sc = .cluster)
  /-- Every successful poll is the poll of a canonical spin (DEP-CANONICAL-SPIN). -/
  spins : ∀ {g k pc p : Nat} {m : Loc} {acq : Bool} {sc : MbarScope}, g < L.threads →
    X.get (g, k) = some ⟨pc, .wait m p true acq sc⟩ → ∃ exit, kernel.CanonicalSpin pc exit
  /-- An arrival on a ring barrier is the leader CTA's elected loader lane's, on a full barrier
  of its CTA, with one unit expecting the use's bytes, after more successful polls of the
  partner empty barrier than its earlier arrivals on the full barrier. -/
  arrive : ∀ {g k pc tx cnt c : Nat} {b : FBar} {rel : Bool} {sc : MbarScope}, g < L.threads →
    X.get (g, k) = some ⟨pc, .arrive (b.loc L c) tx cnt rel sc⟩ → b.ring →
      b.isFull ∧ c = ctaOf L g ∧ ctaOf L g % 2 = 0 ∧ warpOf L g = 14 ∧ LeadAt L X g k ∧
      tx = b.useBytes ∧ cnt = 1 ∧
      arrivals (b.loc L c) ((X.tr g).take k) + 1 ≤ okPolls (b.partner.loc L c) ((X.tr g).take k)
  /-- A copy completing on a ring barrier is an elected loader lane's, on a full barrier of the
  even CTA of its pair, of the barrier's copy bytes; it has fewer earlier such copies than the
  barrier's copies per successful poll of the partner empty barrier of its own CTA. -/
  issue : ∀ {g k pc a c : Nat} {b : FBar} {sp : TensorCopy.Spec}, g < L.threads →
    X.get (g, k) = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar = b.loc L c → b.ring →
      b.isFull ∧ c = pairBase L g ∧ warpOf L g = 14 ∧ LeadAt L X g k ∧
      TensorTransfer.bytes sp.descriptor = b.copyBytes ∧
      ((X.tr g).take k).countP (issuesTo (b.loc L c)) + 1 ≤
        b.copies * okPolls (b.partner.loc L (ctaOf L g)) ((X.tr g).take k)
  /-- A copy on a ring full barrier is of the use of its thread's last successful poll of the
  partner empty barrier of its CTA: its earlier copies there over the barrier's copies per use
  are one fewer than those polls. -/
  issue_use : ∀ {g k pc a c : Nat} {b : FBar} {sp : TensorCopy.Spec}, g < L.threads →
    X.get (g, k) = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar = b.loc L c → b.ring →
      ((X.tr g).take k).countP (issuesTo (b.loc L c)) / b.copies + 1 =
        okPolls (b.partner.loc L (ctaOf L g)) ((X.tr g).take k)
  /-- A commit notifying a ring barrier is the leader CTA's elected MMA lane's, to an empty
  barrier of its CTA, multicast over the pair from its CTA (the cluster base, of a cluster of
  two); it follows more successful polls of the partner full barrier than its earlier commits
  to the empty barrier. -/
  commit : ∀ {g k pc c : Nat} {b : FBar} {sp : TcCommit.Spec} {r : Fin 16}, g < L.threads →
    X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩ → TcCommit.target sp r = some (b.loc L c) →
    b.ring →
      b.isEmpty ∧ warpOf L g = 12 ∧ ctaOf L g % 2 = 0 ∧ LeadAt L X g k ∧
      sp.mbar = b.loc L (ctaOf L g) ∧ sp.clusterBase = ctaOf L g ∧ sp.clusterSize = 2 ∧
      ((X.tr g).take k).countP (commitsTo sp.mbar) + 1 ≤
        okPolls (b.partner.loc L (ctaOf L g)) ((X.tr g).take k)
  /-- A tensor write is a copy's on a ring full barrier of its pair's even CTA, into that
  barrier's region of its own CTA. -/
  write : ∀ {g k x y z : Nat} {l : Loc}, AsyncCovers X (g, k) (.write (.load x y z)) l →
      ∃ pc a sp, ∃ b : FBar, X.get (g, k) = some ⟨pc, .tensorIssue a sp⟩ ∧ b.isFull ∧
        sp.mbar = b.loc L (pairBase L g) ∧ InRegion L (ctaOf L g) b l
  /-- Every memory write of a byte in a ring region is a tensor copy's. -/
  only_copies : ∀ {w : AsyncCopy.Ref} {a : Acc} {bs : List Byte} {c : Nat} {b : FBar} {l : Loc},
    X.MemWrites w a bs → a.Covers l → b.isFull → InRegion L c b l →
      ∃ i x y z, w = .async i (.write (.load x y z))
  /-- An MMA operand read of a byte in a ring region of CTA `c` is a `cta_group::2` MMA's
  (`PairTc`) by an elected lane of the MMA warp of `c`'s even CTA, between its successful poll of
  the region's full barrier and its commit to the partner empty barrier of that use. -/
  read : ∀ {g k c : Nat} {b : FBar} {isB : Bool} {idx : Nat} {l : Loc},
    AsyncCovers X (g, k) (.mmaRead isB idx) l → b.isFull → InRegion L c b l →
      PairTc X (g, k) ∧ warpOf L g = 12 ∧ ctaOf L g = 2 * (c / 2) ∧ LeadAt L X g k ∧
      ((X.tr g).take k).countP (commitsTo (b.partner.loc L (ctaOf L g))) + 1 ≤
        okPolls (b.loc L (ctaOf L g)) ((X.tr g).take k)
  /-- Before the leader MMA lane's commit to a ring empty barrier, MMAs of the commit's use (as
  many earlier commits to the barrier) read every byte of the partner full barrier's region in
  both CTAs of the pair; each has read it once a wait observes its completion. -/
  cover : ∀ {g jc pc c : Nat} {b : FBar} {sp : TcCommit.Spec} {l : Loc}, g < L.threads →
    X.get (g, jc) = some ⟨pc, .tc (.commit sp)⟩ → b.isFull →
    sp.mbar = b.partner.loc L (ctaOf L g) → InRegion L c b l → c / 2 = ctaOf L g / 2 →
      ∃ kR isB idx, kR < jc ∧ X.TcAsync (g, kR) ∧
        ((X.tr g).take kR).countP (commitsTo sp.mbar) =
          ((X.tr g).take jc).countP (commitsTo sp.mbar) ∧
        AsyncCovers X (g, kR) (.mmaRead isB idx) l ∧
        ∀ w ws, AsyncCopy.AsyncObserved X (g, kR) .mmaDone w true ws →
          X.AsyncPresent (g, kR) (.mmaRead isB idx)
  /-- At its exit, an elected loader lane has polled every ring empty barrier but Q stage 0's
  once more than its uses of the partner full barrier (the drain): its copies there are the
  barrier's copies per use times its successful polls, less one use. -/
  drain : ∀ {g k pc : Nat} {b : FBar}, g < L.threads → X.get (g, k) = some ⟨pc, .exit⟩ →
    warpOf L g = 14 → LeadAt L X g k → b.isFull → b ≠ .qFull 0 →
      (X.tr g).countP (issuesTo (b.loc L (pairBase L g))) + b.copies =
        b.copies * okPolls (b.partner.loc L (ctaOf L g)) (X.tr g)
  /-- An initialization of a ring barrier is an elected lane's, its thread's only one of the
  barrier. -/
  init : ∀ {g k pc c n : Nat} {b : FBar}, g < L.threads →
    X.get (g, k) = some ⟨pc, .mbInit (b.loc L c) n⟩ → b.ring →
      LeadAt L X g k ∧
        ∀ k' pc' n', X.get (g, k') = some ⟨pc', .mbInit (b.loc L c) n'⟩ → k' = k
  /-- A thread of warp 0 that reaches its cluster arrival initialized every ring barrier of its
  CTA before it, unless a full-mask election before it returned another lane. -/
  init_done : ∀ {g : Nat}, g < L.threads → warpOf L g = 0 → clFirst X g < (X.tr g).length →
    (∀ b : FBar, b.ring → ∃ k < clFirst X g, ∃ pc n,
      X.get (g, k) = some ⟨pc, .mbInit (b.loc L (ctaOf L g)) n⟩) ∨
    ∃ k < clFirst X g, ∃ pc inst l, X.Elect (g, k) pc 4294967295 inst l ∧ l ≠ laneOf L g

/-! ### The copies' tensor maps and coordinates -/

/-- The KV blocks of an item: `ceil(seqlen_k / 128)`. -/
@[expose] def kvBlocks (P : Params) : Nat := (P.sk + 127) / 128

/-- The tensor map of the copies on full barrier `b`: Q for a Q stage, K for an even KV slot,
V for an odd one. -/
@[expose] def copyMap (P : Params) : FBar → TensorDescriptor.Descriptor 3
  | .kvFull s =>
    if s.val % 2 = 0 then FlashAttn4Fwd.mapK P.kBase P.sk P.h P.b P.kFill P.kClass
    else FlashAttn4Fwd.mapV P.vBase P.sk P.h P.b P.vFill P.vClass
  | _ => FlashAttn4Fwd.mapQ P.qBase P.sq P.h P.b P.qFill P.qClass

/-- The item (of the cluster's schedule) of use `u` of full barrier `b`: the use itself for a Q
stage (one use per item); for KV slot `s` the ring's use `6 u + s` over the item's `2 n`
uses. -/
@[expose] def useItem (P : Params) (b : FBar) (u : Nat) : Nat :=
  match b with
  | .kvFull s => (6 * u + s.val) / (2 * kvBlocks P)
  | _ => u

/-- The KV block of use `u` of KV slot `s`: the item's uses are its blocks `n - 1, …, 0`, K
before V. -/
@[expose] def useBlock (P : Params) (b : FBar) (u : Nat) : Nat :=
  match b with
  | .kvFull s => kvBlocks P - 1 - (6 * u + s.val) % (2 * kvBlocks P) / 2
  | _ => 0

/-- The coordinates `{d, row, head, batch}` of copy `j` of use `u` of full barrier `b` by
thread `g` (rank `r` of its pair; batch, head and query block of the use's item): Q rows
`512 m + 256 st + 128 r`, head-dimension columns `64 j`; K rows `128 blk + 64 r`, columns
`64 j`; V rows `128 blk`, columns `64 r` (fa4-structure §2, §6-§7; D-TMAP-BOX). -/
@[expose] def copyOrigin (P : Params) (L : Launch) (g : Nat) (b : FBar) (u j : Nat) : Fin 4 → Int :=
  let w := coordsOf L (workOf L g (useItem P b u))
  let r := ctaOf L g % 2
  let blk := useBlock P b u
  match b with
  | .qFull st => ![((64 * j : Nat) : Int), ((512 * w.2.2 + 256 * st.val + 128 * r : Nat) : Int),
      (w.2.1 : Int), (w.1 : Int)]
  | .kvFull s =>
    if s.val % 2 = 0 then
      ![((64 * j : Nat) : Int), ((128 * blk + 64 * r : Nat) : Int), (w.2.1 : Int), (w.1 : Int)]
    else ![((64 * r : Nat) : Int), ((128 * blk : Nat) : Int), (w.2.1 : Int), (w.1 : Int)]
  | _ => fun _ => 0

/-- The copy by thread `g` on full barrier `b` with `cnt` earlier ones there: copy
`j = cnt % copies` of use `cnt / copies`, of its map at the use's coordinates, into box `j` of
the barrier's region of the thread's CTA (`copyBytes` apart), completing on the barrier of its
pair's even CTA, a `cta_group::2` copy through a `.shared::cluster` address. -/
@[expose]
def copySpec (P : Params) (L : Launch) (g : Nat) (b : FBar) (cnt : Nat) : TensorCopy.Spec :=
  ⟨⟨3, copyMap P b, copyOrigin P L g b (cnt / b.copies) (cnt % b.copies),
    ⟨.shared, ctaOf L g, L.sharedBase + b.regionOff + cnt % b.copies * b.copyBytes⟩, none⟩,
    b.loc L (pairBase L g), true, .two⟩

/-- The thread layer's facts of the copies' maps and coordinates (from the loader's run
invariant, `loader_copy`, and the launch's maps). -/
structure RingCopies (P : Params) (L : Launch) (X : Execution) : Prop where
  /-- A copy on a ring full barrier is `copySpec` of its thread and its earlier copies there. -/
  copy : ∀ {g k pc a c : Nat} {b : FBar} {sp : TensorCopy.Spec}, g < L.threads →
    X.get (g, k) = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar = b.loc L c → b.isFull →
      sp = copySpec P L g b (((X.tr g).take k).countP (issuesTo (b.loc L c)))

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the Tensor Memory allocation

Warp 12 of each CTA makes the CTA pair's Tensor Memory resource operations (`cta_group::2`): it
allocates all 512 columns into the base word `+328` (`baseLoc`), reads the word back after
`bar.sync 2`, relinquishes its permit after the item loop, and, after `bar.sync 2`, the
handshake on the peer CTA's `+320` barrier and the wait on its own, deallocates the column it
read. The handshake barrier `+320` (`FBar.dealloc`, count 32) is a one-phase barrier: each lane
of the peer CTA's warp 12 arrives on it once, with one arrival and no transaction bytes, and only
the CTA's own warp 12 polls it, at parity 0; no tensor copy, commit, bulk copy, cancellation
request or invalidation names it.

The fields are facts of each thread's own events (`TmemFacts`), proved from the MMA role's run
invariant and the other roles' (whose copies, commits and arrivals name other barriers). The value
a lane of warp 12 reads back from the base word is lane 0's store after its allocation
(`TmemAlloc.BaseRead`), a premise of the thread layer that the base-word protocol proves. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof Tmem.Pair PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The base word of CTA `cta`, where warp 12's allocation stores the Tensor Memory address. -/
@[expose] def baseLoc (L : Launch) (cta : Nat) : Loc := ⟨.shared, cta, L.sharedBase + 328⟩

/-- The other CTA of `cta`'s pair. -/
@[expose] def pairCta (cta : Nat) : Nat := cta / 2 * 2 + (1 - cta % 2)

/-- The Tensor Memory allocation and its handshake, from the threads' own events. -/
structure TmemFacts (L : Launch) (X : Execution) : Prop where
  /-- A resource operation is warp 12's, in group two, of the shape its count gives
  (allocate 512 columns, relinquish, deallocate 512 columns); an allocation stores into the base
  word. -/
  event : ∀ {g k pc : Nat} {grp : CtaGroup} {dst : Option Loc} {act : Tmem.Request},
    g < L.threads → X.get (g, k) = some ⟨pc, .tc (.resource grp dst act)⟩ →
      warpOf L g = 12 ∧ grp = .two ∧ TmemShape (tmemOps ((X.tr g).take k)) act ∧
        ∀ n, act = .alloc n → dst = some (baseLoc L (ctaOf L g))
  /-- A thread of warp 12 exits after its three resource operations. -/
  exit : ∀ {g k pc : Nat}, g < L.threads → warpOf L g = 12 →
    X.get (g, k) = some ⟨pc, .exit⟩ → tmemOps ((X.tr g).take k) = 3
  /-- A deallocation frees the column its thread read from its CTA's base word before it: the
  32-bit value of the read's bytes. -/
  dealloc_base : ∀ {g k pc : Nat} {grp : CtaGroup} {dst : Option Loc} {a n : Nat},
    g < L.threads → X.get (g, k) = some ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩ →
      ∃ j < k, ∃ pcr ra bs, X.get (g, j) = some ⟨pcr, .rd ra bs⟩ ∧
        ra.loc = baseLoc L (ctaOf L g) ∧ ra.size = 4 ∧
        ∀ col, bs = (b32 col).toBytes.map some → a = col % 2 ^ 32
  /-- An arrival on a CTA's handshake barrier is one arrival without transaction bytes, by a
  thread of warp 12 of the other CTA of the pair, its only arrival on that barrier. -/
  hs_arrive : ∀ {g k pc tx c cta : Nat} {m : Loc} {rel : Bool} {sc : MbarScope},
    g < L.threads → X.get (g, k) = some ⟨pc, .arrive m tx c rel sc⟩ →
    m = FBar.loc L cta .dealloc →
      warpOf L g = 12 ∧ cta = pairCta (ctaOf L g) ∧ tx = 0 ∧ c = 1 ∧
        ∀ k' pc' tx' c' rel' sc', X.get (g, k') = some ⟨pc', .arrive m tx' c' rel' sc'⟩ → k' = k
  /-- A poll of a CTA's handshake barrier is of parity 0, by a thread of the CTA's warp 12. -/
  hs_wait : ∀ {g k pc p cta : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope},
    g < L.threads → X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
    m = FBar.loc L cta .dealloc → warpOf L g = 12 ∧ cta = ctaOf L g ∧ p = 0
  /-- No tensor copy completes on a handshake barrier. -/
  hs_tensor : ∀ {i : EvId} {pc a cta : Nat} {sp : TensorCopy.Spec},
    X.get i = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar ≠ FBar.loc L cta .dealloc
  /-- No commit arrives on a handshake barrier. -/
  hs_commit : ∀ {i : EvId} {pc cta : Nat} {sp : TcCommit.Spec} {rank : Fin 16},
    X.get i = some ⟨pc, .tc (.commit sp)⟩ → TcCommit.target sp rank ≠ some (FBar.loc L cta .dealloc)
  /-- The kernel has no linear copy, cancellation request or barrier invalidation. -/
  no_bulk : ∀ {i : EvId} {pc : Nat} {s : AsyncCopy.Spec}, X.get i ≠ some ⟨pc, .copy s⟩
  no_clc : ∀ {i : EvId} {pc : Nat} {sp : Clc.Spec} {tg : List Nat},
    X.get i ≠ some ⟨pc, .clcIssue sp tg⟩
  no_inval : ∀ {i : EvId} {pc : Nat} {m : Loc}, X.get i ≠ some ⟨pc, .mbInval m⟩
  /-- The kernel has no `cp.async.mbarrier.arrive`. -/
  no_arriveOn : ∀ {i : EvId} {pc : Nat} {m : Loc} {noinc : Bool},
    X.get i ≠ some ⟨pc, .asyncArrive m noinc⟩
  /-- The kernel has no bulk prefetch. -/
  no_prefetch : ∀ {i : EvId} {pc : Nat} {a : Acc}, X.get i ≠ some ⟨pc, .bulkPrefetch a⟩
  /-- The kernel has no atomic read-modify-write. -/
  no_rmw : ∀ {i : EvId} {pc : Nat} {a : Acc} {old : List (Option Byte)} {new : Option (List Byte)},
    X.get i ≠ some ⟨pc, .rmw a old new⟩

namespace TmemAlloc

/-- Lane 0 of warp 12 of CTA `cta`. -/
abbrev lane0 (L : Launch) (cta : Nat) : Nat := cta * L.block + 12 * 32

/-- **The base word's value**: a read of a CTA's base word by its warp 12 returns the bytes of
the store that lane 0 of the CTA's warp 12 made right after an allocation. -/
@[expose] def BaseRead (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}, g < L.threads →
    X.get (g, k) = some ⟨pc, .rd a bs⟩ → a.loc = baseLoc L (ctaOf L g) → a.size = 4 →
    warpOf L g = 12 →
      ∃ j pca grp dst n pcw wa wbs,
        X.get (lane0 L (ctaOf L g), j) = some ⟨pca, .tc (.resource grp dst (.alloc n))⟩ ∧
        X.get (lane0 L (ctaOf L g), j + 1) = some ⟨pcw, .wr wa wbs⟩ ∧ bs = wbs.map some

end TmemAlloc

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the asynchronous branches of safety

The facts of single threads that the mbarrier, tensor-copy, tensor-allocation and shared-lifetime
branches of `Unsafe` need beyond the protocols' interfaces (`RingFacts`, `TmemFacts`,
`OutputFacts`, `ClusterFacts`):

* **Barriers.** Every mbarrier operation of a thread (arrival, poll, commit target) names a barrier
  of the table (`FBar`) in a CTA of the thread's pair (`mbar_pair`); every tensor copy completes on
  a ring barrier (`copy_ring`). (The initializations are `InitFacts`.)
* **Places.** A thread's shared accesses are of its own CTA (`access_own`); an MMA's operands are
  in its pair (`mma_pair`); a tensor store reads its own CTA (`store_base`).
* **Boxes.** A copy loads for an item its loader started (`copy_started`): the use's work item is
  below the item count; a tensor store's box is inside the O map (`store_bounds`); the kernel
  issues no tensor prefetch (`no_prefetch`).

The fields are proved from the roles' run invariants (the sites of their barrier operations,
copies, MMAs and stores). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The thread layer's facts for the asynchronous branches. -/
structure AsyncFacts (P : Params) (L : Launch) (X : Execution) : Prop where
  /-- Every mbarrier operation (arrival, poll, commit target, invalidation) names a table barrier
  of a CTA of its issuer's pair. -/
  mbar_pair : ∀ {e : EvId} {m : Loc}, X.UsesMbar e m →
    ∃ (b : FBar) (c : Nat), m = b.loc L c ∧ c / 2 = ctaOf L e.1 / 2
  /-- Every tensor copy completes on a ring barrier. -/
  copy_ring : ∀ {i : EvId} {pc a : Nat} {sp : TensorCopy.Spec},
    X.get i = some ⟨pc, .tensorIssue a sp⟩ → ∃ (b : FBar) (c : Nat), b.ring ∧ sp.mbar = b.loc L c
  /-- A thread's shared accesses are of its own CTA. -/
  access_own : ∀ {g k : Nat} {a : Acc} {w : Bool}, X.Access (g, k) a w → a.loc.space = .shared →
    a.loc.cta = ctaOf L g
  /-- An MMA's operand CTAs are in its issuer's pair. -/
  mma_pair : ∀ {i : EvId} {d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat},
    X.MmaIssue i d s acc mask → s.lowCta / 2 = ctaOf L i.1 / 2 ∧ s.highCta / 2 = ctaOf L i.1 / 2
  /-- A tensor store reads its own CTA. -/
  store_base : ∀ {i : EvId} {a : Nat} {s : TensorStore.Spec}, X.TensorStoreIssue i a s →
    s.sharedBase.cta = ctaOf L i.1
  /-- A copy on a ring full barrier loads for an item its thread started: the work item of the
  copy's use is below the item count. -/
  copy_started : ∀ {g k pc a c : Nat} {b : FBar} {sp : TensorCopy.Spec}, g < L.threads →
    X.get (g, k) = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar = b.loc L c → b.isFull →
      workOf L g (useItem P b (((X.tr g).take k).countP (issuesTo (b.loc L c)) / b.copies)) <
        totOf L
  /-- A tensor store's box is inside its map. -/
  store_bounds : ∀ {i : EvId} {a : Nat} {s : TensorStore.Spec}, X.TensorStoreIssue i a s →
    ¬ TensorHasOob s.descriptor s.origin s.rows
  /-- The kernel issues no tensor prefetch. -/
  no_prefetch : ∀ {i : EvId} {pc a : Nat} {s : TensorPrefetch.Spec},
    X.get i ≠ some ⟨pc, .tensorPrefetch a s⟩

namespace Safety

/-- The records other than initializations of the table barriers that are neither ring nor
handshake barriers are fault-free (the protocols of the score handoff, P-ready, O-full,
statistics credit, output staging and free barriers; the spare barriers have none). Proved by
`Faults.otherFaultFree`. -/
@[expose] def OtherFaultFree (L : Launch) (X : Execution) : Prop :=
  ∀ (b : FBar), b.ring = false → b ≠ .dealloc → ∀ (cta : Nat) {r : MBarrier.Record AsyncCopy.Ref},
    r ∈ X.objects (b.loc L cta) → (∀ n, r.action ≠ .init n) → r.fault = none

end Safety

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the statistics handoff

Softmax warp `w < 8` handles stage `st = w / 4`, rows `32 (w % 4) + lane` of that stage;
correction warp `w ∈ [8, 12)` handles rows `32 (w - 8) + lane` of both stages. Every row's
softmax thread hands its per-row scale (the rescale factor `α`, then the final row sum `l`) to the
row's correction thread through one 4-byte word of shared memory (`statsWord`, offset
`332 + 512 st + 4 ρ`) and a 64-thread named barrier (`statsId st k = k + 3 + 4 st`, with
`k = w % 4` for softmax warp `w` and `k = w - 8` for correction warp `w`): the softmax warp
`bar.arrive`s after its store, the correction warp `bar.sync`s before its load. The correction
gives the slot back through stage `st`'s credit mbarrier (`statsBar`, offset `240 + 8 st`, count
128): every correction thread arrives on it after each load of the stage (and once before the
first), and the softmax polls it before each arrival on its named barrier.

The fields are event-level facts of single threads: what each role's run invariant
(`Softmax.Counts`, `Correction.Counts`) says about its barrier events, its credit polls and
arrivals and its accesses of the statistics words, plus the warp uniformity of named-barrier
events (all lanes of a warp follow the same sites with warp-uniform barrier operands). Every
ordinal is counted in the thread's own trace: `barOrd X g i id` is the number of `g`'s events on
named barrier `id` before its event `i`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The named barrier of stage `st` between softmax warp `k + 4 st` and correction warp `8 + k`. -/
@[expose] def statsId (st k : Nat) : Nat := k + 3 + 4 * st

/-- Stage `st`'s statistics credit mbarrier in CTA `c`. -/
@[expose]
def statsBar (L : Launch) (c st : Nat) : Loc := ⟨.shared, c, L.sharedBase + (240 + 8 * st)⟩

theorem statsBar_eq (L : Launch) (c : Nat) (st : Fin 2) :
    statsBar L c st = FBar.loc L c (.stats st) := rfl

/-- The key-value tiles of an item. -/
@[expose] def kvTiles (L : Launch) : Nat := (skOf L + 127) / 128

/-- Value `v` is a canonical 4-byte single-precision word reading as `x`: the payload `x`, or a
32-bit pattern (no bit above bit 31, such as `0f3F800000`) that encodes `x`. -/
@[expose] def F32Val (v : Value) (x : ℝ) : Prop :=
  (v = .float .f32 x ∨ ∃ b : BitVec 64, v = .bits 32 b ∧ b.toNat < 2 ^ 32) ∧
    valFloat .f32 v = .ok x

theorem F32Val.bytes_eq {v : Value} {x : ℝ} (h : F32Val v x) : v.bytes = 4 := by
  rcases h.1 with rfl | ⟨b, rfl, -⟩ <;> rfl

/-- The bytes `ws` of a store are those of a canonical single-precision word `v` reading as `x`
that rebuilds from them. -/
@[expose] def F32Word (ws : List Byte) (x : ℝ) : Prop :=
  ∃ v, ws = v.toBytes ∧ rebuild 3 (ws.map some) = .ok v ∧ F32Val v x

/-- Read bytes `bs` rebuild to a canonical single-precision word reading as `x`. -/
@[expose] def F32Read (bs : List (Option Byte)) (x : ℝ) : Prop :=
  ∃ v, rebuild 3 bs = .ok v ∧ F32Val v x

/-- A thread's row: its thread index modulo 128. -/
@[expose] def rowOf (L : Launch) (g : Nat) : Nat := g % L.block % 128

theorem rowOf_lt (L : Launch) (g : Nat) : rowOf L g < 128 := Nat.mod_lt _ (by decide)

/-- The statistics word of row `ρ` of stage `st` in CTA `c`. -/
@[expose] def statsWord (L : Launch) (c st ρ : Nat) : Loc :=
  ⟨.shared, c, L.sharedBase + (332 + 512 * st + 4 * ρ)⟩

/-- A byte of the statistics words of either stage, in some CTA. -/
@[expose] def InStatsArea (L : Launch) (l : Loc) : Prop :=
  l.space = .shared ∧ L.sharedBase + 332 ≤ l.addr ∧ l.addr < L.sharedBase + 1356

/-- The events on named barrier `id` of thread `g` before its event `i`. -/
@[expose] def barOrd (X : Execution) (g i id : Nat) : Nat :=
  ((X.tr g).take i).countP (Execution.isBarId id)

/-- A softmax thread's access of a statistics word: a 4-byte store of its row's word of its stage,
with one more successful credit poll of the stage before it than its events on its named barrier
`w + 3`; the thread's next event, if it has one, is its `bar.arrive` on that barrier. -/
@[expose] def SoftStore (L : Launch) (X : Execution) (g i : Nat) (a : Acc) (w : Bool) : Prop :=
  w = true ∧ a.loc = statsWord L (ctaOf L g) (warpOf L g / 4) (rowOf L g) ∧ a.size = 4 ∧
    okPolls (statsBar L (ctaOf L g) (warpOf L g / 4)) ((X.tr g).take i) =
      barOrd X g i (warpOf L g + 3) + 1 ∧
    (i + 1 < (X.tr g).length →
      ∃ pc, X.get (g, i + 1) = some ⟨pc, .bar (warpOf L g + 3) (some 64) .arrive⟩)

/-- A correction thread's access of a statistics word of stage `st`: a 4-byte load of its row's
word, after one more `bar.sync` on its barrier of the stage (`w - 5 + 4 st`) than its credit
arrivals of the stage; the last of those `bar.sync`s has ordinal `(n + 1) j + t + 1` with
`t < n` (a loop trip's or the last pass's, never the first one of an item). -/
@[expose]
def CorrLoad (L : Launch) (X : Execution) (g i : Nat) (a : Acc) (w : Bool) (st : Nat) : Prop :=
  w = false ∧ a.loc = statsWord L (ctaOf L g) st (rowOf L g) ∧ a.size = 4 ∧
    arrivals (statsBar L (ctaOf L g) st) ((X.tr g).take i) + 1 =
      barOrd X g i (warpOf L g - 5 + 4 * st) ∧
    ∃ j t, t < kvTiles L ∧ barOrd X g i (warpOf L g - 5 + 4 * st) = (kvTiles L + 1) * j + t + 2

/-- The thread layer's facts for the statistics handoff. -/
structure StatsFacts (L : Launch) (X : Execution) : Prop where
  /-- Named-barrier events: barrier 2 with 416 threads, or a statistics barrier with 64, on which
  softmax warp `w` only arrives (`bar.arrive` on `w + 3`) and correction warp `w` only waits
  (`bar.sync` on `w - 5` for stage 0, `w - 1` for stage 1). -/
  bar_form : ∀ {g i pc id : Nat} {cnt : Option Nat} {m : BarMode}, g < L.threads →
    X.get (g, i) = some ⟨pc, .bar id cnt m⟩ → (id = 2 ∧ cnt = some 416) ∨
      (cnt = some 64 ∧ ((warpOf L g < 8 ∧ id = warpOf L g + 3 ∧ m = .arrive) ∨
        (8 ≤ warpOf L g ∧ warpOf L g < 12 ∧ (id = warpOf L g - 5 ∨ id = warpOf L g - 1) ∧
          m = .sync)))
  /-- The lanes of a warp make the same named-barrier events in the same order. -/
  bar_warp : NamedBar.WarpBars L X
  /-- A softmax thread's event on its statistics barrier follows one more successful poll of its
  stage's credit barrier than its earlier events on the statistics barrier. -/
  soft_credit : ∀ {g i pc id : Nat} {cnt : Option Nat} {m : BarMode}, g < L.threads →
    warpOf L g < 8 → X.get (g, i) = some ⟨pc, .bar id cnt m⟩ → id ≠ 2 →
      okPolls (statsBar L (ctaOf L g) (warpOf L g / 4)) ((X.tr g).take i) = barOrd X g i id + 1
  /-- A correction thread's credit arrival of stage `st` follows one more `bar.sync` on its
  barrier of the stage than its earlier credit arrivals of the stage. -/
  corr_credit : ∀ {g i pc st tx cnt : Nat} {m : Loc} {rel : Bool} {sc : MbarScope},
    g < L.threads → 8 ≤ warpOf L g → warpOf L g < 12 → st < 2 →
    X.get (g, i) = some ⟨pc, .arrive m tx cnt rel sc⟩ → m = statsBar L (ctaOf L g) st →
      arrivals m ((X.tr g).take i) + 1 = barOrd X g i (warpOf L g - 5 + 4 * st)
  /-- An arrival on a credit barrier is a correction thread's of the barrier's CTA: one release
  arrival without transaction bytes. -/
  credit_arrive : ∀ {g i pc tx cnt c st : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    st < 2 → X.get (g, i) = some ⟨pc, .arrive (statsBar L c st) tx cnt rel sc⟩ →
      8 ≤ warpOf L g ∧ warpOf L g < 12 ∧ c = ctaOf L g ∧ tx = 0 ∧ cnt = 1 ∧ rel = true
  /-- A poll of a credit barrier is a softmax thread's of the barrier's CTA and stage, with the
  parity of its earlier successful polls of the barrier plus one; a successful one acquires. -/
  credit_poll : ∀ {g i pc p c st : Nat} {ok acq : Bool} {sc : MbarScope}, g < L.threads →
    st < 2 → X.get (g, i) = some ⟨pc, .wait (statsBar L c st) p ok acq sc⟩ →
      warpOf L g < 8 ∧ warpOf L g / 4 = st ∧ c = ctaOf L g ∧
      p % 2 = (okPolls (statsBar L c st) ((X.tr g).take i) + 1) % 2 ∧ (ok = true → acq = true)
  /-- No tensor copy completes on a credit barrier. -/
  credit_tensor : ∀ {i : EvId} {pc a c st : Nat} {sp : TensorCopy.Spec}, st < 2 →
    X.get i = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar ≠ statsBar L c st
  /-- No commit arrives on a credit barrier. -/
  credit_commit : ∀ {i : EvId} {pc c st : Nat} {sp : TcCommit.Spec} {rank : Fin 16}, st < 2 →
    X.get i = some ⟨pc, .tc (.commit sp)⟩ → TcCommit.target sp rank ≠ some (statsBar L c st)
  /-- Every access of a statistics byte is a softmax store or a correction load. -/
  stats_access : ∀ {g i : Nat} {a : Acc} {w : Bool} {l : Loc}, g < L.threads →
    X.Access (g, i) a w → a.Covers l → InStatsArea L l →
      (warpOf L g < 8 ∧ SoftStore L X g i a w) ∨
        (8 ≤ warpOf L g ∧ warpOf L g < 12 ∧ ∃ st < 2, CorrLoad L X g i a w st)

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the output staging ring

Each CTA stages the normalized output `O / l` of stage `st` in 32768 bytes of shared memory from
offset `3072 + 32768 st` (`InStage`): two halves of 16384 bytes (head columns 0-63 and 64-127),
each 128 rows of 128 bytes, 128B-swizzled within a row's line. The correction thread of row `ρ`
(`rowOf`) writes exactly its two lines of the stage (`InLine`, offset
`3072 + 32768 st + 16384 hh + 128 ρ`), with generic `st.shared.v4` stores, then fences the proxies
(`fence.proxy.async.shared::cta`) and arrives on the stage's staged barrier (`stagedBar`, offset
`256 + 8 st`, count 128). Each of the 32 lanes of the store warp (warp 13) polls it, issues the
stage's two tensor stores (TMA) from the staging buffer, waits for their source reads
(`cp.async.bulk.wait_group.read`) and arrives on the stage's free barrier (`freeBar`, offset
`272 + 8 st`, count 32), which the correction polls before it writes the stage again; its first
poll passes on the fresh barrier.

The fields are event-level facts of single threads, from the run invariants of the correction
(`Correction.Counts`) and of the store warp (`Store.Counts`): the item of a correction write is the
number of its staged arrivals of the stage before it, the item of a tensor store the number of its
lane's free arrivals of the stage before it. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- Stage `st`'s staged barrier in CTA `c`. -/
@[expose]
def stagedBar (L : Launch) (c st : Nat) : Loc := ⟨.shared, c, L.sharedBase + (256 + 8 * st)⟩

/-- Stage `st`'s free barrier in CTA `c`. -/
@[expose] def freeBar (L : Launch) (c st : Nat) : Loc := ⟨.shared, c, L.sharedBase + (272 + 8 * st)⟩

theorem stagedBar_eq (L : Launch) (c : Nat) (st : Fin 2) :
    stagedBar L c st = FBar.loc L c (.oStaged st) := rfl

theorem freeBar_eq (L : Launch) (c : Nat) (st : Fin 2) :
    freeBar L c st = FBar.loc L c (.oFree st) := rfl

/-- A byte of stage `st`'s staging buffer in CTA `c`. -/
@[expose] def InStage (L : Launch) (c st : Nat) (l : Loc) : Prop :=
  l.space = .shared ∧ l.cta = c ∧ L.sharedBase + (3072 + 32768 * st) ≤ l.addr ∧
    l.addr < L.sharedBase + (35840 + 32768 * st)

/-- A byte of the staging buffers of either stage, in some CTA. -/
@[expose] def InStaging (L : Launch) (l : Loc) : Prop :=
  l.space = .shared ∧ L.sharedBase + 3072 ≤ l.addr ∧ l.addr < L.sharedBase + 68608

/-- The first byte of row `ρ`'s line in half `hh` of stage `st`. -/
@[expose] def lineBase (L : Launch) (st hh ρ : Nat) : Nat :=
  L.sharedBase + (3072 + 32768 * st + 16384 * hh + 128 * ρ)

/-- Access `a` lies in row `ρ`'s line of half `hh` of stage `st` in CTA `c`. -/
@[expose] def InLine (L : Launch) (c st hh ρ : Nat) (a : Acc) : Prop :=
  a.loc.space = .shared ∧ a.loc.cta = c ∧ lineBase L st hh ρ ≤ a.loc.addr ∧
    a.loc.addr + a.size ≤ lineBase L st hh ρ + 128

/-- A correction thread's write of stage `st`'s staging buffer: in one of its row's two lines, after
one more successful poll of the stage's free barrier than its staged arrivals of the stage; every
later staged arrival of the stage by the thread comes after a proxy fence that follows the write
with no staged arrival of the stage between. -/
@[expose] def CorrStage (L : Launch) (X : Execution) (g i : Nat) (a : Acc) (st : Nat) : Prop :=
  (∃ hh < 2, InLine L (ctaOf L g) st hh (rowOf L g) a) ∧
    okPolls (freeBar L (ctaOf L g) st) ((X.tr g).take i) =
      arrivals (stagedBar L (ctaOf L g) st) ((X.tr g).take i) + 1 ∧
    ∀ e pce tx cnt rel sc, i < e →
      X.get (g, e) = some ⟨pce, .arrive (stagedBar L (ctaOf L g) st) tx cnt rel sc⟩ →
      ∃ f pc, i < f ∧ f < e ∧
        X.get (g, f) = some ⟨pc, .fenceProxy (.async (some (.shared .cta))) none⟩ ∧
        arrivals (stagedBar L (ctaOf L g) st) ((X.tr g).take f) =
          arrivals (stagedBar L (ctaOf L g) st) ((X.tr g).take i)

/-- A store lane's tensor store at `pc` of stage `st`: a copy (no reduction) whose source bytes are
in the stage's staging buffer of the lane's CTA; after one more successful poll of the stage's
staged barrier than its free arrivals of the stage, which number the earlier executions of the
instruction; and every later free arrival of the stage and the exit of the lane come after a
`.read` bulk-group wait covering it, with no free arrival of the stage between. -/
@[expose]
def StoreSrc (L : Launch) (X : Execution) (g i pc : Nat) (s : TensorStore.Spec) (st : Nat) :
    Prop :=
  s.reduce = none ∧
    (∀ x y k l, TensorStore.readLoc s x y k = some l → InStage L (ctaOf L g) st l) ∧
    okPolls (stagedBar L (ctaOf L g) st) ((X.tr g).take i) =
      arrivals (freeBar L (ctaOf L g) st) ((X.tr g).take i) + 1 ∧
    ((X.tr g).take i).countP (·.pc == pc) = arrivals (freeBar L (ctaOf L g) st) ((X.tr g).take i) ∧
    ∀ e pce, i < e →
      (X.get (g, e) = some ⟨pce, .exit⟩ ∨ ∃ tx cnt rel sc,
        X.get (g, e) = some ⟨pce, .arrive (freeBar L (ctaOf L g) st) tx cnt rel sc⟩) →
      ∃ w, i < w ∧ w < e ∧ BulkWaitsFor X .read (g, i) (g, w) ∧
        arrivals (freeBar L (ctaOf L g) st) ((X.tr g).take w) =
          arrivals (freeBar L (ctaOf L g) st) ((X.tr g).take i)

/-- The thread layer's facts for the output staging ring. -/
structure OutputFacts (L : Launch) (X : Execution) : Prop where
  /-- Every generic access of a staging byte is a correction thread's write of a stage. -/
  staging_access : ∀ {g i : Nat} {a : Acc} {w : Bool} {l : Loc}, g < L.threads →
    X.Access (g, i) a w → a.Covers l → InStaging L l →
      8 ≤ warpOf L g ∧ warpOf L g < 12 ∧ w = true ∧ ∃ st < 2, CorrStage L X g i a st
  /-- Every tensor store is a store lane's, of a stage. -/
  store_tma : ∀ {g i pc addr : Nat} {s : TensorStore.Spec}, g < L.threads →
    X.get (g, i) = some ⟨pc, .tensorStore addr s⟩ →
      warpOf L g = 13 ∧ ∃ st < 2, StoreSrc L X g i pc s st
  /-- An arrival on a staged barrier is a correction thread's of the barrier's CTA: one release
  arrival without transaction bytes, after more successful polls of the stage's free barrier than
  its earlier staged arrivals of the stage. -/
  staged_arrive : ∀ {g i pc tx cnt c st : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    st < 2 → X.get (g, i) = some ⟨pc, .arrive (stagedBar L c st) tx cnt rel sc⟩ →
      8 ≤ warpOf L g ∧ warpOf L g < 12 ∧ c = ctaOf L g ∧ tx = 0 ∧ cnt = 1 ∧ rel = true ∧
      arrivals (stagedBar L c st) ((X.tr g).take i) + 1 ≤
        okPolls (freeBar L c st) ((X.tr g).take i)
  /-- A poll of a staged barrier is a store lane's of the barrier's CTA, with the parity of its
  earlier successful polls of the barrier; a successful one acquires. -/
  staged_poll : ∀ {g i pc p c st : Nat} {ok acq : Bool} {sc : MbarScope}, g < L.threads →
    st < 2 → X.get (g, i) = some ⟨pc, .wait (stagedBar L c st) p ok acq sc⟩ →
      warpOf L g = 13 ∧ c = ctaOf L g ∧
      p % 2 = okPolls (stagedBar L c st) ((X.tr g).take i) % 2 ∧ (ok = true → acq = true)
  /-- An arrival on a free barrier is a store lane's of the barrier's CTA: one release arrival
  without transaction bytes, after more successful polls of the stage's staged barrier than its
  earlier free arrivals of the stage. -/
  free_arrive : ∀ {g i pc tx cnt c st : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    st < 2 → X.get (g, i) = some ⟨pc, .arrive (freeBar L c st) tx cnt rel sc⟩ →
      warpOf L g = 13 ∧ c = ctaOf L g ∧ tx = 0 ∧ cnt = 1 ∧ rel = true ∧
      arrivals (freeBar L c st) ((X.tr g).take i) + 1 ≤
        okPolls (stagedBar L c st) ((X.tr g).take i)
  /-- A poll of a free barrier is a correction thread's of the barrier's CTA, with the parity of
  its earlier successful polls of the barrier plus one; a successful one acquires. -/
  free_poll : ∀ {g i pc p c st : Nat} {ok acq : Bool} {sc : MbarScope}, g < L.threads →
    st < 2 → X.get (g, i) = some ⟨pc, .wait (freeBar L c st) p ok acq sc⟩ →
      8 ≤ warpOf L g ∧ warpOf L g < 12 ∧ c = ctaOf L g ∧
      p % 2 = (okPolls (freeBar L c st) ((X.tr g).take i) + 1) % 2 ∧ (ok = true → acq = true)
  /-- No tensor copy completes on a staged or free barrier. -/
  stage_tensor : ∀ {i : EvId} {pc a c st : Nat} {sp : TensorCopy.Spec}, st < 2 →
    X.get i = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar ≠ stagedBar L c st ∧ sp.mbar ≠ freeBar L c st
  /-- No commit arrives on a staged or free barrier. -/
  stage_commit : ∀ {i : EvId} {pc c st : Nat} {sp : TcCommit.Spec} {rank : Fin 16}, st < 2 →
    X.get i = some ⟨pc, .tc (.commit sp)⟩ →
      TcCommit.target sp rank ≠ some (stagedBar L c st) ∧
        TcCommit.target sp rank ≠ some (freeBar L c st)
  /-- At its staged arrival of a stage, a correction thread has written every byte of its row's
  two lines of the stage since its previous staged arrival of the stage. -/
  corr_cover : ∀ {g x pc tx cnt st : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    8 ≤ warpOf L g → warpOf L g < 12 → st < 2 →
    X.get (g, x) = some ⟨pc, .arrive (stagedBar L (ctaOf L g) st) tx cnt rel sc⟩ →
    ∀ hh < 2, ∀ l : Loc, l.space = .shared → l.cta = ctaOf L g →
      lineBase L st hh (rowOf L g) ≤ l.addr → l.addr < lineBase L st hh (rowOf L g) + 128 →
      ∃ i a bs, i < x ∧ X.Writes (g, i) a bs ∧ a.Covers l ∧
        arrivals (stagedBar L (ctaOf L g) st) ((X.tr g).take i) =
          arrivals (stagedBar L (ctaOf L g) st) ((X.tr g).take x)

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the output

Item `j` of a thread's cluster is the work item `workOf L g j`, whose coordinates are the batch,
head and query block of `coordsOf` (`tileBatch`, `tileHead`, `tileBlock`). Stage `st` of the item
in the CTA of rank `r` covers the 128 output rows from `tileRow = 512 m + 256 st + 128 r`. The store
warp (warp 13) writes it with two tensor stores, one per 64-column half `hh`, each a box of the O
map at origin `(64 hh, tileRow, head, batch)` read from the stage's half at
`3072 + 32768 st + 16384 hh` (`oSpec`); slot `(x, y, k)` reads the 128B-swizzled shared byte
`stageLoc` and writes byte `k` of element `(row tileRow + y, column 64 hh + x)`.

The fields are the facts the result layer needs from the roles that are not yet exported:

* `StoreFacts` (the store warp's run): every tensor store is the store of one half of one stage
  of the lane's item, numbered by its free arrivals of the stage, at the site's instruction; and a
  store lane that exited issued all of them.
* `WriteFacts` (every role): every write of a global byte is a tensor store's slot write, and no
  thread is cancelled by a cluster launch control request.
* `OutputValues` (the correction and softmax runs): every staging byte a correction thread
  writes for its row holds the half-precision ratio of the row's final accumulator and row sum,
  which an online softmax over the item's key blocks built (`SoftmaxRun`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The store warp's export for the output: the shape of its tensor stores and their issue. -/
structure StoreFacts (P : Params) (L : Launch) (X : Execution) : Prop where
  /-- Every tensor store is a store lane's store of half `hh` of stage `st` (`StoreSrc`) at the
  site's instruction, through the O map, of the item numbered by the lane's free arrivals of the
  stage before it, which exists. -/
  spec : ∀ {g k pc a : Nat} {s : TensorStore.Spec}, g < L.threads →
    X.get (g, k) = some ⟨pc, .tensorStore a s⟩ →
      ∃ st hh : Fin 2, warpOf L g = 13 ∧ StoreSrc L X g k pc s st ∧
        pc = Store.Site.pc (.tma st hh) ∧ a = P.oMap ∧
        workOf L g (arrivals (freeBar L (ctaOf L g) st) ((X.tr g).take k)) < totOf L ∧
        s = oSpec P L g (arrivals (freeBar L (ctaOf L g) st) ((X.tr g).take k)) st hh
  /-- A store lane that exited issued the store of every half of every stage of every item of
  its cluster. -/
  issued : ∀ {g : Nat}, g < L.threads → warpOf L g = 13 →
    (∃ pc, (X.tr g).getLast? = some ⟨pc, .exit⟩) → ∀ j, workOf L g j < totOf L →
      ∀ st hh : Fin 2, ∃ k a s, X.get (g, k) = some ⟨Store.Site.pc (.tma st hh), .tensorStore a s⟩ ∧
        arrivals (freeBar L (ctaOf L g) st) ((X.tr g).take k) = j

/-- Every role's export for the output: the global writes and the threads that run. -/
structure WriteFacts (L : Launch) (X : Execution) : Prop where
  /-- Every write of a global byte is a tensor store's write of a slot. -/
  global : ∀ w a bs, X.MemWrites w a bs → a.loc.space = .global →
    ∃ i x y k, w = .async i (.write (.store x y k))
  /-- No thread is cancelled by a cluster launch control request. -/
  started : ∀ g < L.threads, ¬ ClcCanceled L X g

/-- The key of column `j` of the block of visit `τ`: the blocks are visited last first. -/
@[expose] def visitKey (P : Params) (τ j : Nat) : Nat := 128 * (kvBlocks P - 1 - τ) + j

/-- **An online softmax of output row `row` of head `head` of batch `batch`.** After visit `τ` of
the key blocks (`visitKey`) the row has reference exponent `c τ`, row sum `l τ` and accumulator
`O τ d` of head-dimension column `d`: the first visit sums its weights `2 ^ (scale · S - c 0)`
(times `V` for the accumulator), each later visit rescales by `2 ^ (c τ - c (τ + 1))` and adds its
own. -/
structure SoftmaxRun (P : Params) (batch head row : Nat) (c l : Nat → ℝ) (O : Nat → Nat → ℝ) :
    Prop where
  acc0 : ∀ d < 128, O 0 d = ∑ j ∈ Finset.range 128,
    (2 : ℝ) ^ (P.scale * score P batch head row (visitKey P 0 j) - c 0) *
      P.v batch head (visitKey P 0 j) d
  accStep : ∀ τ, τ + 1 < kvBlocks P → ∀ d < 128, O (τ + 1) d = O τ d * 2 ^ (c τ - c (τ + 1)) +
    ∑ j ∈ Finset.range 128,
      (2 : ℝ) ^ (P.scale * score P batch head row (visitKey P (τ + 1) j) - c (τ + 1)) *
        P.v batch head (visitKey P (τ + 1) j) d
  sum0 : l 0 = ∑ j ∈ Finset.range 128,
    (2 : ℝ) ^ (P.scale * score P batch head row (visitKey P 0 j) - c 0)
  sumStep : ∀ τ, τ + 1 < kvBlocks P → l (τ + 1) = l τ * 2 ^ (c τ - c (τ + 1)) +
    ∑ j ∈ Finset.range 128,
      (2 : ℝ) ^ (P.scale * score P batch head row (visitKey P (τ + 1) j) - c (τ + 1))

/-- The correction and softmax runs' export for the output values. -/
structure OutputValues (P : Params) (L : Launch) (X : Execution) : Prop where
  /-- A correction thread's write of the staging byte of slot `(x, y, k)` of half `hh` of stage
  `st`, at its item numbered by its staged arrivals of the stage, writes byte `k` of the
  half-precision ratio of the final accumulator of column `64 hh + x` and the final row sum of an
  online softmax of output row `tileRow + y` of the item. -/
  staged : ∀ {g n st hh x y k : Nat} {dst : Acc} {bs : List Byte}, g < L.threads →
    8 ≤ warpOf L g → warpOf L g < 12 → X.Writes (g, n) dst bs → st < 2 → hh < 2 → x < 64 →
    y < 128 → k < 2 → dst.Covers (stageLoc L (ctaOf L g) st hh x y k) →
    ∃ c l O, SoftmaxRun P
        (tileBatch L g (arrivals (stagedBar L (ctaOf L g) st) ((X.tr g).take n)))
        (tileHead L g (arrivals (stagedBar L (ctaOf L g) st) ((X.tr g).take n)))
        (tileRow L g (arrivals (stagedBar L (ctaOf L g) st) ((X.tr g).take n)) st + y) c l O ∧
      wbyte dst bs (stageLoc L (ctaOf L g) st hh x y k) =
        some ((Value.float .f16 (O (kvBlocks P - 1) (64 * hh + x) / l (kvBlocks P - 1))).byteAt k)

/-- **The output values**, for the conclusions: the byte that slot `(x, y, k)` of a store lane's
tensor store of half `hh` of stage `st` of item `j` writes is byte `k` of the half-precision
attention output of its element. -/
@[expose] def StoreValues (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc a j st hh x y z : Nat} {o : TensorStore.Observation} {b : Byte},
    X.get (g, k) = some ⟨pc, .tensorStore a (oSpec P L g j st hh)⟩ →
    arrivals (freeBar L (ctaOf L g) st) ((X.tr g).take k) = j → st < 2 → hh < 2 → x < 64 →
    y < 128 → z < 2 → X.tensorStores (g, k) = some o → TensorStore.writeByte o x y z = some b →
    b = (Value.float .f16
      (attn P (tileBatch L g j) (tileHead L g j) (tileRow L g j st + y) (64 * hh + x))).byteAt z

/-- The static schedule's coordinates, for the result layer: the item count, the cluster count
and the exact split of every work item into (batch, head, query block). -/
@[expose] def ItemCoords (P : Params) (L : Launch) : Prop :=
  totOf L = P.items ∧ clusterCount L = P.clusters ∧
    ∀ w < P.items, coordsOf L w = (w / P.blocks / P.h, w / P.blocks % P.h, w % P.blocks)

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the score handoff and the P-ready objects

Each CTA pair's Tensor Memory holds, per stage `st < 2`, the scores `S` in columns
`128 st … 128 st + 127` (`InS`), the probabilities `P` (f16 pairs) over the upper half of them,
columns `128 st + 64 …` (`InP`), and the output accumulator `O` in columns
`256 + 128 st …` (`InO`). One thread of the pair (the elected lane of warp 12 of the leader CTA)
issues every MMA and commit (`cta_group::2`: an MMA writes the cells of both CTAs):

* the QK MMAs of stage `st`, score tile `u` (global over the items), write `S` with `u` earlier
  commits to the stage's S-full object (`sCommits`) and come after the MMA thread's polls of
  P-ready phases before `u` of both P-ready objects (`qk_polls`);
* the PV MMAs of stage `st` read `P` from Tensor Memory and accumulate into `O`; the PV MMAs of
  tile `u` follow the thread's poll of phase `u` of the P-ready object (`pPolls = u + 1`), and those
  reading columns `112 …` also the poll of phase `u` of the second object (`pv_polls`).

The softmax thread of stage `st` and row `ρ` polls the stage's S-full object of its CTA once per
tile (`sPolls = u + 1` in tile `u`). In tile `u` it loads its row of `S` (`tcgen05.ld`, followed by
the implicit `tcgen05.wait::ld` of the kernel's assumption `fa4-fwd-tcld-dataflow`, at the next
index), stores its row of `P` (`tcgen05.st`), each store followed by a `tcgen05.wait::st` in the
tile, and arrives on the leader's P-ready object once (`pArr`): after the waits of its stores of
columns below `112` and before those of columns `112 …`, which the warp's elected lane publishes
through the second P-ready object. Its arrival count before a load of tile `u` is `u`.

An execution's trace of a thread may stop at any event, so a later event is stated only where
the trace has it: the `wait::ld` after a load when the trace goes on past the load, and the
`wait::st` after a store before every later event of the thread that is neither a `tcgen05`
event nor undefined behaviour (`NonTcAfter`: a thread whose machine stopped may perform an
undefined-behaviour event anywhere).

The fields are event-level facts of single threads from the run invariants of the MMA thread
(`Mma.Counts`) and of the softmax (`Softmax.Counts`, its sites' Tensor Memory addresses), and two
facts of the MMA warp: one lane issues every MMA and commit (DEP-WARP-ELECT, as in GEMM), and the
accumulators of one region agree (the instruction descriptors and `tmem_acc` constants). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The leader CTA of `c`'s pair. -/
@[expose] def leadCta (c : Nat) : Nat := c / 2 * 2

/-- Stage `st`'s S-full object in CTA `c`. -/
@[expose]
def sFullBar (L : Launch) (c st : Nat) : Loc := ⟨.shared, c, L.sharedBase + (128 + 8 * st)⟩

/-- Stage `st`'s P-ready object in CTA `c` (used in leader CTAs). -/
@[expose]
def pReadyBar (L : Launch) (c st : Nat) : Loc := ⟨.shared, c, L.sharedBase + (144 + 8 * st)⟩

/-- Stage `st`'s second P-ready object in CTA `c` (used in leader CTAs). -/
@[expose]
def pReady2Bar (L : Launch) (c st : Nat) : Loc := ⟨.shared, c, L.sharedBase + (160 + 8 * st)⟩

theorem sFullBar_eq (L : Launch) (c : Nat) (st : Fin 2) :
    sFullBar L c st = FBar.loc L c (.sFull st) := rfl

theorem pReadyBar_eq (L : Launch) (c : Nat) (st : Fin 2) :
    pReadyBar L c st = FBar.loc L c (.pReady st) := rfl

theorem pReady2Bar_eq (L : Launch) (c : Nat) (st : Fin 2) :
    pReady2Bar L c st = FBar.loc L c (.pReady2 st) := rfl

/-- A Tensor Memory cell of stage `st`'s scores. -/
@[expose] def InS (st : Nat) (cell : Cell) : Prop :=
  128 * st ≤ cell.column ∧ cell.column < 128 * st + 128

/-- A Tensor Memory cell of stage `st`'s probabilities (the upper half of its scores). -/
@[expose] def InP (st : Nat) (cell : Cell) : Prop :=
  128 * st + 64 ≤ cell.column ∧ cell.column < 128 * st + 128

/-- A Tensor Memory cell of stage `st`'s output accumulator. -/
@[expose] def InO (st : Nat) (cell : Cell) : Prop :=
  256 + 128 * st ≤ cell.column ∧ cell.column < 384 + 128 * st

/-- A cell of the probabilities published through the second P-ready object (columns `112 …`). -/
@[expose] def InPHigh (st : Nat) (cell : Cell) : Prop := 128 * st + 112 ≤ cell.column

/-- Commits of thread `g` to stage `st`'s S-full object of its CTA before its event `i`. -/
@[expose] def sCommits (L : Launch) (X : Execution) (g st i : Nat) : Nat :=
  ((X.tr g).take i).countP (commitsTo (sFullBar L (ctaOf L g) st))

/-- Successful polls of thread `g` of stage `st`'s P-ready object of its CTA before event `i`. -/
@[expose] def pPolls (L : Launch) (X : Execution) (g st i : Nat) : Nat :=
  okPolls (pReadyBar L (ctaOf L g) st) ((X.tr g).take i)

/-- The same for the second P-ready object. -/
@[expose] def p2Polls (L : Launch) (X : Execution) (g st i : Nat) : Nat :=
  okPolls (pReady2Bar L (ctaOf L g) st) ((X.tr g).take i)

/-- Successful polls of thread `g` of stage `st`'s S-full object of its CTA before event `i`. -/
@[expose] def sPolls (L : Launch) (X : Execution) (g st i : Nat) : Nat :=
  okPolls (sFullBar L (ctaOf L g) st) ((X.tr g).take i)

/-- Arrivals of thread `g` on stage `st`'s P-ready object of its pair's leader before event
`i`. -/
@[expose] def pArr (L : Launch) (X : Execution) (g st i : Nat) : Nat :=
  arrivals (pReadyBar L (leadCta (ctaOf L g)) st) ((X.tr g).take i)

/-- Event `e` of thread `h` comes after its event `i` and is neither a `tcgen05` event nor
undefined behaviour. -/
@[expose] def NonTcAfter (X : Execution) (h i e : Nat) : Prop :=
  i < e ∧ ∃ ev, X.get (h, e) = some ev ∧ (∀ tk, ev.kind ≠ .tc tk) ∧ ∀ f, ev.kind ≠ .ub f

/-- An MMA issue. -/
@[expose] def IsMma (X : Execution) (i : EvId) : Prop := ∃ d s acc mask, X.MmaIssue i d s acc mask

/-- The thread layer's facts for the score handoff and the P-ready objects. -/
structure ScoreFacts (L : Launch) (X : Execution) : Prop where
  /-- The kernel has no `tcgen05.cp`. -/
  no_cp : ∀ e c, ¬ X.CpIssue e c
  /-- The kernel has no `tcgen05.shift`. -/
  no_shift : ∀ e s, ¬ X.ShiftIssue e s
  /-- An MMA is issued by warp 12 of a leader CTA; its result cells are all in one stage's scores
  or all in one stage's output accumulator, in the issuer's pair. -/
  mma_cells : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat},
    X.MmaIssue i d s acc mask → i.1 < L.threads ∧ warpOf L i.1 = 12 ∧
      leadCta (ctaOf L i.1) = ctaOf L i.1 ∧ ∃ st < 2,
        (∀ cell, X.MmaCell i cell → InS st cell ∧ leadCta cell.cta = ctaOf L i.1) ∨
          (∀ cell, X.MmaCell i cell → InO st cell ∧ leadCta cell.cta = ctaOf L i.1)
  /-- One thread of a pair issues its MMAs and commits. -/
  tc_one : ∀ {i i' : EvId}, IsMma X i → (IsMma X i' ∨ ∃ s, X.Commit i' s) →
    leadCta (ctaOf L i.1) = leadCta (ctaOf L i'.1) → i.1 = i'.1
  /-- MMAs writing one stage's scores, or one stage's accumulator, of one CTA pair use the same
  accumulator. -/
  mma_acc : ∀ {i i' : EvId} {d d' st : Nat} {s s' : OperandSpec} {acc acc' : Bool}
    {mask mask' : List Nat} {cell cell' : Cell}, X.MmaIssue i d s acc mask →
    X.MmaIssue i' d' s' acc' mask' → X.MmaCell i cell → X.MmaCell i' cell' →
    leadCta cell.cta = leadCta cell'.cta →
    (InS st cell ∧ InS st cell') ∨ (InO st cell ∧ InO st cell') → SameAccumulator d s d' s'
  /-- A QK MMA of score tile `u` follows the MMA thread's polls of phases `0 … u - 1` of both
  P-ready objects. -/
  qk_polls : ∀ {i : EvId} {cell : Cell} {st : Nat}, IsMma X i → X.MmaCell i cell → InS st cell →
    sCommits L X i.1 st i.2 ≤ pPolls L X i.1 st i.2 ∧
      sCommits L X i.1 st i.2 ≤ p2Polls L X i.1 st i.2
  /-- A PV MMA of tile `u` (`pPolls = u + 1`) reads its A operand from Tensor Memory, in its
  stage's probabilities in its pair, and when it reads columns `112 …` it follows the poll of
  phase `u` of the second object; it comes before the commit of score tile `u + 1`. -/
  pv_polls : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    {cell : Cell} {st : Nat}, X.MmaIssue i d s acc mask → X.MmaCell i cell → InO st cell →
    1 ≤ pPolls L X i.1 st i.2 ∧ sCommits L X i.1 st i.2 ≤ pPolls L X i.1 st i.2 ∧
      s.aTmem.isSome ∧ ∀ index c pos, aCell s index = some (c, pos) →
        InP st c ∧ leadCta c.cta = ctaOf L i.1 ∧
          (InPHigh st c → p2Polls L X i.1 st i.2 = pPolls L X i.1 st i.2)
  /-- The PV MMAs of tile `u` come before the QK MMAs of later score tiles. -/
  pv_qk : ∀ {i i' : EvId} {cell cell' : Cell} {st : Nat}, IsMma X i → IsMma X i' →
    i.1 = i'.1 → X.MmaCell i cell → InO st cell → X.MmaCell i' cell' → InS st cell' →
    pPolls L X i.1 st i.2 ≤ sCommits L X i'.1 st i'.2 → i.2 < i'.2
  /-- Tensor Memory loads and stores are made by softmax and correction threads. -/
  tc_role : ∀ {g i a : Nat} {vals : List Value} {sh : TcShape},
    (X.TLd (g, i) a vals sh ∨ X.TSt (g, i) a vals sh) → g < L.threads ∧ warpOf L g < 12
  /-- Tensor Memory loads and stores have the shape `.32x32b`. -/
  tc_shape : ∀ {e : EvId} {a : Nat} {vals : List Value} {sh : TcShape},
    (X.TLd e a vals sh ∨ X.TSt e a vals sh) → sh = .s32x32b
  /-- A softmax load of tile `u` reads its row of its stage's scores, after `u + 1` polls of the
  S-full object and `u` arrivals on the P-ready object; the implicit `wait::ld` is the thread's
  next event, if it has one. -/
  soft_ld : ∀ {h i a : Nat} {vals : List Value}, h < L.threads → warpOf L h < 8 →
    X.TLd (h, i) a vals .s32x32b →
      (∀ j < vals.length, InS (warpOf L h / 4) (tcDataCell32 L h a j)) ∧
      (i + 1 < (X.tr h).length → ∃ pc, X.get (h, i + 1) = some ⟨pc, .tc .waitLd⟩) ∧
      pArr L X h (warpOf L h / 4) i + 1 = sPolls L X h (warpOf L h / 4) i
  /-- A softmax store of tile `u` writes its row of its stage's probabilities, either all below
  or all from column `112`, after the warp barriers of the tiles before `u` and, for the columns
  below `112`, before the tile's arrival on the P-ready object; every later event of the thread
  that is not a `tcgen05` event comes after a `wait::st` of the tile that follows the store. -/
  soft_st : ∀ {h i a : Nat} {vals : List Value}, h < L.threads → warpOf L h < 8 →
    X.TSt (h, i) a vals .s32x32b →
      (∀ j < vals.length, InP (warpOf L h / 4) (tcDataCell32 L h a j)) ∧
      ((∀ j < vals.length, ¬ InPHigh (warpOf L h / 4) (tcDataCell32 L h a j)) ∨
        ∀ j < vals.length, InPHigh (warpOf L h / 4) (tcDataCell32 L h a j)) ∧
      1 ≤ sPolls L X h (warpOf L h / 4) i ∧
      warpBars X h i + 1 = sPolls L X h (warpOf L h / 4) i ∧
      ((∀ j < vals.length, InPHigh (warpOf L h / 4) (tcDataCell32 L h a j)) ∨
        pArr L X h (warpOf L h / 4) i + 1 = sPolls L X h (warpOf L h / 4) i) ∧
      ∀ e, NonTcAfter X h i e →
      ∃ w pc, i < w ∧ w < e ∧ X.get (h, w) = some ⟨pc, .tc .waitSt⟩ ∧
        sPolls L X h (warpOf L h / 4) w = sPolls L X h (warpOf L h / 4) i
  /-- A softmax thread's loads of a tile come before its stores of the tile. -/
  soft_ld_st : ∀ {h i i' a a' : Nat} {vals vals' : List Value}, h < L.threads →
    warpOf L h < 8 → X.TLd (h, i) a vals .s32x32b → X.TSt (h, i') a' vals' .s32x32b →
    sPolls L X h (warpOf L h / 4) i = sPolls L X h (warpOf L h / 4) i' → i < i'
  /-- A softmax thread stores each cell once per tile. -/
  soft_st_one : ∀ {h i i' a a' j j' : Nat} {vals vals' : List Value}, h < L.threads →
    warpOf L h < 8 → X.TSt (h, i) a vals .s32x32b → X.TSt (h, i') a' vals' .s32x32b →
    j < vals.length →
    j' < vals'.length → tcDataCell32 L h a j = tcDataCell32 L h a' j' →
    sPolls L X h (warpOf L h / 4) i = sPolls L X h (warpOf L h / 4) i' → i = i'

namespace ScoreFacts

variable {L : Launch} {X : Execution}

/-- A load's cell, with the load's shape `.32x32b` (`tc_shape`). -/
theorem loadCell (ht : ScoreFacts L X) {load : EvId} {j : Nat} {cell : Cell}
    (h : LoadCell L X load j cell) :
    ∃ a vals, X.TLd load a vals .s32x32b ∧ j < vals.length ∧ cell = tcDataCell32 L load.1 a j := by
  obtain ⟨a, vals, sh, hl, hj, rfl⟩ := h
  obtain rfl := ht.tc_shape (.inl hl)
  exact ⟨a, vals, hl, hj, tcDataCell_s32x32b _ _ _ _⟩

/-- A store's cell, with the store's shape `.32x32b` (`tc_shape`). -/
theorem storeCell (ht : ScoreFacts L X) {st : EvId} {cell : Cell} (h : StoreCell L X st cell) :
    ∃ a vals j, X.TSt st a vals .s32x32b ∧ j < vals.length ∧ cell = tcDataCell32 L st.1 a j := by
  obtain ⟨a, vals, sh, j, hs, hj, rfl⟩ := h
  obtain rfl := ht.tc_shape (.inr hs)
  exact ⟨a, vals, j, hs, hj, tcDataCell_s32x32b _ _ _ _⟩

/-- A store's value, with the store's shape `.32x32b` (`tc_shape`). -/
theorem storeValue (ht : ScoreFacts L X) {st : EvId} {cell : Cell} {value : Value}
    (h : StoreValue L X st cell value) :
    ∃ a vals j, X.TSt st a vals .s32x32b ∧ vals[j]? = some value ∧
      cell = tcDataCell32 L st.1 a j := by
  obtain ⟨a, vals, sh, j, hs, hj, rfl⟩ := h
  obtain rfl := ht.tc_shape (.inr hs)
  exact ⟨a, vals, j, hs, hj, tcDataCell_s32x32b _ _ _ _⟩

end ScoreFacts

/-- A `.32x32b` load's cell. -/
theorem loadCell32 {L : Launch} {X : Execution} {e : EvId} {a j : Nat} {vals : List Value}
    (h : X.TLd e a vals .s32x32b) (hj : j < vals.length) :
    LoadCell L X e j (tcDataCell32 L e.1 a j) :=
  ⟨a, vals, .s32x32b, h, hj, (tcDataCell_s32x32b _ _ _ _).symm⟩

/-- A `.32x32b` store's cell. -/
theorem storeCell32 {L : Launch} {X : Execution} {e : EvId} {a j : Nat} {vals : List Value}
    (h : X.TSt e a vals .s32x32b) (hj : j < vals.length) :
    StoreCell L X e (tcDataCell32 L e.1 a j) :=
  ⟨a, vals, .s32x32b, j, h, hj, (tcDataCell_s32x32b _ _ _ _).symm⟩

/-- The thread layer's facts for the P-ready objects as mbarrier objects: who arrives on them and
who polls them, from the run invariants of the softmax (`Softmax.Counts`), the correction
(`Correction.Counts`) and the MMA warp (`Mma.Counts`), and the commit targets and copy barriers of
the kernel's sites. -/
structure PReadyFacts (L : Launch) (X : Execution) : Prop where
  /-- An arrival on stage `st`'s P-ready object of CTA `c` is a softmax thread's of the stage or a
  correction thread's, of the pair led by `c`: one unit without transaction bytes, a release at
  cluster scope. -/
  p_arrive : ∀ {g i pc tx cnt c st : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads → st < 2 →
    X.get (g, i) = some ⟨pc, .arrive (pReadyBar L c st) tx cnt rel sc⟩ →
      leadCta (ctaOf L g) = c ∧
        ((warpOf L g < 8 ∧ warpOf L g / 4 = st) ∨ (8 ≤ warpOf L g ∧ warpOf L g < 12)) ∧
        tx = 0 ∧ cnt = 1 ∧ rel = true ∧ sc = .cluster
  /-- A poll of stage `st`'s P-ready object of CTA `c` is a thread's of warp 12 of `c`, with the
  parity of its earlier successful polls of the object; a successful one acquires at cluster
  scope. -/
  p_poll : ∀ {g i pc p c st : Nat} {ok acq : Bool} {sc : MbarScope}, g < L.threads → st < 2 →
    X.get (g, i) = some ⟨pc, .wait (pReadyBar L c st) p ok acq sc⟩ →
      ctaOf L g = c ∧ warpOf L g = 12 ∧
        p % 2 = okPolls (pReadyBar L c st) ((X.tr g).take i) % 2 ∧
        (ok = true → acq = true ∧ sc = .cluster)
  /-- No tensor copy completes on a P-ready object. -/
  p_tensor : ∀ {i : EvId} {pc a c st : Nat} {sp : TensorCopy.Spec}, st < 2 →
    X.get i = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar ≠ pReadyBar L c st
  /-- No commit arrives on a P-ready object. -/
  p_commit : ∀ {i : EvId} {pc c st : Nat} {sp : TcCommit.Spec} {rank : Fin 16}, st < 2 →
    X.get i = some ⟨pc, .tc (.commit sp)⟩ → TcCommit.target sp rank ≠ some (pReadyBar L c st)

/-- The thread layer's facts for the S-full objects as mbarrier objects: only the MMA thread's
commits arrive on them (no thread arrives, no copy completes on them), and a poll of one is a
softmax thread's of its stage and CTA, with the parity of its earlier successful polls of the
object; a successful one acquires at cluster scope. A commit notifying stage `st`'s object of
CTA `c` is the elected lane's of warp 12 of `c`'s pair leader and names the stage's object of
its own CTA (`s_commit`, from the MMA warp's run invariant `Mma.Counts` and its commit sites). -/
structure SFullFacts (L : Launch) (X : Execution) : Prop where
  s_arrive : ∀ {g i pc tx cnt c st : Nat} {rel : Bool} {sc : MbarScope}, st < 2 →
    X.get (g, i) ≠ some ⟨pc, .arrive (sFullBar L c st) tx cnt rel sc⟩
  s_tensor : ∀ {i : EvId} {pc a c st : Nat} {sp : TensorCopy.Spec}, st < 2 →
    X.get i = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar ≠ sFullBar L c st
  s_poll : ∀ {g i pc p c st : Nat} {ok acq : Bool} {sc : MbarScope}, g < L.threads → st < 2 →
    X.get (g, i) = some ⟨pc, .wait (sFullBar L c st) p ok acq sc⟩ →
      ctaOf L g = c ∧ warpOf L g < 8 ∧ warpOf L g / 4 = st ∧
        p % 2 = okPolls (sFullBar L c st) ((X.tr g).take i) % 2 ∧
        (ok = true → acq = true ∧ sc = .cluster)
  s_commit : ∀ {g k pc c st : Nat} {sp : TcCommit.Spec} {r : Fin 16}, g < L.threads → st < 2 →
    X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩ → TcCommit.target sp r = some (sFullBar L c st) →
      warpOf L g = 12 ∧ leadCta c = ctaOf L g ∧ LeadAt L X g k ∧
        sp.mbar = sFullBar L (ctaOf L g) st

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the barrier initializations

Each table barrier is initialized in the prologue by the elected lane of one warp
(`FBar.initWarp`): warp 12's for the handshake barrier, warp 0's for the others. The fields are
facts of single threads (`InitFacts`), from the prologue's run invariant (`Prologue.Run`) and the
commit sites:

* an initialization follows a full-mask election that returned the thread's lane, and is the
  thread's only one of its barrier (`init`);
* a thread that reaches its cluster arrival initialized, before it, every barrier of its warp,
  unless a full-mask election before it returned another lane (`init_done`);
* every target of a Tensor Core commit is a barrier of the issuer's cluster (`commit_cluster`:
  the commit's specification resolves over the issuer's cluster of two, THREAD-TC-COMMIT-TARGETS).

Which barrier an initialization names, with which count, and that it is fenced before the
cluster arrival, are `ClusterFacts.init_site` and `ClusterFacts.fence`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The warp whose elected lane initializes the barrier. -/
@[expose] def FBar.initWarp (b : FBar) : Nat := if b = .dealloc then 12 else 0

/-- The thread layer's facts for the barrier initializations. -/
structure InitFacts (L : Launch) (X : Execution) : Prop where
  /-- An initialization is an elected lane's, its thread's only one of the barrier. -/
  init : ∀ {g k pc n : Nat} {m : Loc}, g < L.threads → X.get (g, k) = some ⟨pc, .mbInit m n⟩ →
    LeadAt L X g k ∧ ∀ k' pc' n', X.get (g, k') = some ⟨pc', .mbInit m n'⟩ → k' = k
  /-- A thread that reaches its cluster arrival initialized every barrier of its warp before it,
  unless a full-mask election before it returned another lane. -/
  init_done : ∀ {g : Nat}, g < L.threads → clFirst X g < (X.tr g).length →
    (∀ b : FBar, b.initWarp = warpOf L g → ∃ k < clFirst X g, ∃ pc n,
      X.get (g, k) = some ⟨pc, .mbInit (b.loc L (ctaOf L g)) n⟩) ∨
    ∃ k < clFirst X g, ∃ pc inst l, X.Elect (g, k) pc 4294967295 inst l ∧ l ≠ laneOf L g
  /-- Every target of a commit is a barrier of the issuer's cluster. -/
  commit_cluster : ∀ {i : EvId} {pc : Nat} {sp : TcCommit.Spec} {r : Fin 16} {m : Loc},
    X.get i = some ⟨pc, .tc (.commit sp)⟩ → TcCommit.target sp r = some m →
      m.cta / 2 = ctaOf L i.1 / 2

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the output accumulator

The correction thread of row `ρ` (warp `8 + ρ / 32`) of each CTA handles its row of both stages'
output accumulators `O` (`InO st`). For each stage it arrives on the leader's P-ready object once
before its first item (credit 0), once after each rescale and once after each final pass of an item
(credits `1, 2, …`; `pArr` counts them). The rescale of credit `q` (between the PV MMAs of tiles
`q - 1` and `q`, when the warp's ballot is nonzero) loads each 16-column chunk of the row
(`tcgen05.ld`, with the implicit `tcgen05.wait::ld` at the next index), multiplies it by `α` and
stores it back (`tcgen05.st`) before loading the next chunk; a `tcgen05.wait::st` follows the
stores, before the arrival. The final pass of credit `q` loads the row and stores nothing to
Tensor Memory. Every load or store of credit `q` comes after the arrival of credit `q - 1`.

A thread's trace may stop at any event: the `wait::ld` after a load is stated for a trace that
goes on past the load, the `wait::st` after a store before every later event of the thread that
is neither a `tcgen05` event nor undefined behaviour (`NonTcAfter`).

The fields are event-level facts of single threads from the correction's run invariant
(`Correction.Counts`) and its sites' Tensor Memory addresses. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The thread layer's facts for the output accumulator. -/
structure OAccFacts (L : Launch) (X : Execution) : Prop where
  /-- A correction load of credit `q ≥ 1` reads its row of one stage's accumulator; the implicit
  `wait::ld` is the thread's next event, if it has one. -/
  corr_ld : ∀ {h i a : Nat} {vals : List Value}, h < L.threads → 8 ≤ warpOf L h →
    warpOf L h < 12 → X.TLd (h, i) a vals .s32x32b → ∃ st < 2,
      (∀ j < vals.length, InO st (tcDataCell32 L h a j)) ∧
      (i + 1 < (X.tr h).length → ∃ pc, X.get (h, i + 1) = some ⟨pc, .tc .waitLd⟩) ∧
      1 ≤ pArr L X h st i
  /-- A correction store of credit `q ≥ 1` writes its row of one stage's accumulator, after a
  load of the same credit; every later event of the thread that is not a `tcgen05` event comes
  after a `wait::st` of the same credit that follows the store. -/
  corr_st : ∀ {h i a : Nat} {vals : List Value}, h < L.threads → 8 ≤ warpOf L h →
    warpOf L h < 12 → X.TSt (h, i) a vals .s32x32b → ∃ st < 2,
      (∀ j < vals.length, InO st (tcDataCell32 L h a j)) ∧ 1 ≤ pArr L X h st i ∧
      (∃ i' a' vals', i' < i ∧ X.TLd (h, i') a' vals' .s32x32b ∧
        (∀ j < vals'.length, InO st (tcDataCell32 L h a' j)) ∧ pArr L X h st i' = pArr L X h st i) ∧
      ∀ e, NonTcAfter X h i e →
        ∃ w pc, i < w ∧ w < e ∧ X.get (h, w) = some ⟨pc, .tc .waitSt⟩ ∧
          pArr L X h st w = pArr L X h st i
  /-- A correction load of a cell comes before the store of the cell of the same credit. -/
  corr_ld_st : ∀ {h i i' a a' j j' st : Nat} {vals vals' : List Value}, h < L.threads →
    8 ≤ warpOf L h → warpOf L h < 12 → X.TLd (h, i) a vals .s32x32b →
    X.TSt (h, i') a' vals' .s32x32b →
    j < vals.length → j' < vals'.length → tcDataCell32 L h a j = tcDataCell32 L h a' j' →
    InO st (tcDataCell32 L h a j) → pArr L X h st i = pArr L X h st i' → i < i'
  /-- A correction thread stores each cell once per credit. -/
  corr_st_one : ∀ {h i i' a a' j j' st : Nat} {vals vals' : List Value}, h < L.threads →
    8 ≤ warpOf L h → warpOf L h < 12 → X.TSt (h, i) a vals .s32x32b →
    X.TSt (h, i') a' vals' .s32x32b →
    j < vals.length → j' < vals'.length → tcDataCell32 L h a j = tcDataCell32 L h a' j' →
    InO st (tcDataCell32 L h a j) → pArr L X h st i = pArr L X h st i' → i = i'

/-- Stage `st`'s O-full object in CTA `c` (the MMA thread's commit after the PV MMAs of an item,
multicast to both CTAs of the pair; polled by the correction threads before the final pass). -/
@[expose]
def oFullBar (L : Launch) (c st : Nat) : Loc := ⟨.shared, c, L.sharedBase + (192 + 8 * st)⟩

theorem oFullBar_eq (L : Launch) (c : Nat) (st : Fin 2) :
    oFullBar L c st = FBar.loc L c (.oFull st) := rfl

/-- The thread layer's facts for the O-full objects as mbarrier objects: only the MMA thread's
commits arrive on them, and a poll of one is a correction thread's of its CTA, with the parity of
its earlier successful polls of the object; a successful one acquires at cluster scope. A commit
notifying stage `st`'s object of CTA `c` is the elected lane's of warp 12 of `c`'s pair leader
and names the stage's object of its own CTA (`o_commit`, as `SFullFacts.s_commit`). -/
structure OFullFacts (L : Launch) (X : Execution) : Prop where
  o_arrive : ∀ {g i pc tx cnt c st : Nat} {rel : Bool} {sc : MbarScope}, st < 2 →
    X.get (g, i) ≠ some ⟨pc, .arrive (oFullBar L c st) tx cnt rel sc⟩
  o_tensor : ∀ {i : EvId} {pc a c st : Nat} {sp : TensorCopy.Spec}, st < 2 →
    X.get i = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar ≠ oFullBar L c st
  o_poll : ∀ {g i pc p c st : Nat} {ok acq : Bool} {sc : MbarScope}, g < L.threads → st < 2 →
    X.get (g, i) = some ⟨pc, .wait (oFullBar L c st) p ok acq sc⟩ →
      ctaOf L g = c ∧ 8 ≤ warpOf L g ∧ warpOf L g < 12 ∧
        p % 2 = okPolls (oFullBar L c st) ((X.tr g).take i) % 2 ∧
        (ok = true → acq = true ∧ sc = .cluster)
  o_commit : ∀ {g k pc c st : Nat} {sp : TcCommit.Spec} {r : Fin 16}, g < L.threads → st < 2 →
    X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩ → TcCommit.target sp r = some (oFullBar L c st) →
      warpOf L g = 12 ∧ leadCta c = ctaOf L g ∧ LeadAt L X g k ∧
        sp.mbar = oFullBar L (ctaOf L g) st

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the second P-ready objects

Stage `st`'s second P-ready object of a pair (`pReady2Bar`, offset `160 + 8 st` of the leader CTA,
count 8) publishes the columns `112 …` of `P`. In score tile `u` (`sPolls = u + 1`) each softmax
thread of the stage stores those columns (`tcgen05.st`), waits for its stores
(`tcgen05.wait::st`), passes the warp's `bar.warp.sync -1` of the tile (its `u`-th: one per tile),
then elects (`elect.sync -1`), and the elected lane arrives on the object of the pair's leader
(one release arrival at cluster scope, its `u`-th on the object). The 4 warps of the stage in the
2 CTAs of the pair make the 8 arrivals of a phase. The leader's MMA warp polls the object, with
the parity of its earlier successful polls.

The fields are event-level facts of single threads, from the run invariants of the softmax
(`Softmax.Counts`: the tile's warp barrier, election and arrival) and of the MMA warp
(`Mma.Counts`: its polls), and the commit targets and copy barriers of the kernel's sites. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The member mask of every lane (`-1` as a 32-bit operand). -/
@[expose] def fullMask : Nat := 4294967295

/-- The full mask names every lane. -/
theorem electMember_full {lane : Nat} (h : lane < 32) : electMember fullMask lane := by
  refine ⟨h, ?_⟩
  rw [show fullMask = 2 ^ 32 - 1 by rfl, Nat.testBit_two_pow_sub_one]
  simpa using h

/-- The thread layer's facts for the second P-ready objects. -/
structure P2Facts (L : Launch) (X : Execution) : Prop where
  /-- An arrival on stage `st`'s second P-ready object of CTA `c` in tile `u` is a softmax
  thread's of the stage, of the pair led by `c`: one release unit at cluster scope without
  transaction bytes, its `u`-th arrival on the object, after the tile's warp barrier (`u + 1`
  before it) and after an election of all lanes that returned its lane. -/
  p2_arrive : ∀ {g k pc tx cnt c st : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    st < 2 → X.get (g, k) = some ⟨pc, .arrive (pReady2Bar L c st) tx cnt rel sc⟩ →
      leadCta (ctaOf L g) = c ∧ warpOf L g < 8 ∧ warpOf L g / 4 = st ∧
        tx = 0 ∧ cnt = 1 ∧ rel = true ∧ sc = .cluster ∧
        arrivals (pReady2Bar L c st) ((X.tr g).take k) + 1 = sPolls L X g st k ∧
        warpBars X g k = sPolls L X g st k ∧
        ∃ e pce inst, e < k ∧ X.get (g, e) = some ⟨pce, .elect fullMask inst (laneOf L g)⟩
  /-- A poll of stage `st`'s second P-ready object of CTA `c` is a thread's of warp 12 of `c`,
  with the parity of its earlier successful polls of the object; a successful one acquires at
  cluster scope. -/
  p2_poll : ∀ {g i pc p c st : Nat} {ok acq : Bool} {sc : MbarScope}, g < L.threads → st < 2 →
    X.get (g, i) = some ⟨pc, .wait (pReady2Bar L c st) p ok acq sc⟩ →
      ctaOf L g = c ∧ warpOf L g = 12 ∧
        p % 2 = okPolls (pReady2Bar L c st) ((X.tr g).take i) % 2 ∧
        (ok = true → acq = true ∧ sc = .cluster)
  /-- No tensor copy completes on a second P-ready object. -/
  p2_tensor : ∀ {i : EvId} {pc a c st : Nat} {sp : TensorCopy.Spec}, st < 2 →
    X.get i = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar ≠ pReady2Bar L c st
  /-- No commit arrives on a second P-ready object. -/
  p2_commit : ∀ {i : EvId} {pc c st : Nat} {sp : TcCommit.Spec} {rank : Fin 16}, st < 2 →
    X.get i = some ⟨pc, .tc (.commit sp)⟩ → TcCommit.target sp rank ≠ some (pReady2Bar L c st)
  /-- A softmax thread's warp barriers name every lane. -/
  soft_warpBar : ∀ {h j m inst : Nat}, h < L.threads → warpOf L h < 8 →
    X.WarpBar (h, j) m inst → m = fullMask

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the routes through the Tensor Memory objects

The reuse of the P-ready, S-full and O-full objects and the readiness of the accumulator for the
correction's loads go along enabling paths through four objects: the S-full and O-full objects
(the MMA thread's commits, polled by the softmax and the correction), the P-ready object (the
softmax and correction arrivals, polled by the MMA warp) and the statistics named barrier
(the softmax's `bar.arrive`, the correction's `bar.sync`). With `n = kvTiles` tiles per item:

* **softmax** (`soft_p`, `soft_gen`): its P-ready arrival of tile `u` follows its S-full poll of
  tile `u`; its statistics arrival of ordinal `G` follows `genTiles n G` S-full polls (the
  item `G / (n + 1)`'s arrival `G % (n + 1)` follows the polls of its tiles
  `0, 1, …, n - 1, n - 1`), with
  an event between (the last load's wait, the store of `α` or of `l`);
* **correction** (`corr_p`, `corr_ld`): each P-ready arrival of credit `q` is the first
  (`q = 0`), a rescale's, which follows its `bar.sync` of an ordinal `G` with `q + 1 ≤ genTiles n G`
  (`CorrSync`), or a final pass's, which follows its successful O-full poll of item `I` with
  `q ≤ n (I + 1)` (`CorrFinal`); and `q + 1 ≤ n (I' + 1)` with `I'` its successful O-full polls
  before it. A load of the stage's accumulator of credit `q` is a rescale's or a final pass's in
  the same sense;
* **MMA warp** (`mma_commit`, `mma_elect`, `mma_pv`): a commit to an S-full or O-full object is
  issued by a lane of warp 12 of a leader CTA after one of its full-mask elections at which it had
  polled the stage's P-ready objects at least the commit's tile count (S-full: the commits before
  it, on both P-ready objects; O-full: `n` times the items before it, plus `n`); the lanes of the
  warp have polled the P-ready objects equally often at their elections of one ordinal (the
  election ordinals of one instance agree by `ElectOrdinal`); a PV MMA of tile `u` of item `I`
  has `n I < u + 1` polls.

The fields are event-level facts of single threads from the run invariants of the softmax
(`Softmax.Counts`), the correction (`Correction.Counts`) and the MMA warp (`Mma.Counts`);
`mma_elect` compares lanes of one warp running the same counts. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem kvTiles_pos {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) :
    0 < kvTiles L := by
  have h1 := skOf_eq hpre
  have h2 := hpre.skPos
  unfold kvTiles
  omega

/-- The S-full polls before a softmax thread's statistics arrival of ordinal `G`, with `n` tiles
per item. -/
@[expose] def genTiles (n G : Nat) : Nat := n * (G / (n + 1)) + min (G % (n + 1) + 1) n

/-- Commits of thread `g` to stage `st`'s O-full object of its CTA before its event `i`. -/
@[expose] def oFullCommits (L : Launch) (X : Execution) (g st i : Nat) : Nat :=
  ((X.tr g).take i).countP (commitsTo (oFullBar L (ctaOf L g) st))

/-- A correction thread's event `i` of stage `st` follows its `bar.sync` on its statistics
barrier of the stage of an ordinal `G` with `v ≤ genTiles n G`. -/
@[expose] def CorrSync (L : Launch) (X : Execution) (h st i v : Nat) : Prop :=
  ∃ y pc, y < i ∧
    X.get (h, y) = some ⟨pc, .bar (statsId st (warpOf L h - 8)) (some 64) .sync⟩ ∧
    v ≤ genTiles (kvTiles L) (barOrd X h y (statsId st (warpOf L h - 8)))

/-- A correction thread's event `i` of stage `st` follows its successful O-full poll of the stage
with `I` earlier ones and `v ≤ n (I + 1)`. -/
@[expose] def CorrFinal (L : Launch) (X : Execution) (h st i v : Nat) : Prop :=
  ∃ j pc p acq sc, j < i ∧
    X.get (h, j) = some ⟨pc, .wait (oFullBar L (ctaOf L h) st) p true acq sc⟩ ∧
    v ≤ kvTiles L * (okPolls (oFullBar L (ctaOf L h) st) ((X.tr h).take j) + 1)

/-- The thread layer's facts for the routes through the Tensor Memory objects. -/
structure RouteFacts (L : Launch) (X : Execution) : Prop where
  /-- A softmax arrival on its stage's P-ready object follows its S-full poll of the tile. -/
  soft_p : ∀ {g i pc tx cnt : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    warpOf L g < 8 →
    X.get (g, i) = some ⟨pc,
      .arrive (pReadyBar L (leadCta (ctaOf L g)) (warpOf L g / 4)) tx cnt rel sc⟩ →
    pArr L X g (warpOf L g / 4) i + 1 ≤ sPolls L X g (warpOf L g / 4) i
  /-- A softmax statistics arrival of ordinal `G` follows `genTiles n G` S-full polls, with an
  event between. -/
  soft_gen : ∀ {g a pc id : Nat} {cnt : Option Nat} {m : BarMode}, g < L.threads →
    warpOf L g < 8 → X.get (g, a) = some ⟨pc, .bar id cnt m⟩ → id ≠ 2 →
    ∃ e < a, genTiles (kvTiles L) (barOrd X g a id) ≤ sPolls L X g (warpOf L g / 4) e
  /-- A correction arrival of credit `q` on stage `st`'s P-ready object: `q + 1 ≤ n (I' + 1)` with
  `I'` its successful O-full polls of the stage before it, and it is the first, a rescale's or a
  final pass's. -/
  corr_p : ∀ {h i pc tx cnt st : Nat} {rel : Bool} {sc : MbarScope}, h < L.threads →
    8 ≤ warpOf L h → warpOf L h < 12 → st < 2 →
    X.get (h, i) = some ⟨pc, .arrive (pReadyBar L (leadCta (ctaOf L h)) st) tx cnt rel sc⟩ →
    pArr L X h st i + 1 ≤
        kvTiles L * (okPolls (oFullBar L (ctaOf L h) st) ((X.tr h).take i) + 1) ∧
      (pArr L X h st i = 0 ∨ CorrSync L X h st i (pArr L X h st i + 1) ∨
        CorrFinal L X h st i (pArr L X h st i))
  /-- A correction load reads some values of one stage's accumulator; of credit `q`, it is a
  rescale's or a final pass's. -/
  corr_ld : ∀ {h i a : Nat} {vals : List Value}, h < L.threads → 8 ≤ warpOf L h →
    warpOf L h < 12 → X.TLd (h, i) a vals .s32x32b → ∃ st < 2, 0 < vals.length ∧
      (∀ j < vals.length, InO st (tcDataCell32 L h a j)) ∧
      (CorrSync L X h st i (pArr L X h st i + 1) ∨ CorrFinal L X h st i (pArr L X h st i))
  /-- A commit to stage `st`'s S-full or O-full object is a lane's of warp 12 of a leader CTA,
  after one of its full-mask elections at which it had polled the stage's P-ready objects at least
  the commit's tile count. -/
  mma_commit : ∀ {y : EvId} {s : TcCommit.Spec} {st : Nat}, X.Commit y s → st < 2 →
    (s.mbar = sFullBar L (ctaOf L y.1) st ∨ s.mbar = oFullBar L (ctaOf L y.1) st) →
    y.1 < L.threads ∧ warpOf L y.1 = 12 ∧ leadCta (ctaOf L y.1) = ctaOf L y.1 ∧
      ∃ k pc inst l, k < y.2 ∧ X.Elect (y.1, k) pc fullMask inst l ∧
        (s.mbar = sFullBar L (ctaOf L y.1) st → sCommits L X y.1 st y.2 ≤ pPolls L X y.1 st k ∧
          sCommits L X y.1 st y.2 ≤ p2Polls L X y.1 st k) ∧
        (s.mbar = oFullBar L (ctaOf L y.1) st →
          kvTiles L * (oFullCommits L X y.1 st y.2 + 1) ≤ pPolls L X y.1 st k)
  /-- The lanes of the MMA warp have polled the P-ready objects equally often at their elections
  of one ordinal. -/
  mma_elect : ∀ {h h' e e' pc pc' mask mask' inst inst' l l' st : Nat}, h < L.threads →
    warpOf L h = 12 → SameWarp L h h' → st < 2 → X.Elect (h, e) pc mask inst l →
    X.Elect (h', e') pc' mask' inst' l' →
    ((X.tr h).take e).countP isElectEv = ((X.tr h').take e').countP isElectEv →
    pPolls L X h st e = pPolls L X h' st e' ∧ p2Polls L X h st e = p2Polls L X h' st e'
  /-- A PV MMA of tile `u` of item `I` (`I` O-full commits of its stage before it) has `n I < u + 1`
  P-ready polls of its stage before it. -/
  mma_pv : ∀ {x : EvId} {cell : Cell} {st : Nat}, IsMma X x → X.MmaCell x cell → InO st cell →
    kvTiles L * oFullCommits L X x.1 st x.2 < pPolls L X x.1 st x.2

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the lifetime of the Tensor Memory allocation

Barrier 2 (`bar.sync 2, 416` / `bar.arrive 2, 416`) has two generations, made by the 13 warps
0-12 of each CTA (the softmax warps 0-7, the correction warps 8-11 and the MMA warp 12):

* **generation 0** (ordinal 0): warp 12's `bar.sync` right after its allocation (PTX 715), the
  softmax's (1619) and the correction's (4521) before their first Tensor Memory access; the MMA
  warp issues its MMAs after it;
* **generation 1** (ordinal 1): warp 12's `bar.sync` after relinquishing the allocation permit
  (1505), the softmax's (4513) and the correction's (5704) `bar.arrive` after their last
  `tcgen05` event (load, store, `wait::ld` or `wait::st`) and, for the correction, after its
  O-full polls of every item.

After its `bar.sync` of ordinal 1 a thread of warp 12 arrives (release, at cluster scope by the
assumption `clusterMbar`) on the other CTA's handshake barrier `+320`, then polls its own until
an acquire poll (cluster scope) succeeds, and deallocates.

The fields are facts of single threads' events, to be proved from the run invariants of the
softmax, correction and MMA roles. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- Thread `g`'s event `b` is a `bar.sync 2, 416` with `o` earlier events on barrier 2. -/
@[expose] def Bar2Sync (X : Execution) (g b o : Nat) : Prop :=
  ∃ pc, X.get (g, b) = some ⟨pc, .bar 2 (some 416) .sync⟩ ∧ barOrd X g b 2 = o

/-- The thread layer's facts for the lifetime of the Tensor Memory allocation. -/
structure TmemLifeFacts (L : Launch) (X : Execution) : Prop where
  /-- An event on barrier 2 is a thread's of warps 0-12. -/
  bar2_warp : ∀ {g i pc : Nat} {cnt : Option Nat} {m : BarMode}, g < L.threads →
    X.get (g, i) = some ⟨pc, .bar 2 cnt m⟩ → warpOf L g < 13
  /-- An event of a thread of warp 12 on barrier 2 follows the thread's allocation. -/
  bar2_alloc : ∀ {g b pc : Nat} {cnt : Option Nat} {m : BarMode}, g < L.threads →
    warpOf L g = 12 → X.get (g, b) = some ⟨pc, .bar 2 cnt m⟩ →
      ∃ j < b, ∃ pca grp dst n, X.get (g, j) = some ⟨pca, .tc (.resource grp dst (.alloc n))⟩
  /-- A thread of warps 0-12 exits after two events on barrier 2. -/
  exit_bar2 : ∀ {g k pc : Nat}, g < L.threads → warpOf L g < 13 →
    X.get (g, k) = some ⟨pc, .exit⟩ → 2 ≤ barOrd X g k 2
  /-- A softmax or correction Tensor Memory load or store follows the thread's `bar.sync 2` of
  ordinal 0. -/
  tc_sync : ∀ {h k a : Nat} {vals : List Value}, h < L.threads → warpOf L h < 12 →
    (X.TLd (h, k) a vals .s32x32b ∨ X.TSt (h, k) a vals .s32x32b) → ∃ b < k, Bar2Sync X h b 0
  /-- An MMA follows its thread's `bar.sync 2` of ordinal 0. -/
  mma_sync : ∀ {x : EvId}, IsMma X x → ∃ b < x.2, Bar2Sync X x.1 b 0
  /-- A softmax or correction `tcgen05` event (a load, a store or a wait for one) has at most one
  event on barrier 2 before it. -/
  wait_bar2 : ∀ {h k pc : Nat} {wk : TcKind}, h < L.threads → warpOf L h < 12 →
    X.get (h, k) = some ⟨pc, .tc wk⟩ → barOrd X h k 2 ≤ 1
  /-- A correction thread's event on barrier 2 of ordinal 1 follows, for each stage, one
  successful poll of the stage's O-full object of its CTA per item of its cluster. -/
  corr_items : ∀ {h b pc st I : Nat} {cnt : Option Nat} {m : BarMode}, h < L.threads →
    8 ≤ warpOf L h → warpOf L h < 12 → X.get (h, b) = some ⟨pc, .bar 2 cnt m⟩ →
    barOrd X h b 2 = 1 → st < 2 → workOf L h I < totOf L →
      I + 1 ≤ okPolls (oFullBar L (ctaOf L h) st) ((X.tr h).take b)
  /-- An MMA is in an item of its cluster: for a stage, the work item of its O-full commits
  before it is below the item count. -/
  mma_item : ∀ {x : EvId}, IsMma X x →
    ∃ st < 2, workOf L x.1 (oFullCommits L X x.1 st x.2) < totOf L
  /-- A deallocation follows its thread's `bar.sync 2` of ordinal 1. -/
  dealloc_sync : ∀ {g k pc a n : Nat} {grp : CtaGroup} {dst : Option Loc}, g < L.threads →
    X.get (g, k) = some ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩ → ∃ b < k, Bar2Sync X g b 1
  /-- A deallocation follows its thread's successful acquire poll, at cluster scope, of its CTA's
  handshake barrier. -/
  dealloc_wait : ∀ {g k pc a n : Nat} {grp : CtaGroup} {dst : Option Loc}, g < L.threads →
    X.get (g, k) = some ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩ →
      ∃ w < k, ∃ pcw p, X.get (g, w) =
        some ⟨pcw, .wait (FBar.loc L (ctaOf L g) .dealloc) p true true .cluster⟩
  /-- An arrival on a handshake barrier is a release at cluster scope, after its thread's
  `bar.sync 2` of ordinal 1. -/
  hs_release : ∀ {g y pc tx c cta : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    X.get (g, y) = some ⟨pc, .arrive (FBar.loc L cta .dealloc) tx c rel sc⟩ →
      rel = true ∧ sc = .cluster ∧ ∃ b < y, Bar2Sync X g b 1

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the memory regions and the statistics counts

The threads' own accesses of memory and their counts of statistics-barrier events, which the
protocols of the base word, the rings, the output and the statistics barriers take:

* **The threads' accesses** (`access_shared`, `access_low`): every memory access of a thread is a
  shared access (the kernel's only generic accesses are `ld.shared` and `st.shared`), below the
  ring regions (offset `68608`): the base word, the statistics words and the staging buffers.
* **The base word** (`base_write`, `base_written`, `base_read`): only warp 12 accesses the base
  word `+328`. Lane 0 writes it once, the four bytes of its allocation's address, as the event
  right after its allocation (PTX 714) and before its first event on barrier 2; every lane reads
  it after its `bar.sync 2` of ordinal 0 (PTX 715, 716).
* **The statistics counts** (`soft_stats_exit`, `corr_stats_sync`): every item makes
  `kvBlocks + 1` generations of each statistics barrier (an arrival of the softmax warp per credit
  poll, a `bar.sync` of the correction warp per load of the stage's word). At its exit a softmax
  thread has made them all for every item that passed the loop test; a correction thread's
  `bar.sync` on a statistics barrier is of such an item. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The thread layer's facts for the memory regions and the statistics counts. -/
structure OlderFacts (P : Params) (L : Launch) (X : Execution) : Prop where
  /-- A thread's memory access is of shared memory. -/
  access_shared : ∀ {g k : Nat} {a : Acc} {w : Bool}, X.Access (g, k) a w →
    a.loc.space = .shared
  /-- A thread's access lies below the ring regions. -/
  access_low : ∀ {g k : Nat} {a : Acc} {w : Bool} {l : Loc}, X.Access (g, k) a w → a.Covers l →
    l.addr < L.sharedBase + 68608
  /-- A thread's write of a base-word byte is lane 0 of warp 12's write of its CTA's whole base
  word, four bytes, the event right after an allocation and before the thread's first event on
  barrier 2. -/
  base_write : ∀ {g k : Nat} {a : Acc} {bs : List Byte} {l : Loc}, X.Writes (g, k) a bs →
    a.Covers l → L.sharedBase + 328 ≤ l.addr → l.addr < L.sharedBase + 332 →
      g % L.block = 384 ∧ a.loc = baseLoc L (ctaOf L g) ∧ a.size = 4 ∧ bs.length = 4 ∧
        barOrd X g k 2 = 0 ∧
        ∃ j pc grp dst n, k = j + 1 ∧
          X.get (g, j) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩
  /-- Lane 0 of warp 12 writes its CTA's base word, four bytes, before its first event on
  barrier 2. -/
  base_written : ∀ {g i pc : Nat} {cnt : Option Nat} {m : BarMode}, g < L.threads →
    g % L.block = 384 → X.get (g, i) = some ⟨pc, .bar 2 cnt m⟩ →
      ∃ k < i, ∃ a bs, X.Writes (g, k) a bs ∧ a.loc = baseLoc L (ctaOf L g) ∧ a.size = 4
  /-- A thread's read of a base-word byte is a thread of warp 12's, after its `bar.sync 2` of
  ordinal 0. -/
  base_read : ∀ {g k : Nat} {a : Acc} {bs : List (Option Byte)} {l : Loc}, X.Reads (g, k) a bs →
    a.Covers l → L.sharedBase + 328 ≤ l.addr → l.addr < L.sharedBase + 332 →
      warpOf L g = 12 ∧ ∃ b < k, Bar2Sync X g b 0
  /-- At its exit, a softmax thread has made `kvBlocks + 1` events on its statistics barrier for
  every item up to each one that passed the loop test. -/
  soft_stats_exit : ∀ {g k pc u : Nat}, g < L.threads → warpOf L g < 8 →
    X.get (g, k) = some ⟨pc, .exit⟩ → workOf L g u < totOf L →
      (kvBlocks P + 1) * (u + 1) ≤ barOrd X g k (warpOf L g + 3)
  /-- A correction thread's `bar.sync` on a statistics barrier is of an item that passed the loop
  test: it has fewer earlier events on the barrier than `kvBlocks + 1` per item up to that
  one. -/
  corr_stats_sync : ∀ {g j pc id : Nat} {cnt : Option Nat}, g < L.threads → 8 ≤ warpOf L g →
    warpOf L g < 12 → X.IsBarrier (g, j) id cnt pc → id ≠ 2 →
      ∃ u, workOf L g u < totOf L ∧ barOrd X g j id < (kvBlocks P + 1) * (u + 1)

end
end PTX.Kernels.FlashAttn4Fwd.Proof
