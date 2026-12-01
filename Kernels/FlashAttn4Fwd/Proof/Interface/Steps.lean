-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public import Kernels.FlashAttn4Fwd.Proof.Ref.TimeDef
public import Lemmas.Order.Order
public import Lemmas.Tcgen05.TcMmaSource
public import Lemmas.V5.Progress.Rank
public import Lemmas.V5.Progress.Warp
public import Lemmas.Tcgen05.TcSharedAddress
public import Lemmas.Tensor.BoxWrite

public section

/-! # What the thread layer exports for the commits, the MMA issues and the stops

* **Commits.** Every `tcgen05.commit` is the leader CTA's MMA warp's (warp 12), to a table
  barrier of its own CTA other than the handshake barrier, `cta_group::2` with mask `3` over the
  pair from its CTA (`Mma.cSpec`, `Mma.cBar`: S-full, KV-empty, Q-empty, O-full).
* **Initializations.** A thread of warp 0 that reaches its cluster arrival initialized every
  barrier of its CTA but the handshake barrier before it, unless a full-mask election before it
  returned another lane (the prologue's elected lane initializes the 36 table barriers).
* **MMA issues.** Every MMA's lane masks are zero, so each of its result cells is written
  (`mma_reads`, and it writes one: `mma_cell`); a QK MMA reads its A operand from shared memory
  (`qk_smem`); its shape, masks, CTA group, shared descriptors and addresses are those the
  MMA sites' templates check (`mma_shape`, from `Mma.qk_isMma`, `Mma.pv_isMma`).
* **Stops.** No site of a machine has an undefined-behaviour template, so undefined behaviour
  fires only after the thread's machine stopped (`ub_stop`). The machines stop only at the
  thread's exit (its last event) or after a read they do not follow (`stop_cause`, `BadRead`):
  a `tcgen05.ld` returning a value that is not a single-precision float (softmax `.ld`,
  correction `rldW`/`fldW`); a correction thread's
  `ld.shared` whose bytes do not rebuild to a canonical single-precision word (`F32Read`: a float
  payload or a pattern with no bit above bit 31; `ldA`, `ldL` and
  the `credit 4|5` division that follows); warp 12's read of its base word whose bytes rebuild
  to nothing or to a value with no bit pattern (`Value.regBits`: the machine stops at the
  read-back, `Mma.ldBase`, or at the hand-off poll before the deallocation that reads it); or
  a broadcast shuffle returning a value other than the thread's own source value (the
  prologue's, the loader's `head`, the MMA warp's `shflQ`/`shfl`: every lane holds the value
  lane 0 broadcasts). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- Every value of a load is a single-precision float. -/
@[expose] def F32s (vals : List Value) : Prop := ∀ v ∈ vals, ∃ x, v = .float .f32 x

/-- Event `j` of thread `g` is a read whose value its machine does not follow. -/
@[expose] def BadRead (L : Launch) (X : Execution) (g j : Nat) : Prop :=
  (∃ pc a vals, X.get (g, j) = some ⟨pc, .tc (.ld a vals .s32x32b)⟩ ∧ ¬ F32s vals) ∨
  (∃ pc a bs, X.get (g, j) = some ⟨pc, .rd a bs⟩ ∧ 8 ≤ warpOf L g ∧ warpOf L g < 12 ∧
    ¬ ∃ x, F32Read bs x) ∨
  (∃ pc a bs, X.get (g, j) = some ⟨pc, .rd a bs⟩ ∧ warpOf L g = 12 ∧
    a.loc = baseLoc L (ctaOf L g) ∧ a.size = 4 ∧
    ∀ v, rebuild 3 bs = .ok v → v.regBits = none) ∨
  (∃ pc md a b c recv ok, X.get (g, j) = some ⟨pc, .shfl md a b c recv ok⟩ ∧ recv ≠ a)

/-- The thread layer's facts for the commits, the MMA issues and the stops. -/
structure TcFacts (L : Launch) (X : Execution) : Prop where
  /-- A commit is warp 12's of a leader CTA, to a barrier of its CTA other than the handshake
  barrier, over the pair from its CTA with mask 3. -/
  commit_spec : ∀ {g k pc : Nat} {sp : TcCommit.Spec}, g < L.threads →
    X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩ →
      warpOf L g = 12 ∧ ctaOf L g % 2 = 0 ∧ ∃ b : FBar, b ≠ .dealloc ∧
        sp = ⟨.two, b.loc L (ctaOf L g), 3, ctaOf L g, 2⟩
  /-- A thread of warp 0 that reaches its cluster arrival initialized every barrier of its CTA
  but the handshake barrier before it, unless a full-mask election before it returned another
  lane. -/
  init_done : ∀ {g : Nat}, g < L.threads → warpOf L g = 0 → clFirst X g < (X.tr g).length →
    (∀ b : FBar, b ≠ .dealloc → ∃ k < clFirst X g, ∃ pc n,
      X.get (g, k) = some ⟨pc, .mbInit (b.loc L (ctaOf L g)) n⟩) ∨
    ∃ k < clFirst X g, ∃ pc inst l, X.Elect (g, k) pc 4294967295 inst l ∧ l ≠ laneOf L g
  /-- Every result cell of an MMA is written (its lane masks are zero). -/
  mma_reads : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    {row col : Nat} {cell : Cell}, X.MmaIssue i d s acc mask →
    resultCell s d row col = some cell → X.MmaCell i cell
  /-- Every MMA writes a cell. -/
  mma_cell : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat},
    X.MmaIssue i d s acc mask → ∃ cell, X.MmaCell i cell
  /-- An MMA writing a cell of stage `st < 2`'s scores reads its A operand from shared memory. -/
  qk_smem : ∀ {i : EvId} {d st : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    {cell : Cell}, st < 2 → X.MmaIssue i d s acc mask → X.MmaCell i cell → InS st cell →
      s.aTmem = none
  /-- An MMA has the issue shape its site's template checks. -/
  mma_shape : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat},
    X.MmaIssue i d s acc mask → IssueShape L i d s mask
  /-- Undefined behaviour fires only after the thread's machine stopped. -/
  ub_stop : ∀ {g k pc : Nat} {f : Fault}, g < L.threads → X.get (g, k) = some ⟨pc, .ub f⟩ →
    St L X g k = none ∨ St L X g k = some none
  /-- A machine stops only at the thread's exit or after a read it does not follow. -/
  stop_cause : ∀ {g i : Nat} {d : ThreadD}, g < L.threads → St L X g i = some (some d) →
    (St L X g (i + 1) = none ∨ St L X g (i + 1) = some none) →
      (∃ pc, X.get (g, i) = some ⟨pc, .exit⟩) ∨ ∃ j ≤ i, BadRead L X g j

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- Two threads of one warp group (four warps) loading or storing one Tensor Memory cell are one
thread: the cell's CTA, lane quarter and lane are the thread's. -/
theorem cell_thread (hpre : Pre P L mem0) {h h' a a' j j' : Nat}
    (hst : warpOf L h / 4 = warpOf L h' / 4)
    (hc : tcDataCell32 L h a j = tcDataCell32 L h' a' j') : h = h' := by
  simp only [tcDataCell32, laneBase, laneOf, Cell.mk.injEq] at hc
  obtain ⟨h1, h2, -⟩ := hc
  unfold warpOf at *
  rw [hpre.block] at *
  omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the lanes of a warp

All lanes of a warp run one role on one work schedule, so what a lane does at a poll or at a
warp-collective `tcgen05` instruction is a function of its warp and of how far it has come. The
fields state this per thread, at the states of its machine (`St`), with functions of the warp
(`warpKey`: the CTA and the warp in it):

* **Polls.** The object and the parity of a poll are a function of the warp, the position and the
  poll's round (`pollRound`: the successful polls at that position before it) (`poll_round`).
  The MMA warp's KV polls compute their ring slot from the item and the trip, so one position
  polls different slots in different rounds; the round fixes the item and the trip.
* **Rounds.** Two distinct lanes of a warp polling at one position followed by a poll branch (a
  guarded `bra.uni` on the poll's predicate, `Kernel.pollBranch`) in different rounds, when they
  poll different objects, are ordered in the execution-dependency order (`poll_order`, a pairwise
  fact: `PollRounds`; EXT-DEPENDENCY-ORDER): in `hb`, or, at the loader's and the MMA warp's
  loop poll branches (`rdvSites`), through a full-mask `elect.sync` or `shfl.sync` instance
  between them. Every poll branch is selected by `Assumptions.pollAgree` (ASM-POLL-AGREE), so polls
  of one object need no order. The MMA warp's inner P-ready polls are followed by a plain `@p bra`,
  which ERR-NONUNIFORM-GUARD does not constrain.
* **Collectives.** The `n`-th warp-collective `tcgen05` event of a lane is at a source position
  and has operands (`tcStatic`: without the loaded or stored values) that are a function of the
  warp and `n` (`tc_seq`); a lane performs fewer than a number of them fixed by its warp, and has
  performed at least that many when it exits (`tc_count`).

`poll_round`, `tc_seq` and `tc_count` are facts of each thread's own events, for the role run
invariants (the per-site event counts of `Mma.Counts`, `Loader`, `Store`, `Softmax`,
`Correction`). `poll_order` relates two lanes and is not a fact of one thread's run:

* the softmax warps (0-7) execute `bar.warp.sync` between the rounds of their loop, which orders
  the lanes (`WarpBarSync`, MEM-BASE-CAUSALITY) when an event of the earlier lane lies between its
  poll and the barrier, and one of the later lane between the barrier and its poll;
* the MMA warp (12) and the loader warp (14) run on all 32 lanes, and between two rounds of a poll
  a lane that the elections do not return executes only `elect.sync`, `shfl.sync` and local
  instructions. Their collectives order the lanes not in `hb` but in the execution-dependency
  order (`DepStep`, DEP-ORDER), so at their loop poll branches (`rdvSites`) the rounds are met
  through a full-mask collective. `PollRounds.of_collectives`
  (`Lemmas.Flow.PollRendezvous`) reduces this to facts of each lane's own events: after its poll of
  a round, and before each poll of a later round, a lane performs the collective (`CollAt`: its
  `n`-th shuffle, or a full-mask election with `n` elections before it) of an ordinal fixed by the
  warp, the position and the round;
* the correction warps (8-11) arrive on mbarriers on every lane; an order between their rounds
  runs through the phases of other roles, some completed by `tcgen05.commit`, whose arrivals are
  not thread releases (`MbarRelease`);
* the store warp (13) spins on all 32 lanes at its two staged waits, each on one barrier per CTA.
  A lane whose poll of one item's phase fails and a lane whose poll of the next item's phase
  succeeds are ordered by no chain (the next phase's arrivals do not reach the lane still
  spinning); its polls are of one object at each position, so they need no order. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The warp of a thread in the grid: its CTA and its warp in the CTA. -/
@[expose] def warpKey (L : Launch) (g : Nat) : Nat × Nat := (ctaOf L g, warpOf L g)

/-- Two threads of a warp have one key. -/
theorem warpKey_eq {L : Launch} {g h : Nat} (hw : SameWarp L g h) : warpKey L g = warpKey L h := by
  obtain ⟨⟨-, -, hc⟩, hwp⟩ := hw
  simp only [warpKey, ctaOf, warpOf, hc, hwp]

/-- The poll branches of the loops of the loader warp (14: pcs 262-423) and of the MMA warp
(12: pcs 596-1058), at which the proof meets the rounds of a poll through the warp collectives
between them. Between two rounds of such a poll a lane that the elections do not return executes
only `elect.sync`, `shfl.sync`, polls and local instructions; the branches after the polls executed
once per thread (the loader's tail and the MMA warp's handshake) are not listed. -/
@[expose] def rdvSites : List Nat :=
  [262, 292, 322, 352, 383, 423, 596, 602, 671, 752, 755, 809, 877, 1004, 1007, 1058]

/-- The position is one of `rdvSites`. -/
@[expose] def rdvPos (pc : Nat) : Bool := rdvSites.contains pc

/-- The thread layer's facts about the lanes of a warp. -/
structure WarpSyncFacts (L : Launch) (X : Execution) : Prop where
  /-- The object and the parity of a poll are a function of the warp, the position and the
  poll's round. -/
  poll_round : ∃ R : Nat × Nat → Nat → Nat → Loc × Nat,
    ∀ {g k pc : Nat} {m : Loc} {p : Nat} {ok acq : Bool} {sc : MbarScope} {d : ThreadD},
      g < L.threads → St L X g k = some (some d) →
      X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
      R (warpKey L g) pc (pollRound pc ((X.tr g).take k)) = (m, p % 2)
  /-- Two distinct lanes of a warp polling at one position followed by a poll branch in different
  rounds, when they poll different objects, are ordered: in `hb`, or through a full-mask collective
  at `rdvSites`. -/
  poll_order : PollRounds L kernel Assumptions.all X
  /-- The source position and the operands of the `n`-th warp-collective `tcgen05` event of a
  lane are a function of the warp and `n`. -/
  tc_seq : ∃ F : Nat × Nat → Nat → Nat × TcKind,
    ∀ {g k pc n : Nat} {kd : TcKind} {d : ThreadD}, g < L.threads →
      St L X g k = some (some d) → X.get (g, k) = some ⟨pc, .tc kd⟩ → X.TcK (g, k) n →
      F (warpKey L g) n = (pc, tcStatic kd)
  /-- A lane performs fewer warp-collective `tcgen05` events than a number fixed by its warp,
  and has performed at least that many when it exits. -/
  tc_count : ∃ T : Nat × Nat → Nat,
    (∀ {g k n : Nat} {d : ThreadD}, g < L.threads → St L X g k = some (some d) →
      X.TcK (g, k) n → n < T (warpKey L g)) ∧
    (∀ {g k pc : Nat} {d : ThreadD}, g < L.threads → St L X g k = some (some d) →
      X.get (g, k) = some ⟨pc, .exit⟩ → T (warpKey L g) ≤ ((X.tr g).take k).countP isTcColl)

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the exits

The CTAs exit without a cluster barrier; what orders a CTA's shared-memory uses before the
exit of the other CTA of its pair is the end of the Tensor Memory protocol. Barrier 2 (416
threads: the softmax warps 0–7, the correction warps 8–11 and the MMA warp 12) is used twice by
each of these threads: once after the allocation (a `bar.sync`), once after its last use of
Tensor Memory (the softmax's and correction's `bar.arrive`, the MMA warp's `bar.sync`). After its
second `bar.sync 2`, each lane of the MMA warp arrives on the other CTA's handshake barrier
(`+320`, release at cluster scope), waits on its own CTA's (acquire at cluster scope) and
deallocates; then it exits.

The fields are facts of single threads, from the run invariants of the softmax, correction, MMA
and loader roles and the sites of their barrier operations:

* barrier 2 is used only by warps 0–12 (`bar2_warp`), and each of them makes two barrier-2 events
  before its exit (`bar2_exit`);
* a thread polls only barriers of its own CTA (`wait_own`);
* a thread's use of the other CTA of its pair other than the handshake arrival, that is, an
  arrival on a barrier of another CTA or a commit (`PeerEvent`), comes before its second
  barrier-2 event (`peer_bar2`);
* the handshake arrival is a release at cluster scope after the thread's second barrier-2 event,
  a `bar.sync` (`hs_arrive`); a successful handshake poll acquires at cluster scope (`hs_wait`);
* a lane of the MMA warp exits after its handshake arrival on the other CTA's barrier and its
  successful poll of its own CTA's (`mma_exit`);
* at its handshake arrival, a lane of the leader CTA's MMA warp has polled each ring full barrier
  for every use of an item that passed the loop test (`mma_full`);
* at its exit, a softmax thread has polled its stage's S-full object for every score tile of an
  item that passed the loop test (`soft_exit`), and a correction thread each stage's O-full object
  for every such item (`corr_exit`);
* the MMA thread's MMAs, S-full and O-full commits are of items that passed the loop test: an MMA
  of stage `st` comes before the stage's O-full commit of its item (`mma_ofull`), a commit to an
  S-full object is of score tile `n` of item `n / kvBlocks` (`sfull_commit`), one to an O-full
  object of the item of its count (`ofull_commit`);
* a commit notifies a ring empty barrier, an S-full or an O-full object (`commit_target`);
* at its exit, the elected loader lane has polled its CTA's `qEmpty 1` once more than its
  `qEmpty 0` (the drain polls stage 1 only, `loader_q`); a commit to `qEmpty 0` is at site 995,
  and the MMA thread's commit to `qEmpty 1` of the same use is its next commit (`q_next`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- An event of thread `g` that uses the other CTA of its pair, other than the handshake
arrival: an arrival on a barrier of another CTA that is not a handshake barrier, or a commit. -/
@[expose] def PeerEvent (L : Launch) (g : Nat) (ev : Event) : Prop :=
  (∃ m tx cnt rel sc, ev.kind = .arrive m tx cnt rel sc ∧ m.cta ≠ ctaOf L g ∧
    m ≠ FBar.loc L m.cta .dealloc) ∨
  ∃ sp, ev.kind = .tc (.commit sp)

/-- The thread layer's facts for the exits. -/
structure ExitFacts (P : Params) (L : Launch) (X : Execution) : Prop where
  /-- An event on barrier 2 is a thread's of warps 0–12. -/
  bar2_warp : ∀ {g i pc : Nat} {cnt : Option Nat} {m : BarMode}, g < L.threads →
    X.get (g, i) = some ⟨pc, .bar 2 cnt m⟩ → warpOf L g < 13
  /-- A thread of warps 0–12 exits after two events on barrier 2. -/
  bar2_exit : ∀ {g k pc : Nat}, g < L.threads → warpOf L g < 13 →
    X.get (g, k) = some ⟨pc, .exit⟩ → 2 ≤ barOrd X g k 2
  /-- A poll names a barrier of its thread's CTA. -/
  wait_own : ∀ {g k pc p : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}, g < L.threads →
    X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ → m.cta = ctaOf L g
  /-- A use of the other CTA but the handshake arrival comes before the thread's second event on
  barrier 2. -/
  peer_bar2 : ∀ {g k : Nat} {ev : Event}, g < L.threads → X.get (g, k) = some ev →
    PeerEvent L g ev → warpOf L g < 13 ∧ barOrd X g k 2 ≤ 1
  /-- A handshake arrival is a release at cluster scope, after the thread's second event on
  barrier 2, a `bar.sync`. -/
  hs_arrive : ∀ {g k pc tx cnt cta : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    X.get (g, k) = some ⟨pc, .arrive (FBar.loc L cta .dealloc) tx cnt rel sc⟩ →
      rel = true ∧ sc = .cluster ∧
        ∃ i < k, ∃ pci cnti, X.IsBarrier (g, i) 2 cnti pci ∧ barOrd X g i 2 = 1
  /-- A successful handshake poll acquires at cluster scope. -/
  hs_wait : ∀ {g k pc p cta : Nat} {acq : Bool} {sc : MbarScope}, g < L.threads →
    X.get (g, k) = some ⟨pc, .wait (FBar.loc L cta .dealloc) p true acq sc⟩ →
      acq = true ∧ sc = .cluster
  /-- A lane of warp 12 exits after its arrival on the other CTA's handshake barrier and a
  successful poll of its own CTA's. -/
  mma_exit : ∀ {g k pc : Nat}, g < L.threads → warpOf L g = 12 →
    X.get (g, k) = some ⟨pc, .exit⟩ →
      ∃ a w, a < w ∧ w < k ∧
        (∃ pca tx cnt rel sc, X.get (g, a) =
          some ⟨pca, .arrive (FBar.loc L (pairCta (ctaOf L g)) .dealloc) tx cnt rel sc⟩) ∧
        ∃ pcw acq sc, X.get (g, w) =
          some ⟨pcw, .wait (FBar.loc L (ctaOf L g) .dealloc) 0 true acq sc⟩
  /-- At its handshake arrival, a lane of the even CTA's warp 12 has made a successful poll of a
  ring full barrier of its CTA for every use whose item passed the loop test. -/
  mma_full : ∀ {g a pc tx cnt u : Nat} {rel : Bool} {sc : MbarScope} {b : FBar},
    g < L.threads → warpOf L g = 12 → ctaOf L g % 2 = 0 →
    X.get (g, a) = some ⟨pc, .arrive (FBar.loc L (pairCta (ctaOf L g)) .dealloc) tx cnt rel sc⟩ →
    b.isFull → workOf L g (useItem P b u) < totOf L →
      u < okPolls (b.loc L (ctaOf L g)) ((X.tr g).take a)
  /-- At its exit, a softmax thread has polled its stage's S-full object of its CTA for every score
  tile of an item that passed the loop test. -/
  soft_exit : ∀ {g k pc u : Nat}, g < L.threads → warpOf L g < 8 →
    X.get (g, k) = some ⟨pc, .exit⟩ → workOf L g (u / kvBlocks P) < totOf L →
      u < okPolls (sFullBar L (ctaOf L g) (warpOf L g / 4)) ((X.tr g).take k)
  /-- At its exit, a correction thread has polled each stage's O-full object of its CTA for every
  item that passed the loop test. -/
  corr_exit : ∀ {g k pc u st : Nat}, g < L.threads → 8 ≤ warpOf L g → warpOf L g < 12 →
    X.get (g, k) = some ⟨pc, .exit⟩ → st < 2 → workOf L g u < totOf L →
      u < okPolls (oFullBar L (ctaOf L g) st) ((X.tr g).take k)
  /-- An MMA of stage `st` comes before the stage's O-full commit of its item, which passed the
  loop test. -/
  mma_ofull : ∀ {g k d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat},
    X.MmaIssue (g, k) d s acc mask → ∃ st < 2,
      workOf L g (((X.tr g).take k).countP (commitsTo (oFullBar L (ctaOf L g) st))) < totOf L
  /-- A commit to an S-full object is of score tile `n` (its earlier commits there) of item
  `n / kvBlocks`, which passed the loop test. -/
  sfull_commit : ∀ {g k pc st : Nat} {sp : TcCommit.Spec}, g < L.threads → st < 2 →
    X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩ → sp.mbar = sFullBar L (ctaOf L g) st →
      workOf L g (((X.tr g).take k).countP (commitsTo sp.mbar) / kvBlocks P) < totOf L
  /-- A commit to an O-full object is of the item of its earlier commits there, which passed the
  loop test. -/
  ofull_commit : ∀ {g k pc st : Nat} {sp : TcCommit.Spec}, g < L.threads → st < 2 →
    X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩ → sp.mbar = oFullBar L (ctaOf L g) st →
      workOf L g (((X.tr g).take k).countP (commitsTo sp.mbar)) < totOf L
  /-- A commit notifies a ring empty barrier, an S-full or an O-full object. -/
  commit_target : ∀ {g k pc : Nat} {sp : TcCommit.Spec} {r : Fin 16} {m : Loc}, g < L.threads →
    X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩ → TcCommit.target sp r = some m →
      ∃ (b : FBar) (c : Nat), m = b.loc L c ∧ (b.isEmpty ∨ ∃ st, b = .sFull st ∨ b = .oFull st)
  /-- At its exit, an elected loader lane has polled its CTA's `qEmpty 1` once more than its
  `qEmpty 0` (the drain). -/
  loader_q : ∀ {g k pc : Nat}, g < L.threads → warpOf L g = 14 → LeadAt L X g k →
    X.get (g, k) = some ⟨pc, .exit⟩ →
      okPolls (FBar.loc L (ctaOf L g) (.qEmpty 1)) (X.tr g) =
        okPolls (FBar.loc L (ctaOf L g) (.qEmpty 0)) (X.tr g) + 1
  /-- A commit to `qEmpty 0` is at site `995`; the thread's commit to `qEmpty 1` with as many
  earlier commits there follows it with no commit between. -/
  q_next : ∀ {g j j' pc pc' : Nat} {sp sp' : TcCommit.Spec}, g < L.threads →
    X.get (g, j) = some ⟨pc, .tc (.commit sp)⟩ → sp.mbar = FBar.loc L (ctaOf L g) (.qEmpty 0) →
      pc = 995 ∧
      (X.get (g, j') = some ⟨pc', .tc (.commit sp')⟩ →
        sp'.mbar = FBar.loc L (ctaOf L g) (.qEmpty 1) →
        ((X.tr g).take j').countP (commitsTo sp'.mbar) =
          ((X.tr g).take j).countP (commitsTo sp.mbar) →
        j < j' ∧ ∀ k, j < k → k < j' → ∀ pck spk, X.get (g, k) ≠ some ⟨pck, .tc (.commit spk)⟩)

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the K steps of the MMAs

The MMA thread issues each score tile of a stage as one block of eight QK MMAs (asm blocks S0,
S1: `tcgen05.mma … fa_fwd_q_smem_desc_j, smem_desc_b_j, …, j ≠ 0`) and each PV tile as one block
of eight PV MMAs (`[tmem_a + 8 j]`, enable-input-D `p` at `j = 0` and `1` after). The K step of an
MMA is its number in its block, counted along the thread: `qkStep` counts the earlier MMAs of the
thread writing the stage's scores after as many commits to the stage's S-full object, `pvStep`
the earlier ones writing the stage's accumulator after as many polls of its P-ready object.

The fields are facts of the MMA thread, from its run invariant (`Mma.Counts`: one block per tile,
eight MMAs per block, no commit or P-ready poll of the stage inside a block) and the constants of
its MMA sites (`Mma.asmVals`):

* **QK steps** (`qk_step`): a QK MMA is step `j < 8` of its block; step 0 does not accumulate.
* **PV steps** (`pv_step`): a PV MMA is step `j < 8` of its block; it does not accumulate exactly
  at step 0 of the first tile of an item (`pPolls - 1 ≡ 0 mod n`, the trip predicate `t ≠ 0`).
* **PV blocks are whole** (`pv_next`): a PV MMA of step `j < 7` is followed, before any later PV
  MMA of the stage of a later tile, by a PV MMA of its tile.
* **P columns** (`pv_a`): PV step `j` of stage `st` reads its A operand from Tensor Memory at
  column `128 st + 64 + 8 j` (`[tmem_a + 8 j]`, `tmem_a` = 64 or 192). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- Event `k` of thread `g` is an MMA writing stage `st`'s scores. -/
@[expose] def QkAt (X : Execution) (g st k : Nat) : Prop :=
  IsMma X (g, k) ∧ ∃ cell, X.MmaCell (g, k) cell ∧ InS st cell

/-- Event `k` of thread `g` is an MMA writing stage `st`'s accumulator. -/
@[expose] def PvAt (X : Execution) (g st k : Nat) : Prop :=
  IsMma X (g, k) ∧ ∃ cell, X.MmaCell (g, k) cell ∧ InO st cell

open Classical in
/-- The K step of event `k` of thread `g` among stage `st`'s QK MMAs: the earlier ones after as
many commits to the stage's S-full object. -/
@[expose] def qkStep (L : Launch) (X : Execution) (g st k : Nat) : Nat :=
  ((Finset.range k).filter fun k' =>
    QkAt X g st k' ∧ sCommits L X g st k' = sCommits L X g st k).card

open Classical in
/-- The K step of event `k` of thread `g` among stage `st`'s PV MMAs: the earlier ones after as
many polls of the stage's P-ready object. -/
@[expose] def pvStep (L : Launch) (X : Execution) (g st k : Nat) : Nat :=
  ((Finset.range k).filter fun k' =>
    PvAt X g st k' ∧ pPolls L X g st k' = pPolls L X g st k).card

/-- The thread layer's facts for the K steps of the MMAs. -/
structure MmaStepFacts (P : Params) (L : Launch) (X : Execution) : Prop where
  /-- A QK MMA is one of the eight steps of its block; step 0 overwrites. -/
  qk_step : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat} {cell : Cell}
    {st : Nat}, st < 2 → X.MmaIssue i d s acc mask → X.MmaCell i cell → InS st cell →
      qkStep L X i.1 st i.2 < 8 ∧ (acc = false → qkStep L X i.1 st i.2 = 0)
  /-- A PV MMA is one of the eight steps of its block; it overwrites exactly at step 0 of the
  first tile of an item. -/
  pv_step : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat} {cell : Cell}
    {st : Nat}, st < 2 → X.MmaIssue i d s acc mask → X.MmaCell i cell → InO st cell →
      pvStep L X i.1 st i.2 < 8 ∧ (acc = false ↔
        pvStep L X i.1 st i.2 = 0 ∧ (pPolls L X i.1 st i.2 - 1) % kvBlocks P = 0)
  /-- A PV MMA of step `j < 7` is followed by a PV MMA of its tile before a later tile's. -/
  pv_next : ∀ {g st k k' : Nat}, st < 2 → PvAt X g st k → pvStep L X g st k < 7 → PvAt X g st k' →
    k < k' → pPolls L X g st k < pPolls L X g st k' →
      ∃ k'', k < k'' ∧ k'' < k' ∧ PvAt X g st k'' ∧ pPolls L X g st k'' = pPolls L X g st k
  /-- PV step `j` of stage `st` reads A from Tensor Memory column `128 st + 64 + 8 j`. -/
  pv_a : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat} {cell : Cell}
    {st : Nat}, st < 2 → X.MmaIssue i d s acc mask → X.MmaCell i cell → InO st cell →
      ∃ address, s.aTmem = some address ∧
        address % 2 ^ 16 = 128 * st + 64 + 8 * pvStep L X i.1 st i.2

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the coverage of the Tensor Memory loads

A softmax load of score tile `u` and a correction load of credit `q` read cells that some MMA of
the tile wrote. Which cells an MMA writes is arithmetic on its descriptor and accumulator address
(`Protocol/Cover.lean`: an MMA of the kernel writes all 128 lanes of both CTAs of its pair, over
the 128 columns of the region it writes). What the thread layer adds is that the MMAs were
issued, up to the last K step of their block (step 7: `qkStep`, `pvStep`): with `n = kvTiles`
tiles per item, the MMA thread of a pair issues, per stage `st`,

* the QK block of score tile `u` (`u` commits to the stage's S-full object before it) before the
  commit of tile `u` to that object (`qk_sfull`);
* the PV block of tile `u - 1` (`u` successful polls of the stage's P-ready object before it)
  before the S-full commit of tile `u ≥ 1` (`pv_sfull`): the PV block of a tile comes before the
  QK block of the next tile of the stage, which precedes its commit;
* the PV block of every tile `v - 1` with `v ≤ n (I + 1)` before the commit of item `I` to the
  stage's O-full object (`pv_ofull`): that commit follows the item's last PV block.

The fields are event-level facts of the MMA thread from its run invariant (`Mma.Counts`: the
asm blocks of the S and PV MMAs and the commits between them, per item and trip) and the
accumulator addresses of the MMA sites. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The thread layer's facts for the coverage of the Tensor Memory loads. -/
structure CoverFacts (L : Launch) (X : Execution) : Prop where
  /-- A commit to stage `st`'s S-full object of its CTA follows step 7 of an MMA block of its
  thread writing the stage's scores, after as many commits to the object. -/
  qk_sfull : ∀ {y : EvId} {s : TcCommit.Spec} {st : Nat}, X.Commit y s → st < 2 →
    s.mbar = sFullBar L (ctaOf L y.1) st →
    ∃ k < y.2, QkAt X y.1 st k ∧ sCommits L X y.1 st k = sCommits L X y.1 st y.2 ∧
      qkStep L X y.1 st k = 7
  /-- A commit to stage `st`'s S-full object of its CTA with `u ≥ 1` commits to it before follows
  step 7 of an MMA block of its thread writing the stage's accumulator, after `u` successful polls
  of the stage's P-ready object. -/
  pv_sfull : ∀ {y : EvId} {s : TcCommit.Spec} {st : Nat}, X.Commit y s → st < 2 →
    s.mbar = sFullBar L (ctaOf L y.1) st → 1 ≤ sCommits L X y.1 st y.2 →
    ∃ k < y.2, PvAt X y.1 st k ∧ pPolls L X y.1 st k = sCommits L X y.1 st y.2 ∧
      pvStep L X y.1 st k = 7
  /-- A commit to stage `st`'s O-full object of its CTA with `I` commits to it before follows, for
  every `1 ≤ v ≤ n (I + 1)`, step 7 of an MMA block of its thread writing the stage's
  accumulator, after `v` successful polls of the stage's P-ready object. -/
  pv_ofull : ∀ {y : EvId} {s : TcCommit.Spec} {st v : Nat}, X.Commit y s → st < 2 →
    s.mbar = oFullBar L (ctaOf L y.1) st → 1 ≤ v →
    v ≤ kvTiles L * (oFullCommits L X y.1 st y.2 + 1) →
    ∃ k < y.2, PvAt X y.1 st k ∧ pPolls L X y.1 st k = v ∧ pvStep L X y.1 st k = 7

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the values of the reads

The protocols of `Protocol/Floats*` show that every read a role machine follows only on a
single-precision float, or on a broadcast of its own value, returns such a value. They need these
facts of the role machines:

* **Tensor Memory.** Every MMA is `kind::f16` with f16 inputs and an f32 accumulator (`mma_kind`,
  the instruction descriptors `Mma.qkIdesc`, `Mma.pvIdesc`); the loads read MMA results only.
* **Statistics words.** Every `ld.shared` of a correction thread is its load of a statistics word
  (`corr_rd`, the sites `ldA`, `ldL`). A softmax thread's store of its statistics word writes the
  bytes of a 4-byte value that reads as a single-precision float (`soft_store_f32`, `F32Word`: a
  float payload, or the bits `0f3F800000` of the factor `1`), it stores the word once per
  generation of its statistics barrier (`soft_store_one`), and every event of the thread on its
  statistics barrier (a `bar.arrive`) but the first of an item follows such a store of the same
  generation (`soft_arrive_store`).
* **Shuffles.** Every shuffle is a full-warp `shfl.sync.idx` from lane 0 (`shfl_form`, `b = 0`,
  `c = 31`); the source values of the `n`-th shuffles of two lanes of a warp are equal
  (`shfl_uniform`: each lane runs the same sites with warp-uniform source registers); and lane 0
  of a warp does not exit before its `n`-th shuffle when another lane of the warp makes one
  (`shfl_live`: the lanes of a warp run the same sites to their exit).

`shfl_uniform` and `shfl_live` speak of two lanes of one warp; the role machines prove them from
the lane-independence of each role's control flow and source registers. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The thread layer's facts for the values of the reads. -/
structure FloatFacts (L : Launch) (X : Execution) : Prop where
  /-- Every MMA is `kind::f16` with f16 inputs and an f32 accumulator. -/
  mma_kind : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat},
    X.MmaIssue i d s acc mask → s.descriptor.kind = .f16 .f16 .f32
  /-- Every `ld.shared` of a correction thread loads its row's statistics word of a stage. -/
  corr_rd : ∀ {g i pc : Nat} {a : Acc} {bs : List (Option Byte)}, g < L.threads →
    8 ≤ warpOf L g → warpOf L g < 12 → X.get (g, i) = some ⟨pc, .rd a bs⟩ →
      ∃ st < 2, CorrLoad L X g i a false st
  /-- A softmax thread's store of its statistics word writes the bytes of a 4-byte value that
  reads as a single-precision float, once the thread's earlier Tensor Memory loads returned
  single-precision floats. -/
  soft_store_f32 : ∀ {g i pc : Nat} {a : Acc} {ws : List Byte}, g < L.threads →
    warpOf L g < 8 → X.get (g, i) = some ⟨pc, .wr a ws⟩ → SoftStore L X g i a true →
    (∀ k < i, ∀ pc a' (vals' : List Value),
      X.get (g, k) = some ⟨pc, .tc (.ld a' vals' .s32x32b)⟩ → F32s vals') →
      ∃ x, F32Word ws x
  /-- A softmax thread stores its statistics word once per generation of its statistics
  barrier. -/
  soft_store_one : ∀ {g i i' pc pc' : Nat} {a a' : Acc} {ws ws' : List Byte}, g < L.threads →
    warpOf L g < 8 → X.get (g, i) = some ⟨pc, .wr a ws⟩ → X.get (g, i') = some ⟨pc', .wr a' ws'⟩ →
    SoftStore L X g i a true → SoftStore L X g i' a' true →
    barOrd X g i (warpOf L g + 3) = barOrd X g i' (warpOf L g + 3) → i = i'
  /-- An event of a softmax thread on a statistics barrier of ordinal `(n + 1) j + t + 1` with
  `t < n` (every generation but an item's first) follows its store of its statistics word of the
  same generation. -/
  soft_arrive_store : ∀ {g y pc id : Nat} {cnt : Option Nat} {md : BarMode}, g < L.threads →
    warpOf L g < 8 → X.get (g, y) = some ⟨pc, .bar id cnt md⟩ → id ≠ 2 →
    (∃ j t, t < kvTiles L ∧ barOrd X g y id = (kvTiles L + 1) * j + t + 1) →
      ∃ i < y, ∃ pc' a ws, X.get (g, i) = some ⟨pc', .wr a ws⟩ ∧ SoftStore L X g i a true ∧
        barOrd X g i id = barOrd X g y id
  /-- Every shuffle is a full-warp `shfl.sync.idx` from lane 0. -/
  shfl_form : ∀ {g i pc b c : Nat} {md : ShflMode} {a recv : Value} {ok : Bool}, g < L.threads →
    X.get (g, i) = some ⟨pc, .shfl md a b c recv ok⟩ → md = .idx ∧ b = 0 ∧ c = 31
  /-- The `n`-th shuffles of two lanes of a warp have the same source value. -/
  shfl_uniform : ∀ {g h i j n pc pc' b b' c c' : Nat} {md md' : ShflMode}
    {a a' r r' : Value} {o o' : Bool}, SameWarp L g h → X.ShflK (g, i) n → X.ShflK (h, j) n →
    X.get (g, i) = some ⟨pc, .shfl md a b c r o⟩ →
    X.get (h, j) = some ⟨pc', .shfl md' a' b' c' r' o'⟩ → a = a'
  /-- Lane 0 of a warp does not exit before its `n`-th shuffle when a lane of the warp makes
  one. -/
  shfl_live : ∀ {g i n : Nat}, g < L.threads → X.ShflK (g, i) n →
    ¬ ShflExited X (g - laneOf L g) n

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the values the softmax and correction compute

With `n = kvBlocks P` key blocks, a softmax thread's score tile `u` (its loads with `u + 1`
successful S-full polls, `sPolls`) is visit `u % n` of its item `u / n`, and a correction thread's
credit `q` (`pArr = q`) lies between the PV MMAs of tiles `q - 1` and `q`: credit `n j + t + 1`
is the rescale of loop trip `t < n - 1` of item `j`, credit `n (j + 1)` its final pass. The
statistics word of a row carries generation `G` of the row's statistics barrier: the softmax
stores generation `(n + 1) j + 1 + t` (the rescale factor of trip `t`) and `(n + 1) j + n` (the
row sum) before its arrival number `G` (`barOrd = G`), and the correction loads it after its
`bar.sync` number `G` (`barOrd = G + 1`, `StatRead`).

The fields state each thread's computation on the values it read, as the role machines'
value tables give them (`Softmax.p0`, `p1`, `alpha`, `lsum0`, `lsum1`; `Correction.rs`, `fw`):

* **softmax** (`SoftValues`): for any scores `S u k` its loads of tile `u` returned
  (`SoftLoads`), there is a reference exponent `c u` and a row sum `l u` per tile such that the
  probabilities it stores are `2 ^ (scale · S u k - c u)` as half-precision values
  (`SoftPStores`, two keys per word, the lower key in the lower half), the row sum is the sum
  of a first tile's probabilities and, in a loop tile, the previous row sum times the rescale
  factor `2 ^ (c (u - 1) - c u)` plus the tile's probabilities, the reference does not decrease
  in a loop tile (the lazy rescale, `Numeric.lazy_rescale`), and the statistics word reads as the
  rescale factor of each loop trip and the row sum of the item's last tile;
* **correction** (`CorrValues`): a rescale store of a cell holds the product of the value its
  load of the cell in the same credit returned and the factor its statistics load of the trip
  read (`rescale`); a trip whose factor is below one rescales every column of the row (`trip`:
  the warp's ballot is then nonzero); and a staging write of the final pass of item `j` holds the
  half-precision product of the final load's value and `1 / l'`, for the row sum `l` its
  statistics load read (`l' = l` unless `l = 0`), at the row of the thread (`final`).

Each computed value is an exact real (assumptions `fa4-fwd-ideal-arith`, `fa4-fwd-approx-exp2-rcp`
and `fa4-fwd-sw-exp2`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The softmax thread `h` of stage `st` and of the row of thread `g`, in `g`'s CTA. -/
@[expose] def SoftPartner (L : Launch) (g st h : Nat) : Prop :=
  h < L.threads ∧ warpOf L h < 8 ∧ warpOf L h / 4 = st ∧ ctaOf L h = ctaOf L g ∧
    rowOf L h = rowOf L g

/-- The key of register `p` of a probability store to address `a` by softmax thread `h`: its
word holds keys `2 c` and `2 c + 1` of column `c` of the stage's probabilities. -/
@[expose] def pKey (L : Launch) (h a p : Nat) : Nat :=
  2 * ((tcDataCell32 L h a p).column - (128 * (warpOf L h / 4) + 64))

/-- Softmax thread `h`'s loads of tile `u` returned the scores `S u k` of their columns `k`. -/
@[expose] def SoftLoads (L : Launch) (X : Execution) (h : Nat) (S : Nat → Nat → ℝ) : Prop :=
  ∀ {i a p u : Nat} {vals : List Value}, X.TLd (h, i) a vals .s32x32b →
    sPolls L X h (warpOf L h / 4) i = u + 1 → p < vals.length →
      vals[p]? = some (.float .f32 (S u ((tcDataCell32 L h a p).column - 128 * (warpOf L h / 4))))

/-- Softmax thread `h`'s stores of tile `u` write the probabilities `pv u k` as half-precision
values, two keys per word. -/
@[expose] def SoftPStores (L : Launch) (X : Execution) (h : Nat) (pv : Nat → Nat → ℝ) : Prop :=
  ∀ {i a p u : Nat} {vals : List Value}, X.TSt (h, i) a vals .s32x32b →
    sPolls L X h (warpOf L h / 4) i = u + 1 → p < vals.length →
      vals[p]? = some (.pair (.float .f16 (pv u (pKey L h a p)))
        (.float .f16 (pv u (pKey L h a p + 1))))

/-- **The softmax values** of thread `h` for the scores `S` of its loads: per tile `u`, the
reference exponent `c u` and the row sum `l u`. -/
structure SoftValues (P : Params) (L : Launch) (X : Execution) (h : Nat) (S : Nat → Nat → ℝ)
    (c l : Nat → ℝ) : Prop where
  /-- The stored probabilities are `2 ^ (scale · S u k - c u)`. -/
  pStore : SoftPStores L X h fun u k => (2 : ℝ) ^ (P.scale * S u k - c u)
  /-- The row sum of the first tile of an item. -/
  sumFirst : ∀ u, u % kvBlocks P = 0 →
    l u = ∑ k ∈ Finset.range 128, (2 : ℝ) ^ (P.scale * S u k - c u)
  /-- The reference does not decrease in a loop tile. -/
  refStep : ∀ u, u % kvBlocks P ≠ 0 → c (u - 1) ≤ c u
  /-- The row sum of a loop tile. -/
  sumStep : ∀ u, u % kvBlocks P ≠ 0 →
    l u = l (u - 1) * 2 ^ (c (u - 1) - c u) +
      ∑ k ∈ Finset.range 128, (2 : ℝ) ^ (P.scale * S u k - c u)
  /-- The statistics word of generation `(n + 1) j + 1 + t` reads as the rescale factor of loop
  trip `t` of item `j`. -/
  alphaStore : ∀ {i pc j t : Nat} {a : Acc} {ws : List Byte},
    X.get (h, i) = some ⟨pc, .wr a ws⟩ → SoftStore L X h i a true → t + 1 < kvBlocks P →
    barOrd X h i (warpOf L h + 3) = (kvBlocks P + 1) * j + 1 + t →
      F32Word ws ((2 : ℝ) ^ (c (kvBlocks P * j + t) - c (kvBlocks P * j + t + 1)))
  /-- The statistics word of generation `(n + 1) j + n` reads as the row sum of item `j`'s last
  tile. -/
  sumStore : ∀ {i pc j : Nat} {a : Acc} {ws : List Byte},
    X.get (h, i) = some ⟨pc, .wr a ws⟩ → SoftStore L X h i a true →
    barOrd X h i (warpOf L h + 3) = (kvBlocks P + 1) * j + kvBlocks P →
      F32Word ws (l (kvBlocks P * j + kvBlocks P - 1))

/-- Correction thread `g`'s load `r` of its statistics word of stage `st` after its `bar.sync`
number `G` on the stage's statistics barrier, returning `bs`. -/
@[expose]
def StatRead (L : Launch) (X : Execution) (g st G r : Nat) (bs : List (Option Byte)) : Prop :=
  ∃ pc a, X.get (g, r) = some ⟨pc, .rd a bs⟩ ∧ CorrLoad L X g r a false st ∧
    barOrd X g r (warpOf L g - 5 + 4 * st) = G + 1

/-- Correction thread `g` stored `y` in credit `u` at column `d` of its row of stage `st`'s
accumulator. -/
@[expose] def CorrStored (L : Launch) (X : Execution) (g st u d : Nat) (y : ℝ) : Prop :=
  ∃ i a p, ∃ vals : List Value, X.TSt (g, i) a vals .s32x32b ∧ pArr L X g st i = u ∧
    p < vals.length ∧
    (tcDataCell32 L g a p).column = 256 + 128 * st + d ∧ vals[p]? = some (.float .f32 y)

/-- **The correction values** of thread `g`. -/
structure CorrValues (P : Params) (L : Launch) (X : Execution) (g : Nat) : Prop where
  /-- A rescale store of credit `q` holds, at each cell, the product of the value the load of
  the cell in credit `q` returned and the factor the statistics load of the trip read. -/
  rescale : ∀ {i a p st q : Nat} {vals : List Value}, X.TSt (g, i) a vals .s32x32b → st < 2 →
    pArr L X g st i = q → p < vals.length → InO st (tcDataCell32 L g a p) →
      ∃ i' a' p' r, ∃ vals' : List Value, ∃ bs : List (Option Byte), i' < i ∧
        X.TLd (g, i') a' vals' .s32x32b ∧ pArr L X g st i' = q ∧ p' < vals'.length ∧
        tcDataCell32 L g a' p' = tcDataCell32 L g a p ∧ r < i ∧
        StatRead L X g st ((kvBlocks P + 1) * ((q - 1) / kvBlocks P) + 1 +
          (q - 1) % kvBlocks P) r bs ∧
        (F32s vals' → ∀ o α : ℝ, vals'[p']? = some (.float .f32 o) →
          F32Read bs α → vals[p]? = some (.float .f32 (o * α)))
  /-- Past loop trip `t` of item `j` (its credit arrival), the thread read the trip's factor;
  when it is below one, the thread rescaled every column of its row. -/
  trip : ∀ {st j t e : Nat}, st < 2 → t + 1 < kvBlocks P →
    kvBlocks P * j + t + 2 ≤ pArr L X g st e →
      ∃ r, ∃ bs : List (Option Byte), r < e ∧
        StatRead L X g st ((kvBlocks P + 1) * j + 1 + t) r bs ∧
        ∀ α : ℝ, F32Read bs α → α < 1 →
          (∀ k < e, ∀ pc a' (vals' : List Value),
            X.get (g, k) = some ⟨pc, .tc (.ld a' vals' .s32x32b)⟩ → F32s vals') →
          (∀ k < e, ∀ pc (ac : Acc) (bs' : List (Option Byte)),
            X.get (g, k) = some ⟨pc, .rd ac bs'⟩ → ∃ x, F32Read bs' x) →
          ∀ d < 128, ∃ y, CorrStored L X g st (kvBlocks P * j + t + 1) d y
  /-- A write of the staging byte of slot `(x, y, k)` of half `hh` of stage `st` is at the
  thread's row, after the final load of the slot's column in the final credit of the item
  (numbered by the staged arrivals) and the load of the row sum; it writes byte `k` of the
  half-precision product of the loaded value and `1 / l'`. -/
  final : ∀ {n st hh x y k : Nat} {dst : Acc} {bs : List Byte}, X.Writes (g, n) dst bs →
    st < 2 → hh < 2 → x < 64 → y < 128 → k < 2 → dst.Covers (stageLoc L (ctaOf L g) st hh x y k) →
      y = rowOf L g ∧ ∃ i a p r, ∃ vals : List Value, ∃ bl : List (Option Byte), i < n ∧
        X.TLd (g, i) a vals .s32x32b ∧
        pArr L X g st i =
          kvBlocks P * (arrivals (stagedBar L (ctaOf L g) st) ((X.tr g).take n) + 1) ∧
        p < vals.length ∧ (tcDataCell32 L g a p).column = 256 + 128 * st + (64 * hh + x) ∧
        StatRead L X g st ((kvBlocks P + 1) * arrivals (stagedBar L (ctaOf L g) st)
          ((X.tr g).take n) + kvBlocks P) r bl ∧
        (F32s vals → ∀ o l : ℝ, vals[p]? = some (.float .f32 o) → F32Read bl l →
          wbyte dst bs (stageLoc L (ctaOf L g) st hh x y k) =
            some ((Value.float .f16 (o * (1 / if l = 0 then 1 else l))).byteAt k))

/-- The thread layer's facts for the values the softmax and correction compute. -/
structure ValueFacts (P : Params) (L : Launch) (X : Execution) : Prop where
  /-- Every softmax thread computes on the scores it loaded. -/
  soft : ∀ {h : Nat} {S : Nat → Nat → ℝ}, h < L.threads → warpOf L h < 8 → SoftLoads L X h S →
    ∃ c l, SoftValues P L X h S c l
  /-- Every correction thread computes on the values it loaded. -/
  corr : ∀ {g : Nat}, g < L.threads → 8 ≤ warpOf L g → warpOf L g < 12 → CorrValues P L X g

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the MMAs' shared-memory descriptors

The MMA warp builds every shared-memory descriptor from a low word and the fixed high word
`0x40004040` (`Mma.desc`, `Mma.descHi`): version 1, stride 1024 bytes (eight 128-byte rows),
base offset 0, 128-byte swizzle. The low words are those of the value table (`Mma.qVals`,
`Mma.asmVals`):

* **QK MMA `j` of a block** (`j < 8`, A in shared memory, K-major A and B, `Mma.qkIdesc`): A is
  `fa_fwd_q_smem_desc_j`, Q stage `st` at `Mma.qLo` plus `2 j` (`j < 4`) or `1024 + 2 (j - 4)`:
  box `j / 4` of the stage, head-dimension columns `16 (j % 4)` on (`qStepStart`); B is
  `smem_desc_b_j`, an even KV slot `sl` at `Mma.kLo` plus `2 j` or `512 + 2 (j - 4)`
  (`kStepStart`). Both low words carry the leading-offset field 1 (16 bytes, which the swizzled
  K-major layout ignores): `kMajorDesc`.
* **PV MMA `j` of a block** (A in Tensor Memory, MN-major B, `Mma.pvIdesc`): B is an odd KV slot
  `sl` at `Mma.vLo` plus `128 j`: key rows `16 j` on of the slot's V box (`vStepStart`), leading
  offset 0: `mnMajorDesc`.

These are facts of single threads (the MMA sites' registers, from the MMA warp's run invariant
and value table, `Mma.qk_isMma`, `Mma.pv_isMma`); which stage and slot an MMA names, and which
use of it, is the rings' business (`Rings.read_source`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The MMA warp's K-major shared descriptor (Q, K) starting at `start`. -/
@[expose]
def kMajorDesc (start : Nat) : TcShared.Descriptor := ⟨start, 16, 1024, 0, false, false, .b128⟩

/-- The MMA warp's MN-major shared descriptor (V) starting at `start`. -/
@[expose]
def mnMajorDesc (start : Nat) : TcShared.Descriptor := ⟨start, 0, 1024, 0, false, false, .b128⟩

/-- The start of K step `j` of Q stage `st`: box `j / 4`, head-dimension columns `16 (j % 4)`
on. -/
@[expose] def qStepStart (L : Launch) (st : Fin 2) (j : Nat) : Nat :=
  L.sharedBase + (FBar.qFull st).regionOff + 16384 * (j / 4) + 32 * (j % 4)

/-- The start of K step `j` of the K block in KV slot `sl`: box `j / 4`, head-dimension columns
`16 (j % 4)` on. -/
@[expose] def kStepStart (L : Launch) (sl : Fin 6) (j : Nat) : Nat :=
  L.sharedBase + (FBar.kvFull sl).regionOff + 8192 * (j / 4) + 32 * (j % 4)

/-- The start of K step `j` of the V block in KV slot `sl`: key rows `16 j` on. -/
@[expose] def vStepStart (L : Launch) (sl : Fin 6) (j : Nat) : Nat :=
  L.sharedBase + (FBar.kvFull sl).regionOff + 2048 * j

/-- The thread layer's facts of the MMAs' shared-memory descriptors. -/
structure MmaSmemFacts (L : Launch) (X : Execution) : Prop where
  /-- A QK MMA (A in shared memory) is K step `j` of a Q stage and of the K block of an even KV
  slot. -/
  qk : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat},
    X.MmaIssue i d s acc mask → s.aTmem = none →
      ∃ (st : Fin 2) (sl : Fin 6) (j : Fin 8), sl.val % 2 = 0 ∧
        s.a = kMajorDesc (qStepStart L st j) ∧ s.b = kMajorDesc (kStepStart L sl j)
  /-- A PV MMA (A in Tensor Memory) is K step `j` of the V block of an odd KV slot. -/
  pv : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat},
    X.MmaIssue i d s acc mask → s.aTmem.isSome = true →
      ∃ (sl : Fin 6) (j : Fin 8), sl.val % 2 = 1 ∧ s.b = mnMajorDesc (vStepStart L sl j)

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the ring uses the MMAs read

The MMA thread runs, for every score tile `u` (global over its items; `u / n` is the item and
`u % n` the visit, `n = kvBlocks P`), the eight QK MMAs of each stage `st` on Q stage `st` and
the K block of KV ring use `2 u`, and the eight PV MMAs of each stage on the V block of KV ring
use `2 u + 1` (the loader's order: per item the visits `n - 1, …, 0`, K before V). KV ring use
`w` is held in slot `w % 6`; the MMA thread commits once to a slot's empty barrier per use, after
the use's MMAs, and once to Q stage `st`'s empty barrier per item, after the item's QK MMAs of
the stage. So before an MMA its commits to the empty barrier of the slot it reads count the
earlier uses of the slot (`ringCommits`).

The fields are facts of the MMA thread, from its run invariant (`Mma.Counts`: the tile and use
counters, one block of eight MMAs per tile and stage, the commits of the ring uses) and the
constants of its MMA sites (`Mma.qVals`, `Mma.asmVals`):

* **QK uses** (`qk`): QK MMA `j = qkStep` of stage `st` and score tile `u = sCommits` reads
  K step `j` of Q stage `st` and of the K block of an even KV slot `sl` (the descriptors of
  `MmaSmemFacts.qk` at that step); before it the thread committed `u / n` times to the Q stage's
  empty barrier and `c` times to the slot's, with `6 c + sl = 2 u`.
* **PV uses** (`pv`): PV MMA `j = pvStep` of stage `st` and tile `u` (`pPolls = u + 1`) reads K
  step `j` of the V block of an odd KV slot `sl` (the descriptor of `MmaSmemFacts.pv` at that
  step); before it the thread committed `c` times to the slot's empty barrier, with
  `6 c + sl = 2 u + 1`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- Commits of thread `g` to ring barrier `b` of its CTA before its event `k`. -/
@[expose] def ringCommits (L : Launch) (X : Execution) (g : Nat) (b : FBar) (k : Nat) : Nat :=
  ((X.tr g).take k).countP (commitsTo (b.loc L (ctaOf L g)))

/-- The thread layer's facts for the ring uses and K steps the MMAs read. -/
structure MmaUseFacts (P : Params) (L : Launch) (X : Execution) : Prop where
  /-- QK MMA `qkStep` of stage `st` and score tile `u = sCommits` reads that K step of Q stage
  `st` and of an even KV slot `sl`, after `u / n` commits to the Q stage's empty barrier and
  `c` commits to the slot's, `6 c + sl = 2 u`. -/
  qk : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat} {cell : Cell}
    {st : Nat} (hst : st < 2), X.MmaIssue i d s acc mask → X.MmaCell i cell → InS st cell →
      ∃ sl : Fin 6, sl.val % 2 = 0 ∧
        s.a = kMajorDesc (qStepStart L ⟨st, hst⟩ (qkStep L X i.1 st i.2)) ∧
        s.b = kMajorDesc (kStepStart L sl (qkStep L X i.1 st i.2)) ∧
        ringCommits L X i.1 (.qEmpty ⟨st, hst⟩) i.2 = sCommits L X i.1 st i.2 / kvBlocks P ∧
        6 * ringCommits L X i.1 (.kvEmpty sl) i.2 + sl.val = 2 * sCommits L X i.1 st i.2
  /-- PV MMA `pvStep` of stage `st` and tile `u` (`pPolls = u + 1`) reads that K step of an odd
  KV slot `sl`, after `c` commits to the slot's empty barrier, `6 c + sl = 2 u + 1`. -/
  pv : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat} {cell : Cell}
    {st : Nat}, st < 2 → X.MmaIssue i d s acc mask → X.MmaCell i cell → InO st cell →
      ∃ sl : Fin 6, sl.val % 2 = 1 ∧
        s.b = mnMajorDesc (vStepStart L sl (pvStep L X i.1 st i.2)) ∧
        6 * ringCommits L X i.1 (.kvEmpty sl) i.2 + sl.val =
          2 * (pPolls L X i.1 st i.2 - 1) + 1

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the MMAs' operands and accumulators

The sources of the MMAs' operands and accumulators (`TcMmaSources*`) need these facts of single
threads, beside the score, accumulator and second P-ready facts:

* **MMA issue** (`mma_desc`): every MMA has the eight zero lane masks; a QK MMA (A in shared
  memory) has the QK instruction descriptor and a PV MMA (A in Tensor Memory) the PV one
  (`Mma.qkIdesc`, `Mma.pvIdesc` decoded for `cta_group::2`, `kind::f16`), the constants of the
  MMA sites' templates (`Mma.qk_isMma`, `Mma.pv_isMma`).
* **Accumulation** (`qk_acc`, `pv_acc`): the enable-input-D operand is false on the first QK MMA of
  every score tile and on the first PV MMA of every item. So an accumulating QK MMA follows a QK MMA
  of the same tile writing the same cells (no S-full commit between them), and an accumulating PV
  MMA follows a PV MMA of its tile or of the tile before writing the same cells.
* **Stored values** (`soft_f16`, `corr_f32`): a softmax store writes packed pairs of FP16 values
  (`cvt.rn.f16x2.f32`, read as exact by the kernel's assumption `fa4-fwd-ideal-arith`); a correction
  store writes single-precision floats (the rescaled accumulator) when the thread's earlier loads
  and statistics reads were finite.
* **P is stored before it is published** (`soft_low`, `soft_high`): a softmax thread's arrival of
  tile `u` on its stage's P-ready object comes after its stores of tile `u` of every column of its
  row of `P` below `112`; its warp barrier of tile `u` (the `u`-th, `warpBars = u`) comes after
  its stores of tile `u` of the columns `112 …`.

The facts are from the run invariants of the MMA warp (`Mma.Counts`: the enable operands of the
MMA blocks) and of the softmax and correction (`Softmax.Counts`, `Correction.Counts`: the stored
registers and the stores of a tile), and the constants of the MMA sites. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The thread layer's facts for the MMAs' operands and accumulators. -/
structure TcMmaThreadFacts (L : Launch) (X : Execution) : Prop where
  /-- An MMA's lane masks are zero; its descriptor is the QK one when A is in shared memory and
  the PV one when A is in Tensor Memory. -/
  mma_desc : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat},
    X.MmaIssue i d s acc mask → mask = List.replicate 8 0 ∧
      (s.aTmem = none → decode .two false .f16 Mma.qkIdesc = some s.descriptor) ∧
      (s.aTmem.isSome = true → decode .two false .f16 Mma.pvIdesc = some s.descriptor)
  /-- No MMA reuses a collector buffer (the kernel's MMAs name no `.collector` qualifier). -/
  mma_collector : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat},
    X.MmaIssue i d s acc mask → s.collector.a.reuses = false ∧ s.collector.b.reuses = false
  /-- An accumulating MMA writing a cell of stage `st`'s scores follows an MMA of its thread
  writing the cell after as many commits to the stage's S-full object. -/
  qk_acc : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {mask : List Nat} {cell : Cell} {st : Nat},
    X.MmaIssue i d s true mask → X.MmaCell i cell → InS st cell →
      ∃ k < i.2, X.MmaCell (i.1, k) cell ∧ sCommits L X i.1 st k = sCommits L X i.1 st i.2
  /-- An accumulating MMA writing a cell of stage `st`'s accumulator follows an MMA of its thread
  writing the cell with at most one poll of the stage's P-ready object fewer before it. -/
  pv_acc : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {mask : List Nat} {cell : Cell} {st : Nat},
    X.MmaIssue i d s true mask → X.MmaCell i cell → InO st cell →
      ∃ k < i.2, X.MmaCell (i.1, k) cell ∧ pPolls L X i.1 st i.2 ≤ pPolls L X i.1 st k + 1
  /-- A softmax store writes packed pairs of FP16 values, once the thread's earlier Tensor Memory
  loads returned single-precision floats (the stored values are computed from them). -/
  soft_f16 : ∀ {h i a : Nat} {vals : List Value}, h < L.threads → warpOf L h < 8 →
    X.TSt (h, i) a vals .s32x32b →
    (∀ k < i, ∀ pc a' (vals' : List Value),
      X.get (h, k) = some ⟨pc, .tc (.ld a' vals' .s32x32b)⟩ → F32s vals') →
    ∀ v ∈ vals, ∃ x y : ℝ, v = .pair (.float .f16 x) (.float .f16 y)
  /-- A correction store writes single-precision floats, once the thread's earlier Tensor Memory
  loads returned single-precision floats and its earlier reads read finite statistics words (its
  stored values are computed from them). -/
  corr_f32 : ∀ {h i a : Nat} {vals : List Value}, h < L.threads → 8 ≤ warpOf L h →
    warpOf L h < 12 → X.TSt (h, i) a vals .s32x32b →
    (∀ k < i, ∀ pc a' (vals' : List Value),
      X.get (h, k) = some ⟨pc, .tc (.ld a' vals' .s32x32b)⟩ → F32s vals') →
    (∀ k < i, ∀ pc (ac : Acc) (bs : List (Option Byte)),
      X.get (h, k) = some ⟨pc, .rd ac bs⟩ → ∃ x, F32Read bs x) → F32s vals
  /-- A softmax arrival on its stage's P-ready object of tile `u` comes after the thread's stores
  of tile `u` of every cell of its row of `P` below column `112`. -/
  soft_low : ∀ {h e pc tx cnt col : Nat} {rel : Bool} {sc : MbarScope}, h < L.threads →
    warpOf L h < 8 →
    X.get (h, e) = some ⟨pc,
      .arrive (pReadyBar L (leadCta (ctaOf L h)) (warpOf L h / 4)) tx cnt rel sc⟩ →
    InP (warpOf L h / 4) (tcDataCell32 L h 0 col) →
    ¬ InPHigh (warpOf L h / 4) (tcDataCell32 L h 0 col) →
    ∃ k a j, ∃ vals : List Value, k < e ∧ X.TSt (h, k) a vals .s32x32b ∧ j < vals.length ∧
      tcDataCell32 L h a j = tcDataCell32 L h 0 col ∧
      sPolls L X h (warpOf L h / 4) k = pArr L X h (warpOf L h / 4) e + 1
  /-- A softmax thread's warp barrier of tile `u` (the `u`-th) comes after its stores of tile `u`
  of every cell of its row of `P` from column `112`. -/
  soft_high : ∀ {h b m inst col : Nat}, h < L.threads → warpOf L h < 8 → X.WarpBar (h, b) m inst →
    InP (warpOf L h / 4) (tcDataCell32 L h 0 col) →
    InPHigh (warpOf L h / 4) (tcDataCell32 L h 0 col) →
    ∃ k a j, ∃ vals : List Value, k < b ∧ X.TSt (h, k) a vals .s32x32b ∧ j < vals.length ∧
      tcDataCell32 L h a j = tcDataCell32 L h 0 col ∧
      sPolls L X h (warpOf L h / 4) k = warpBars X h b + 1

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the asynchronous obligations of progress

The progress layer shows that an issued tensor load, tensor store or MMA of a maximal execution
has completed. Each completion is a step the model allows once the operation's inputs are fixed:
a load's global bytes, a store's staging bytes, an MMA's operands. The protocols fix them from
the thread layer's exports (`AsyncInputs`): the existing interface structures, and the facts of
single threads that no structure holds yet (`ProgressAsyncFacts`):

* **Issue checks.** A tensor load is routed from its CTA and reads a map with a valid descriptor
  (`copy_route`); a tensor store's specification is valid (`store_valid`). The instructions issue
  only then (`Flow.fires_cpTensor_route`, `Flow.fires_cpTensorStore_form`).
* **Writes.** A thread's write carries as many bytes as its footprint (`write_length`) and does
  not release (`no_release`).
* **MMA operands in shared memory.** An MMA's read of a shared byte reads a Q or KV ring region
  (`mma_reads`, the region premise of the output staging). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The thread layer's facts for the asynchronous obligations that no other structure holds. -/
structure ProgressAsyncFacts (L : Launch) (X : Execution) : Prop where
  /-- A tensor load is routed from its CTA, through a map with a valid descriptor. -/
  copy_route : ∀ {i : EvId} {pc a : Nat} {s : TensorCopy.Spec},
    X.get i = some ⟨pc, .tensorIssue a s⟩ →
      TensorCopy.RoutingOk L (i.1 / L.block) s ∧ TensorDescriptor.Valid s.descriptor
  /-- A tensor store's specification is valid for its CTA. -/
  store_valid : ∀ {i : EvId} {pc a : Nat} {s : TensorStore.Spec},
    X.get i = some ⟨pc, .tensorStore a s⟩ → TensorStore.Valid (i.1 / L.block) s
  /-- A thread's write carries as many bytes as its footprint. -/
  write_length : ∀ {e : EvId} {pc : Nat} {a : Acc} {bs : List Byte},
    X.get e = some ⟨pc, .wr a bs⟩ → bs.length = a.size
  /-- No thread's write releases. -/
  no_release : ∀ {e : EvId} {pc : Nat} {a : Acc} {bs : List Byte},
    X.get e = some ⟨pc, .wr a bs⟩ → a.release = false
  /-- An MMA's read of a shared byte reads a Q or KV ring region. -/
  mma_reads : ∀ i isB idx l, AsyncCovers X i (.mmaRead isB idx) l → l.space = .shared →
    ∃ c b, FBar.isFull b ∧ InRegion L c b l

/-- The thread layer's exports the asynchronous obligations of progress use. -/
structure AsyncInputs (P : Params) (L : Launch) (X : Execution) : Prop where
  cluster : ClusterFacts L X
  init : InitFacts L X
  tmem : TmemFacts L X
  rings : RingFacts L X
  ringCopies : RingCopies P L X
  async : AsyncFacts P L X
  output : OutputFacts L X
  store : StoreFacts P L X
  writes : WriteFacts L X
  score : ScoreFacts L X
  tc : TcFacts L X
  tcmma : TcMmaThreadFacts L X
  progress : ProgressAsyncFacts L X

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The ring boxes and the shared bytes of an MMA operand element

The arithmetic of the input rings' boxes and of the MMA warp's shared-memory descriptors, below
the protocol layer so that the thread layer can use it. The copies of a ring slot are boxes of
64 FP16 columns by `copyBytes / 128` rows, box `j` at `Rings.boxBase b j`, `copyBytes` apart from
the region's start (`Rings.regionSize_eq`, `Rings.box_offset_lt'`). The instruction descriptors
decode to `SmemElements.qkDesc` and `SmemElements.pvDesc`; an element of a QK operand (K-major)
or of the B operand of a PV MMA (MN-major) is a byte of a 128-byte-swizzled box
(`qk_a_byteLoc`, `qk_b_byteLoc`, `pv_b_byteLoc`), the step starts are box bytes
(`qStepStart_eq`, `kStepStart_eq`, `vStepStart_eq`) and a box byte is in its ring region
(`box_inRegion`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.Proof TcMma TensorDescriptor PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Rings

variable {L : Launch}

/-- The shared address of box `j` of full barrier `b`'s region. -/
@[expose]
def boxBase (L : Launch) (b : FBar) (j : Nat) : Nat := L.sharedBase + b.regionOff + j * b.copyBytes

theorem copyBytes_cases {b : FBar} (hb : b.isFull) :
    b.copyBytes = 16384 ∨ b.copyBytes = 8192 := by
  cases b <;> simp only [FBar.isFull, Bool.false_eq_true] at hb
  · exact .inl rfl
  · simp only [FBar.copyBytes]
    split_ifs
    · exact .inr rfl
    · exact .inl rfl

theorem copyBytes_mul {b : FBar} (hb : b.isFull) :
    b.copyBytes = 128 * (b.copyBytes / 128) ∧ 0 < b.copyBytes / 128 := by
  rcases copyBytes_cases hb with h | h <;> rw [h] <;> omega

theorem regionSize_kv (s : Fin 6) :
    (FBar.kvFull s).regionSize = (FBar.kvFull s).copies * (FBar.kvFull s).copyBytes := by
  dsimp only [FBar.regionSize, FBar.copies, FBar.copyBytes]
  split_ifs <;> rfl

theorem regionSize_q (st : Fin 2) :
    (FBar.qFull st).regionSize = (FBar.qFull st).copies * (FBar.qFull st).copyBytes := by
  rw [show (FBar.qFull st).regionSize = 32768 from rfl,
    show (FBar.qFull st).copies = 2 from rfl, show (FBar.qFull st).copyBytes = 16384 from rfl]

theorem regionSize_eq {b : FBar} (hb : b.isFull) : b.regionSize = b.copies * b.copyBytes := by
  cases b <;> simp only [FBar.isFull, Bool.false_eq_true] at hb
  · exact regionSize_q _
  · exact regionSize_kv _

/-- A byte of box `j` is at most `copyBytes` past its start. -/
theorem box_offset_lt' {b : FBar} (hb : b.isFull) (base : Nat) {x y z : Nat} (hx : x < 64)
    (hy : y < b.copyBytes / 128) (hz : z < 2) :
    TensorSwizzle.offset .b128 base (128 * y + 2 * x + z) < b.copyBytes := by
  have h := TensorCopy.box_offset_lt (base := base) hx hy hz
  have := (copyBytes_mul hb).1
  omega

/-- A one-byte access covering `l` is at `l`. -/
theorem covers_one {a : Acc} {l : Loc} (h : a.Covers l) (hs : a.size = 1) : a.loc = l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [hs] at h4
  have h5 : l.addr = a.loc.addr := by omega
  obtain ⟨s1, c1, a1⟩ := l
  simp only at h1 h2 h5
  rw [h1, h2, h5]

end Rings

namespace SmemElements

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- The decoded QK instruction descriptor. -/
@[expose]
def qkDesc : Descriptor := ⟨.two, .f16 .f16 .f32, 256, 128, false, false, false, false, false⟩

/-- The decoded PV instruction descriptor (B transposed: MN-major). -/
@[expose]
def pvDesc : Descriptor := ⟨.two, .f16 .f16 .f32, 256, 128, false, false, false, true, false⟩

theorem qkDesc_eq {d : Descriptor} (h : decode .two false .f16 Mma.qkIdesc = some d) :
    d = qkDesc :=
  (Option.some.inj h).symm

theorem pvDesc_eq {d : Descriptor} (h : decode .two false .f16 Mma.pvIdesc = some d) :
    d = pvDesc :=
  (Option.some.inj h).symm

theorem qkDesc_valid : Valid qkDesc := by decide

theorem pvDesc_valid : Valid pvDesc := by decide

/-- The CTA of half `r` of an operand split over the pair. -/
theorem cta_half {s : OperandSpec} {r y h : Nat} (hr : r < 2) (hy : y < h) :
    (if h * r + y < h then s.lowCta else s.highCta) = if r = 0 then s.lowCta else s.highCta := by
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · simp [hy]
  · simp

/-- **The byte of a QK MMA's B operand** (K-major, at `base + 2 c`): row `64 r + y`, contraction
`k`, byte `z` is element `(c + k, y)` of the 128-byte-swizzled box at `base` in CTA `r`. -/
theorem qk_b_byteLoc {s : OperandSpec} (hD : s.descriptor = qkDesc) {base c : Nat}
    (hs : s.b = kMajorDesc (base + 2 * c)) (hb : base % 128 = 0) {r y k z : Nat}
    (hr : r < 2) (hy : y < 64) (hk : k < 16) (hz : z < 2) :
    s.byteLoc .b (32 * (64 * r + y) + 2 * k + z) = some ⟨.shared,
      if r = 0 then s.lowCta else s.highCta,
      base + TensorSwizzle.offset .b128 base (128 * y + 2 * (c + k) + z)⟩ := by
  have hdiv : (32 * (64 * r + y) + 2 * k + z) / (16 * 2) = 64 * r + y := by omega
  have hkdiv : (32 * (64 * r + y) + 2 * k + z) / 2 % 16 = k := by omega
  have hbmod : (32 * (64 * r + y) + 2 * k + z) % 2 = z := by omega
  have hlocal : (64 * r + y) % (128 / 2) = y := by omega
  have hext : 64 * r + y < 128 := by omega
  have hcta : (if 64 * r + y < 128 / 2 then s.lowCta else s.highCta) =
      if r = 0 then s.lowCta else s.highCta := cta_half (h := 64) hr hy
  have haddr := TcShared.k128_tma_byte 2 base c 16 y k z hb hz
  have hv := qkDesc_valid
  unfold OperandSpec.byteLoc
  simp only [hD, qkDesc, Kind.k, Kind.width, Operand.extent, CtaGroup.size, hdiv,
    Operand.major, hlocal, hkdiv, hbmod, hs, kMajorDesc] at hv ⊢
  simp [hv, hext, hcta, haddr]

/-- **The byte of a QK MMA's A operand** (in shared memory, K-major, at `base + 2 c`): row
`128 r + y`, contraction `k`, byte `z` is element `(c + k, y)` of the 128-byte-swizzled box at
`base` in CTA `r`. -/
theorem qk_a_byteLoc {s : OperandSpec} (hD : s.descriptor = qkDesc) (haT : s.aTmem = none)
    {base c : Nat} (hs : s.a = kMajorDesc (base + 2 * c)) (hb : base % 128 = 0)
    {r y k z : Nat} (hr : r < 2) (hy : y < 128) (hk : k < 16) (hz : z < 2) :
    s.byteLoc .a (32 * (128 * r + y) + 2 * k + z) = some ⟨.shared,
      if r = 0 then s.lowCta else s.highCta,
      base + TensorSwizzle.offset .b128 base (128 * y + 2 * (c + k) + z)⟩ := by
  have hdiv : (32 * (128 * r + y) + 2 * k + z) / (16 * 2) = 128 * r + y := by omega
  have hkdiv : (32 * (128 * r + y) + 2 * k + z) / 2 % 16 = k := by omega
  have hbmod : (32 * (128 * r + y) + 2 * k + z) % 2 = z := by omega
  have hlocal : (128 * r + y) % (256 / 2) = y := by omega
  have hext : 128 * r + y < 256 := by omega
  have hcta : (if 128 * r + y < 256 / 2 then s.lowCta else s.highCta) =
      if r = 0 then s.lowCta else s.highCta := cta_half (h := 128) hr hy
  have haddr := TcShared.k128_tma_byte 2 base c 16 y k z hb hz
  have hv := qkDesc_valid
  unfold OperandSpec.byteLoc
  simp only [hD, qkDesc, Kind.k, Kind.width, Operand.extent, CtaGroup.size, hdiv,
    Operand.major, hlocal, hkdiv, hbmod, hs, kMajorDesc, haT] at hv ⊢
  simp [hv, hext, hcta, haddr]

/-- The MN-major address of a 2-byte element with 64 columns per CTA: the packed 128-byte row
`k`, column `y`. -/
theorem mn128_tma_byte (base y k z : Nat) (hb : base % 128 = 0) (hy : y < 64) (hz : z < 2) :
    TcShared.byteAddress 2 .mn (mnMajorDesc base) y k z =
      some (base + TensorSwizzle.offset .b128 base (128 * k + 2 * y + z)) := by
  simp only [TcShared.byteAddress, mnMajorDesc, TcShared.linear, TcShared.Swizzle.sectors,
    TcShared.Swizzle.offset]
  simp only [reduceCtorEq, ↓reduceIte, hz, true_and, true_implies, false_implies,
    Nat.reduceEqDiff]
  rw [← TensorSwizzle.offset_add_base _ _ _ hb]
  congr 2
  omega

/-- **The byte of a PV MMA's B operand** (MN-major, at `base + 128 c`): column `64 r + y`,
contraction `k`, byte `z` is element `(y, c + k)` of the 128-byte-swizzled box at `base` in CTA
`r`. -/
theorem pv_b_byteLoc {s : OperandSpec} (hD : s.descriptor = pvDesc) {base c : Nat}
    (hs : s.b = mnMajorDesc (base + 128 * c)) (hb : base % 128 = 0) {r y k z : Nat}
    (hr : r < 2) (hy : y < 64) (hk : k < 16) (hz : z < 2) :
    s.byteLoc .b (32 * (64 * r + y) + 2 * k + z) = some ⟨.shared,
      if r = 0 then s.lowCta else s.highCta,
      base + TensorSwizzle.offset .b128 base (128 * (c + k) + 2 * y + z)⟩ := by
  have hdiv : (32 * (64 * r + y) + 2 * k + z) / (16 * 2) = 64 * r + y := by omega
  have hkdiv : (32 * (64 * r + y) + 2 * k + z) / 2 % 16 = k := by omega
  have hbmod : (32 * (64 * r + y) + 2 * k + z) % 2 = z := by omega
  have hlocal : (64 * r + y) % (128 / 2) = y := by omega
  have hext : 64 * r + y < 128 := by omega
  have hcta : (if 64 * r + y < 128 / 2 then s.lowCta else s.highCta) =
      if r = 0 then s.lowCta else s.highCta := cta_half (h := 64) hr hy
  have hb' : (base + 128 * c) % 128 = 0 := by omega
  have haddr := mn128_tma_byte (base + 128 * c) y k z hb' hy hz
  have e1 := TensorSwizzle.offset_add_base .b128 (base + 128 * c) (128 * k + 2 * y + z) hb'
  have e2 := TensorSwizzle.offset_add_base .b128 base (128 * (c + k) + 2 * y + z) hb
  have e3 : base + 128 * c + (128 * k + 2 * y + z) = base + (128 * (c + k) + 2 * y + z) := by
    ring
  rw [← e1, e3, e2] at haddr
  have hv := pvDesc_valid
  unfold OperandSpec.byteLoc
  simp only [hD, pvDesc, Kind.k, Kind.width, Operand.extent, CtaGroup.size, hdiv,
    Operand.major, hlocal, hkdiv, hbmod, hs] at hv ⊢
  simp [hv, hext, hcta, haddr]

/-! ### The step starts are box bytes -/

theorem boxBase_mod (hpre : Pre P L mem0) {b : FBar} (hb : b.isFull) (j : Nat) :
    Rings.boxBase L b j % 128 = 0 := by
  have := hpre.sharedAlignment
  cases b with
  | qFull st => simp only [Rings.boxBase, FBar.regionOff, FBar.copyBytes]; omega
  | kvFull s =>
    simp only [Rings.boxBase, FBar.regionOff, FBar.copyBytes]
    split_ifs <;> omega
  | _ => cases hb

theorem qStepStart_eq (st : Fin 2) (j : Nat) :
    qStepStart L st j = Rings.boxBase L (.qFull st) (j / 4) + 2 * (16 * (j % 4)) := by
  simp only [qStepStart, Rings.boxBase, FBar.copyBytes]
  ring

theorem kStepStart_eq {sl : Fin 6} (hs : sl.val % 2 = 0) (j : Nat) :
    kStepStart L sl j = Rings.boxBase L (.kvFull sl) (j / 4) + 2 * (16 * (j % 4)) := by
  simp only [kStepStart, Rings.boxBase, FBar.copyBytes, hs, ↓reduceIte]
  ring

theorem vStepStart_eq (sl : Fin 6) (j : Nat) :
    vStepStart L sl j = Rings.boxBase L (.kvFull sl) 0 + 128 * (16 * j) := by
  simp only [vStepStart, Rings.boxBase]
  ring

/-- **A box byte is in its ring region.** -/
theorem box_inRegion {b : FBar} (hb : b.isFull) {cta jb x y z : Nat} (hj : jb < b.copies)
    (hx : x < 64) (hy : y < b.copyBytes / 128) (hz : z < 2) :
    InRegion L cta b ⟨.shared, cta, Rings.boxBase L b jb + TensorSwizzle.offset .b128
      (Rings.boxBase L b jb) (128 * y + 2 * x + z)⟩ := by
  have ho := Rings.box_offset_lt' hb (Rings.boxBase L b jb) hx hy hz
  have hr := Rings.regionSize_eq hb
  have hm : (jb + 1) * b.copyBytes ≤ b.copies * b.copyBytes := Nat.mul_le_mul_right _ hj
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only [Rings.boxBase] at ho ⊢
  · omega
  · rw [hr]
    have : (jb + 1) * b.copyBytes = jb * b.copyBytes + b.copyBytes := by ring
    omega

end SmemElements

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the progress layer needs of a thread's next event

The kind of a thread's next event is fixed by the site of its machine state (`nextKind`, a
table per role): an mbarrier poll, a warp collective (shuffle, election, warp barrier, vote), a
cluster barrier operation, a named barrier (`bar.sync`, `bar.arrive`), a register request, a
paired Tensor Memory operation, an mbarrier initialization or arrival, a tensor copy or store
issue, an MMA, a commit, a bulk-group wait, a Tensor Memory load or its wait, a Tensor Memory
store or its wait, a read of shared memory, a fence or bulk commit, a store to shared memory, the
allocation's store of its address, or the exit. `KindTmpl` names the templates of each kind.

`NextFacts` holds what the progress classes of the released threads use, for one execution,
beside the exports of `ProgressAsync.lean` (polls spin, writes do not release):

* `fire`: a thread at its trace's end reaches, by local steps, a concrete state of its machine
  state whose template is undefined behaviour or of its site's kind;
* `alloc_next`: a thread whose last event is an allocation request is at the allocation's
  address store, or is not lane 0 of its warp (the other lanes continue at a named barrier);
* `reg_entry`: a thread at a register request has made none, and its last event is the
  prologue's cluster wait.

The facts of the execution as a whole that the same classes use (the order of the conflicts at
the bytes that are read, the 4-byte words of Tensor Memory, the column of the allocation) are not
thread facts: `Progress.NextSafe` states them, and the root proves them from the safety goal. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof

open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The kind of a thread's next event, by the site of its machine state. -/
inductive NextKind where
  /-- An mbarrier poll. -/
  | wait
  /-- A warp collective: a shuffle, an election, the warp barrier, a vote. -/
  | warp
  /-- A cluster barrier arrival or wait. -/
  | cluster
  /-- A named barrier `bar.sync` or `bar.arrive`. -/
  | bar
  /-- A register request. -/
  | reg
  /-- A paired Tensor Memory operation (allocation request, relinquishment, deallocation). -/
  | tmem
  /-- An mbarrier initialization. -/
  | init
  /-- An mbarrier arrival. -/
  | arrive
  /-- A TMA load. -/
  | tensorLoad
  /-- A TMA store. -/
  | tensorStore
  /-- An MMA. -/
  | mma
  /-- A Tensor Core commit. -/
  | commit
  /-- A bulk async-group wait. -/
  | bulkWait
  /-- A Tensor Memory load or its wait (`tcgen05.ld`, its implicit `tcgen05.wait::ld`). -/
  | tcLoad
  /-- A Tensor Memory store or its wait (`tcgen05.st`, `tcgen05.wait::st`). -/
  | tcStore
  /-- A read of shared memory without acquire semantics. -/
  | read
  /-- A fence or a bulk commit. -/
  | quiet
  /-- A store to shared memory without release semantics. -/
  | store
  /-- The allocation's store of its address. -/
  | allocStore
  /-- The thread's exit. -/
  | exit
  deriving DecidableEq

/-- The kind of a prologue site's event. -/
@[expose] def prologueKind : Prologue.Site → NextKind
  | .shfl0 | .shfl1 | .shfl2 | .shfl3 | .elect12 | .elect _ => .warp
  | .init320 | .init _ => .init
  | .fence0 | .fence1 => .quiet
  | .clArrive | .clWait => .cluster

/-- The kind of an idle warp site's event. -/
@[expose] def idleKind : Idle.Site → NextKind
  | .setMaxReg => .reg
  | .exit => .exit

/-- The kind of a loader site's event. -/
@[expose] def loaderKind : Loader.Site → NextKind
  | .setMaxReg => .reg
  | .head | .elA _ | .elC _ _ | .elTail => .warp
  | .wait _ | .drain _ | .drainQ => .wait
  | .arrive _ | .arriveTail => .arrive
  | .copy _ _ => .tensorLoad
  | .exit => .exit

/-- The kind of an MMA warp site's event. -/
@[expose] def mmaKind : Mma.Site → NextKind
  | .setMaxReg => .reg
  | .alloc | .relinquish | .dealloc => .tmem
  | .allocWrite => .allocStore
  | .bar0 | .bar1 => .bar
  | .ldBase => .read
  | .shflQ | .shfl _ | .elM _ | .elC _ => .warp
  | .qWait _ | .kvWait _ | .pWait _ | .p2Wait _ _ | .waitDealloc => .wait
  | .mma _ _ => .mma
  | .commit _ => .commit
  | .arrivePeer => .arrive
  | .exit => .exit

/-- The kind of a store warp site's event. -/
@[expose] def storeKind : Store.Site → NextKind
  | .setMaxReg => .reg
  | .wait _ => .wait
  | .tma _ _ => .tensorStore
  | .commit _ => .quiet
  | .drain _ => .bulkWait
  | .free _ => .arrive
  | .exit => .exit

/-- The kind of a softmax site's event. -/
@[expose] def softmaxKind : Softmax.Site → NextKind
  | .setMaxReg => .reg
  | .bar0 | .gen _ | .barEnd => .bar
  | .statsW _ | .sW _ => .wait
  | .ld _ _ | .ldW _ _ => .tcLoad
  | .alphaSt | .lSt => .store
  | .pst _ _ | .pwait _ _ => .tcStore
  | .pArr _ | .p2Arr _ => .arrive
  | .warpBar _ | .el _ => .warp
  | .exit => .exit

/-- The kind of a correction site's event. -/
@[expose] def corrKind : Correction.Site → NextKind
  | .setMaxReg => .reg
  | .bar0 | .sync _ _ | .barEnd => .bar
  | .free _ | .credit _ | .oFree _ _ | .staged _ => .arrive
  | .ldA _ | .ldL _ => .read
  | .vote _ => .warp
  | .rld _ _ | .rldW _ _ | .fld _ _ | .fldW _ _ => .tcLoad
  | .rst _ _ | .rwait _ => .tcStore
  | .oWait _ | .fWait _ | .tailWait => .wait
  | .fst _ _ _ _ => .store
  | .fence _ => .quiet
  | .exit => .exit

/-- The kind of the next event of a thread in state `d`. -/
@[expose] def nextKind : ThreadD → NextKind
  | .inl p => prologueKind p.site
  | .inr (.idle s) => idleKind s.site
  | .inr (.loader d) => loaderKind d.site
  | .inr (.mma d) => mmaKind d.site
  | .inr (.store d) => storeKind d.site
  | .inr (.softmax d) => softmaxKind d.site
  | .inr (.corr d) => corrKind d.site

/-- The templates of an event of each kind, apart from undefined behaviour. -/
@[expose] def KindTmpl : NextKind → Tmpl → Prop
  | .wait, m => ∃ l p k a s, m = .wait l p k a s
  | .warp, m => (∃ md a b c k, m = .shfl md a b c k) ∨ (∃ mask k, m = .elect mask k) ∨
    (∃ mask t, m = .warpBar mask t) ∨ ∃ mask a k, m = .vote mask a k
  | .cluster, m => ∃ op t, m = .cluster op t
  | .bar, m => ∃ id t c md, m = .bar id t c md
  | .reg, m => ∃ inc n t, m = .setMaxReg inc n t
  | .tmem, m => ∃ grp dst act t, m = .tc (.resource grp dst act) t
  | .init, m => ∃ l c t, m = .mbInit l c t
  | .arrive, m => ∃ l tx t c r s, m = .arrive l tx t c r s
  | .tensorLoad, m => ∃ a s t, m = .tensorIssue a s t
  | .tensorStore, m => ∃ a s t, m = .tensorStore a s t
  | .mma, m => ∃ d s acc ms t, m = .tc (.mma d s acc ms) t
  | .commit, m => ∃ s t, m = .tc (.commit s) t
  | .bulkWait, m => ∃ md n t, m = .bulkWait md n t
  | .tcLoad, m => (∃ a n sh k, m = .tcLd a n sh k) ∨ ∃ t, m = .tc .waitLd t
  | .tcStore, m => (∃ a vs sh t, m = .tc (.st a vs sh) t) ∨ ∃ t, m = .tc .waitSt t
  | .read, m => ∃ a k, m = .read a k
  | .quiet, m => (∃ t, m = .fenceProxy (.async (some (.shared .cta))) none t) ∨
    (∃ t, m = .fenceMbarInit t) ∨ ∃ t, m = .bulkCommit t
  | .store, m => ∃ a bs t, m = .write a bs t ∧ a.release = false
  | .allocStore, m => ∃ dst t, m = .tcAllocStore dst t
  | .exit, m => m = .exit

/-- The thread facts the progress classes of the released threads use, for one execution. -/
structure NextFacts (L : Launch) (X : Execution) : Prop where
  /-- A thread at its trace's end fires the event of its site's kind: by local steps it reaches
  a concrete state of its machine state, whose template is undefined behaviour or of the kind. -/
  fire : ∀ {g : Nat} {d : ThreadD} {t : TState}, g < L.threads →
    Frame.stateAt (code L) X g (X.tr g).length = some (some d) →
    Run kernel asms L g {} (X.tr g) (some t) → ∃ t1 m,
      Relation.ReflTransGen (Tau kernel asms L g) t t1 ∧ (code L g).AtD d t1 ∧
      out kernel asms L g t1 = .ev m ∧ ((∃ f, m = .ub f) ∨ KindTmpl (nextKind d) m)
  /-- A thread whose last event is an allocation request is at the allocation's address store,
  or is not lane 0 of its warp: only lane 0 stores the address, and the other lanes continue at
  the named barrier after it. -/
  alloc_next : ∀ {g pc : Nat} {grp : CtaGroup} {dst : Option Loc} {n : Nat} {d : ThreadD},
    g < L.threads →
    X.get (g, (X.tr g).length - 1) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ →
    Frame.stateAt (code L) X g (X.tr g).length = some (some d) →
      nextKind d = .allocStore ∨ laneOf L g ≠ 0
  /-- The allocating warp's lane 0 stores its local base word as the second event of the
  allocation instruction, if the trace includes that event. -/
  alloc_result_event : ¬ HasUb X →
    ∀ {g j site : Nat} {grp : CtaGroup} {dst : Option Loc} {n : Nat} {e : Event},
      X.get (g, j) = some ⟨site, .tc (.resource grp dst (.alloc n))⟩ →
      X.get (g, j + 1) = some e → laneOf L g = 0 →
      ∃ bytes, X.get (g, j + 1) =
        some ⟨site, .wr { loc := baseLoc L (ctaOf L g), size := 4 } bytes⟩
  /-- A thread at a register request has made none, and its last event is a cluster-barrier
  operation: every role starts with its request, right after the prologue's cluster wait. -/
  reg_entry : ∀ {g : Nat} {d : ThreadD}, g < L.threads →
    Frame.stateAt (code L) X g (X.tr g).length = some (some d) → nextKind d = .reg →
    (∃ pc op, X.get (g, (X.tr g).length - 1) = some ⟨pc, .cluster op⟩) ∧
      ∀ j pc inc n inst, X.get (g, j) ≠ some ⟨pc, .setMaxReg inc n inst⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the progress at the collective waits

A pending thread whose last event is a collective operation that has not returned waits for the
lanes that have not reached it (or, for a paired Tensor Memory operation, for the allocators).
The progress layer ranks a thread by the time of its machine state (`stateTime`); the facts
here place the lanes a blocked thread waits for no later than the operation, and the blocked
thread's state after the operation later than it. One structure per collective:

* `RegWaitFacts`: the register requests (`setmaxnreg`, at `regT`);
* `TcWaitFacts`: the warp-collective `tcgen05` events (a lane's `k`-th is at one site, item and
  trip across its warp);
* `TmemWaitFacts`: the paired Tensor Memory operations of warp 12 of the two CTAs of a cluster;
* `ClusterWaitFacts`: the prologue's cluster-barrier arrival and wait;
* `BarWaitFacts`: the named barriers (barrier 2's two generations and the statistics barriers).

Each is a fact of single threads' events and machine states, from the roles' run invariants and
the site tables of `Ref/TimeDef`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX

noncomputable section

/-- The time of a machine state of thread `g`. -/
@[expose] def stateTime (L : Launch) (g : Nat) : ThreadD → Nat
  | .inl p => Progress.Time.prologue p.site
  | .inr (.idle s) => Progress.Time.idle s.site
  | .inr (.loader d) => Progress.Time.loader (Work.n L) (Work.T L g) d
  | .inr (.mma d) => Progress.Time.mma (Work.n L) (Work.T L g) d
  | .inr (.store d) => Progress.Time.store (Work.n L) (Work.T L g) d
  | .inr (.softmax d) => Progress.Time.softmax (Work.n L) (Work.T L g) (Softmax.stOf L g) d
  | .inr (.corr d) => Progress.Time.correction (Work.n L) (Work.T L g) d

/-- The machine of every thread with the site tables' times. -/
abbrev timed (L : Launch) : V5.Progress.Timed .inline kernel asms L := ⟨code L, stateTime L⟩

/-- The current time of thread `g` (`V5.Progress.threadTime` of the site tables): the time of its
state at its trace's end, or, when its machine has stopped there, one more than the time of its
state before its last event (`0` otherwise). -/
scoped notation:max "endTime " L:max X:max => V5.Progress.threadTime (timed L) X

/-- The current time of a thread at a state at its trace's end is that state's time. -/
theorem endTime_of {L : Launch} {X : Execution} {g : Nat} {d : ThreadD}
    (hσ : St L X g (X.tr g).length = some (some d)) : endTime L X g = stateTime L g d :=
  V5.Progress.threadTime_of hσ

/-- The thread layer's facts for the progress of the register requests. -/
structure RegWaitFacts (L : Launch) (X : Execution) : Prop where
  /-- A thread that has made no register request is no later than the requests' time
  (`endTime`): at a prologue state or its role's `setmaxnreg` site, or stopped after a prologue
  event. -/
  before : ∀ {g : Nat}, g < L.threads →
    (∀ j pc inc n inst, X.get (g, j) ≠ some ⟨pc, .setMaxReg inc n inst⟩) →
    endTime L X g ≤ Progress.Time.regT
  /-- After a register request the thread is at a state later than the requests' time. -/
  after : ∀ {g k pc n inst : Nat} {inc : Bool}, g < L.threads →
    X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩ →
    ∃ d, St L X g (k + 1) = some (some d) ∧ Progress.Time.regT < stateTime L g d

/-- The thread layer's facts for the progress of the warp-collective `tcgen05` events. -/
structure TcWaitFacts (L : Launch) (X : Execution) : Prop where
  /-- A lane of the warp of `g` that has made at most `k` warp-collective `tcgen05` events is no
  later (`endTime`) than `g`'s state before its `k`-th. -/
  lag : ∀ {g h j k : Nat} {d : ThreadD}, g < L.threads → h < L.threads → SameWarp L g h →
    X.TcK (g, j) k → St L X g j = some (some d) → (X.tr h).countP isTcColl ≤ k →
    endTime L X h ≤ stateTime L g d
  /-- After a warp-collective `tcgen05` event the thread is at a state later than the one
  before it, or its machine has stopped. -/
  after : ∀ {g j k : Nat} {d : ThreadD}, g < L.threads → X.TcK (g, j) k →
    St L X g j = some (some d) →
      (∃ d', St L X g (j + 1) = some (some d') ∧ stateTime L g d < stateTime L g d') ∨
        St L X g (j + 1) = none

/-- The thread layer's facts for the progress of the paired Tensor Memory operations. -/
structure TmemWaitFacts (L : Launch) (X : Execution) : Prop where
  /-- A lane of warp 12 of a CTA of the pair of thread `g`'s CTA that has made at most `n`
  operations is no later (`endTime`) than the state of `g` before its `n`-th operation. -/
  lag : ∀ {g h j n : Nat} {d : ThreadD}, g < L.threads → h < L.threads →
    warpOf L h = 12 → ctaOf L h / 2 = ctaOf L g / 2 →
    (∃ pc grp dst act, X.get (g, j) = some ⟨pc, .tc (.resource grp dst act)⟩) →
    Tmem.Pair.tmemOps ((X.tr g).take j) = n → St L X g j = some (some d) →
    Tmem.Pair.tmemOps (X.tr h) ≤ n → endTime L X h ≤ stateTime L g d

/-- The thread layer's facts for the progress at the cluster barrier. -/
structure ClusterWaitFacts (L : Launch) (X : Execution) : Prop where
  /-- The time of a thread's state before its event `k` is fixed by its cluster-barrier
  operations before `k`: one, the wait's time; two, at least the roles' `setmaxnreg` time. -/
  state_time : ∀ {g k : Nat} {d : ThreadD}, g < L.threads → St L X g k = some (some d) →
    (((X.tr g).take k).countP PTX.isCluster = 1 → stateTime L g d = Progress.Time.clWaitT) ∧
    (((X.tr g).take k).countP PTX.isCluster = 2 → Progress.Time.regT ≤ stateTime L g d)
  /-- A thread's current time: with no cluster-barrier operation made, at most the arrival's
  time; with one, at most the wait's. -/
  end_time : ∀ {g : Nat}, g < L.threads →
    ((X.tr g).countP PTX.isCluster = 0 → endTime L X g ≤ Progress.Time.clArriveT) ∧
    ((X.tr g).countP PTX.isCluster = 1 → endTime L X g ≤ Progress.Time.clWaitT)
  /-- After a cluster-barrier operation the machine is at a state. -/
  live : ∀ {g k pc : Nat} {op : ClusterOp}, g < L.threads →
    X.get (g, k) = some ⟨pc, .cluster op⟩ → ∃ d, St L X g (k + 1) = some (some d)
  /-- Every cluster-barrier arrival is at PTX `clusterArrive_0`. -/
  arrive_pc : ∀ {g k pc : Nat} {rel al : Bool}, g < L.threads →
    X.get (g, k) = some ⟨pc, .cluster (.arrive rel al)⟩ → pc = Ref.Sites.clusterArrive_0
  /-- Every cluster-barrier wait is at PTX `clusterWait_0`. -/
  wait_pc : ∀ {g k pc : Nat} {al : Bool}, g < L.threads →
    X.get (g, k) = some ⟨pc, .cluster (.wait al)⟩ → pc = Ref.Sites.clusterWait_0

/-- The times around the cluster start barrier (`V5.Progress.ClusterTimes`). -/
theorem ClusterWaitFacts.toTimes {L : Launch} {X : Execution} (hw : ClusterWaitFacts L X) :
    V5.Progress.ClusterTimes (timed L) X Progress.Time.clArriveT Progress.Time.clWaitT
      Progress.Time.regT
      Ref.Sites.clusterArrive_0 Ref.Sites.clusterWait_0 :=
  ⟨hw.state_time, hw.end_time, hw.live, hw.arrive_pc, hw.wait_pc, by decide⟩

/-- The participant warps of named barrier `id`: warps 0-12 for barrier 2, and for statistics
barrier `statsId st k` the softmax warp `k + 4 st` and the correction warp `8 + k`. -/
@[expose] def BarGroup (id w : Nat) : Prop :=
  (id = 2 ∧ w < 13) ∨
    ∃ st k, st < 2 ∧ k < 4 ∧ id = statsId st k ∧ (w = k + 4 * st ∨ w = 8 + k)

/-- The thread layer's facts for the named-barrier waits. -/
structure BarWaitFacts (L : Launch) (X : Execution) : Prop where
  /-- After a named-barrier event the thread is at a state later than the one before it, or its
  machine has stopped: its run reaches undefined behaviour by local steps (`Frame.end_dead`; the
  softmax after `gen` when the exponent run rejects its inputs). -/
  after : ∀ {g j pc id : Nat} {cnt : Option Nat} {m : BarMode} {d : ThreadD}, g < L.threads →
    X.get (g, j) = some ⟨pc, .bar id cnt m⟩ → St L X g j = some (some d) →
      (∃ d', St L X g (j + 1) = some (some d') ∧ stateTime L g d < stateTime L g d') ∨
        St L X g (j + 1) = none
  /-- A lane of a thread's warp that has made no more events on a named barrier than the
  thread before its event there has not exited, and it is no later (`endTime`) than the
  thread's state before the event. -/
  lag_warp : ∀ {g y j pc id : Nat} {cnt : Option Nat} {m : BarMode} {d : ThreadD},
    g < L.threads → y < L.threads → SameWarp L g y →
    X.get (g, j) = some ⟨pc, .bar id cnt m⟩ → St L X g j = some (some d) →
    (X.tr y).countP (Execution.isBarId id) ≤ barOrd X g j id →
      (∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩) ∧ endTime L X y ≤ stateTime L g d
  /-- A participant lane of a thread's CTA that has made no more events on a named barrier than
  the thread before its `bar.sync` there has not exited, and it is no later (`endTime`) than
  the thread's state before the `bar.sync`. -/
  lag_sync : ∀ {g y j pc id : Nat} {cnt : Option Nat} {d : ThreadD},
    g < L.threads → y < L.threads → y / L.block = g / L.block → BarGroup id (warpOf L y) →
    X.get (g, j) = some ⟨pc, .bar id cnt .sync⟩ → St L X g j = some (some d) →
    (X.tr y).countP (Execution.isBarId id) ≤ barOrd X g j id →
      (∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩) ∧ endTime L X y ≤ stateTime L g d

/-- The thread layer's facts for the progress at the collective waits. -/
structure ProgressWaitFacts (L : Launch) (X : Execution) : Prop where
  reg : RegWaitFacts L X
  tc : TcWaitFacts L X
  tmem : TmemWaitFacts L X
  cluster : ClusterWaitFacts L X
  bar : BarWaitFacts L X

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What the thread layer exports for the progress at the warp collectives

A warp collective (`shfl.sync`, `elect.sync`, `bar.warp.sync`, `vote.sync`) is performed by the
lanes of a warp together: Core admits a lane's event only with the events of the other lanes of
its instance (DEP-WARP-SHUFFLE, DEP-WARP-ELECT, DEP-WARP-BARRIER, DEP-WARP-VOTE). A released thread
at a warp collective steps when every lane of its warp is at the same collective and released (the
warp performs it), or when a lane of the warp is not yet there and is earlier (it ranks below). The
lanes of a warp run one role on one work schedule, so their collectives agree by ordinal
(`V5.Progress.isWarpColl` counts them). The fields, each a fact of single threads' events and
machine states, with functions of the warp (`warpKey`) and the ordinal:

* `shape`: the `n`-th warp collective of a lane has a static part (`V5.Progress.CollShape`: the
  shuffle mode and lane operands, or the member mask) and, for the next one, a source position
  fixed by the warp and `n`; every mask names the whole warp (`V5.Progress.CollShape.Full`). A
  thread at a warp-collective state fires a template of that shape at that position, or undefined
  behaviour.
* `last`: the last event of a thread before its `n`-th warp collective never blocks
  (`V5.Progress.Unblocking`), or it is the thread's first register request, whose operands are fixed
  by the warp and `n` (the loader's rank broadcast follows its `setmaxnreg`), or it is a
  warp-collective `tcgen05` event other than a paired Tensor Memory operation, whose ordinal is
  fixed by the warp and `n` (the softmax warp barrier follows a `tcgen05.wait::st`).
* `exit`: a lane exits after a number of warp collectives fixed by its warp, more than any lane
  at a warp collective has made.
* `lag`: a lane of the warp of a thread at its `n`-th warp collective that has made at most `n`
  of them and is not at its `n`-th is at an earlier state (and the thread is not at the first
  state of the machine, time 0). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX

noncomputable section

/-- The thread layer's facts for the progress at the warp collectives. -/
structure WarpCollFacts (L : Launch) (X : Execution) : Prop where
  /-- The static part of a lane's `n`-th warp collective, and the source position of its next
  one, are a function of the warp and `n`; every mask names the whole warp. -/
  shape : ∃ F : Nat × Nat → Nat → Nat × V5.Progress.CollShape,
    (∀ key n, (F key n).2.Full) ∧
    (∀ {g k : Nat} {e : Event} {d : ThreadD}, g < L.threads → St L X g k = some (some d) →
      X.get (g, k) = some e → V5.Progress.isWarpColl e = true →
      V5.Progress.kindShape e.kind =
        some (F (warpKey L g) (((X.tr g).take k).countP V5.Progress.isWarpColl)).2) ∧
    (∀ {g : Nat} {d : ThreadD} {t : TState} {m : Tmpl}, g < L.threads →
      St L X g (X.tr g).length = some (some d) → nextKind d = .warp → (code L g).AtD d t →
      out kernel asms L g t = .ev m → (∃ f, m = .ub f) ∨
        (t.pc = (F (warpKey L g) ((X.tr g).countP V5.Progress.isWarpColl)).1 ∧
          V5.Progress.tmplShape m =
            some (F (warpKey L g) ((X.tr g).countP V5.Progress.isWarpColl)).2))
  /-- The last event before a lane's `n`-th warp collective never blocks, or it is the lane's
  first register request, with operands fixed by the warp and `n`, or it is a warp-collective
  `tcgen05` event other than a paired Tensor Memory operation, of an ordinal fixed by the warp
  and `n`. -/
  last : ∃ R : Nat × Nat → Nat → Option ((Nat × Bool × Nat) ⊕ Nat),
    ∀ {g : Nat} {d : ThreadD}, g < L.threads → St L X g (X.tr g).length = some (some d) →
      nextKind d = .warp →
      match R (warpKey L g) ((X.tr g).countP V5.Progress.isWarpColl) with
      | none => ∀ q, X.get (g, (X.tr g).length - 1) = some q → V5.Progress.Unblocking q.kind
      | some (.inl (pc, inc, n)) => ∃ inst,
        X.get (g, (X.tr g).length - 1) = some ⟨pc, .setMaxReg inc n inst⟩ ∧
          SetMaxNReg.ordinal X (g, (X.tr g).length - 1) = 0
      | some (.inr k) => X.TcK (g, (X.tr g).length - 1) k ∧
        ∀ pc grp dst act, X.get (g, (X.tr g).length - 1) ≠ some ⟨pc, .tc (.resource grp dst act)⟩
  /-- A lane exits after a number of warp collectives fixed by its warp, more than a lane at a
  warp collective has made. -/
  exit : ∃ T : Nat × Nat → Nat,
    (∀ {g : Nat} {d : ThreadD}, g < L.threads → St L X g (X.tr g).length = some (some d) →
      nextKind d = .warp → (X.tr g).countP V5.Progress.isWarpColl < T (warpKey L g)) ∧
    (∀ {g k pc : Nat} {d : ThreadD}, g < L.threads → St L X g k = some (some d) →
      X.get (g, k) = some ⟨pc, .exit⟩ → T (warpKey L g) ≤
        ((X.tr g).take k).countP V5.Progress.isWarpColl)
  /-- A lane of the warp of a thread at its `n`-th warp collective that has made at most `n` of
  them and is not at its `n`-th is earlier (`endTime`), and the thread's time is positive. -/
  lag : ∀ {g h : Nat} {d : ThreadD}, g < L.threads → h < L.threads → SameWarp L g h →
    St L X g (X.tr g).length = some (some d) → nextKind d = .warp →
    (X.tr h).countP V5.Progress.isWarpColl ≤ (X.tr g).countP V5.Progress.isWarpColl →
    ¬ ((X.tr h).countP V5.Progress.isWarpColl = (X.tr g).countP V5.Progress.isWarpColl ∧
      ∃ d', St L X h (X.tr h).length = some (some d') ∧ nextKind d' = .warp) →
    0 < stateTime L g d ∧ endTime L X h < stateTime L g d

end
end PTX.Kernels.FlashAttn4Fwd.Proof
