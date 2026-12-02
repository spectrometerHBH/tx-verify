-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Assumptions
public import Kernels.TmlFa4Fwd.Proof.Iface.Layout
public import Lemmas.Hw.Tmem.Tmem1Protocol
public import Lemmas.Hw.Tmem.AccessClass
public import Lemmas.Exec.Order.WarpBarOrdinal
public import Lemmas.V5.Machine

public section

/-! # Per-thread trace facts (milestone-2 interface)

What the thread layer (`Ref/Trace*.lean`, assembled in `Assembly/Facts.lean`) proves of every
consistent execution, and all that the upper layers (`Protocol/`, `Progress/`, `Top/`) know of the
threads. Every fact is a statement about the events of one thread (`X.get (g, k)`) and counts over
its trace prefix (`Iface.pre`); none mentions a machine state.

The bundle is split by role so that each role's facts are proved in their own work package:

* `RingFacts`: every thread's use of the 34 mbarrier objects (who polls, arrives, commits, copies,
  with which parity, the initializations), in the style of `Fp16Gemm8192`'s `RingEvent`;
* `LdFacts`, `MmaFacts`, `SoftFacts`, `CorrFacts`, `EpiFacts`: each role's gates (an arrival or
  commit is preceded by enough successful polls of its partner), its Tensor Memory accesses and its
  shared-memory accesses with the counts they happen at;
* `SchedFacts`: the warp-uniform schedules of CTA barriers, `setmaxnreg` and polls;
* `ThreadFacts`: all of them.

Fields marked **[verify]** state the protocol as the old tree proved it, transcribed from its
`Protocol/` files; the role's thread work package checks them first and files a change request
(design doc, "Change requests") instead of proving a false field. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX PTX.V5 PTX.V5.Domain PTX.MbarRing

noncomputable section

/-! ## Who uses each object -/

namespace Mb

/-- The threads that poll object `b` of their CTA. -/
@[expose] def Poller (L : Launch) (g : Nat) : Mb → Prop
  | qFull _ | kvFull _ | pFull _ | p2Full _ => IsMma L g
  | qEmpty _ | biasEmpty _ => warp L g = 14
  | kvEmpty _ => IsLd L g
  | sFull st | credit st | biasFull st => IsSoft L g ∧ softStage L g = st.val
  | oFull _ | free _ => IsCorr L g
  | ready _ => IsEpi L g
  | unused _ => False

/-- The threads that arrive (`mbarrier.arrive`) on object `b` of their CTA. -/
@[expose] def Arriver (L : Launch) (g : Nat) : Mb → Prop
  | qFull _ | biasFull _ => warp L g = 14
  | pFull st => (IsSoft L g ∧ softStage L g = st.val) ∨ IsCorr L g
  | p2Full st | biasEmpty st => IsSoft L g ∧ softStage L g = st.val
  | credit _ | ready _ => IsCorr L g
  | free _ => IsEpi L g
  | _ => False

/-- The threads whose Tensor Core commits notify object `b` of their CTA. -/
@[expose] def Committer (L : Launch) (g : Nat) : Mb → Prop
  | qEmpty _ | kvEmpty _ | sFull _ | oFull _ => IsMma L g
  | _ => False

/-- The threads whose tensor copies complete on object `b` of their CTA. -/
@[expose] def Copier (L : Launch) (g : Nat) : Mb → Prop
  | qFull _ | biasFull _ => warp L g = 14
  | _ => False

/-- The threads whose no-increment `cp.async` arrive-ons land on object `b` of their CTA. -/
@[expose] def ArriverOn (L : Launch) (g : Nat) : Mb → Prop
  | kvFull _ => IsLd L g
  | _ => False

/-- The objects whose arrivals, commits or copies are made by one elected lane of the warp
(the leader of the warp's preceding full-mask `elect.sync`). -/
@[expose] def elected : Mb → Bool
  | qFull _ | qEmpty _ | kvEmpty _ | sFull _ | oFull _ | biasFull _ | p2Full _ => true
  | _ => false

/-- The transaction bytes an arrival on `b` expects: a Q stage (two 16 KiB boxes) and a Bias
stage (two 16 KiB boxes). **[verify]** -/
@[expose] def txBytes : Mb → Nat
  | qFull _ | biasFull _ => 32768
  | _ => 0

/-- The tensor copies per arrival on `b`. **[verify]** -/
@[expose] def copiesPerArrive : Mb → Nat
  | qFull _ | biasFull _ => 2
  | _ => 0

end Mb

/-- Event `e` is thread `g`'s `k`-th event. -/
abbrev At (X : Execution) (g k : Nat) (e : Event) : Prop := X.get (g, k) = some e

/-- The mbarrier an event names, if any: the object it polls, arrives on, arrive-ons, commits
to, copies to, initializes or invalidates. -/
@[expose] def namedMbar : Kind → Option Loc
  | .wait m .. | .arrive m .. | .asyncArrive m _ | .mbInit m _ | .mbInval m => some m
  | .tc (.commit sp) => some sp.mbar
  | .tensorIssue _ sp => some sp.mbar
  | _ => none

/-- Whether an event is an `elect.sync`. -/
@[expose] def isElect (e : Event) : Bool := match e.kind with | .elect .. => true | _ => false

/-- Whether an event is a `tcgen05.ld` or `tcgen05.st`. -/
@[expose] def isLdSt (e : Event) : Bool :=
  match e.kind with | .tc (.ld ..) | .tc (.st ..) => true | _ => false

/-- The bytes of a Tensor Memory column address as the allocation stores it. -/
abbrev colBytes (col : Nat) : List Byte := (Value.bits 32 (BitVec.ofNat 64 col)).toBytes

/-! ## The words of the ordinary memory accesses -/

/-- The allocation word of `g`'s CTA. -/
@[expose] def AllocAt (L : Launch) (g : Nat) (a : Acc) : Prop :=
  a.size = 4 ∧ a.loc = wordLoc L (cta L g)

/-- A softmax lane's statistics word `n` of its stage and row. -/
@[expose] def StatWrAt (L : Launch) (g : Nat) (a : Acc) : Prop :=
  a.size = 4 ∧ ∃ n < 2, a.loc = statLoc L (cta L g) (softStage L g) (row L g) n

/-- A correction lane's statistics word `n` of stage `st` and its row. -/
@[expose] def StatRdAt (L : Launch) (g : Nat) (a : Acc) : Prop :=
  a.size = 4 ∧ ∃ st < 2, ∃ n < 2, a.loc = statLoc L (cta L g) st (row L g) n

/-- A softmax lane's Bias word: four bytes of its stage's Bias buffer. -/
@[expose] def BiasRdAt (L : Launch) (g : Nat) (a : Acc) : Prop :=
  a.size = 4 ∧ a.loc.space = .shared ∧ a.loc.cta = cta L g ∧
    L.sharedBase + 166912 + 32768 * softStage L g ≤ a.loc.addr ∧
    a.loc.addr + 4 ≤ L.sharedBase + 166912 + 32768 * softStage L g + 32768

/-- A correction lane's final O word of stage `st`: column box `q`, its row, byte `w` (every
`stageLoc L (cta L g) st (row L g) d 0` is one). -/
@[expose] def FstAt (L : Launch) (g : Nat) (st : Fin 2) (a : Acc) : Prop :=
  a.size = 4 ∧ ∃ q < 4, ∃ w, w + 4 ≤ 128 ∧
    a.loc = ⟨.shared, cta L g, L.sharedBase + 3072 + 65536 * st.val + 16384 * q + 128 * row L g + w⟩

/-! ## The mbarrier facts of every thread -/

/-- **Every thread's use of the mbarrier objects.** -/
structure RingFacts (L : Launch) (X : Execution) : Prop where
  /-- Every object an event names is one of the 34 objects of the thread's CTA, after the
  thread's first `bar.sync 0` (except the initializations, which precede it). -/
  own : ∀ {g k e m}, g < L.threads → At X g k e → namedMbar e.kind = some m →
    ∃ b : Mb, m = b.loc L (cta L g)
  after_bar0 : ∀ {g k e m}, g < L.threads → At X g k e → namedMbar e.kind = some m →
    (∀ m' c, e.kind ≠ .mbInit m' c) → ∃ j < k, ∃ pc cnt, At X g j ⟨pc, .bar barStart cnt .sync⟩
  /-- A poll is by a poller of the object, with acquire semantics, and with the parity of the
  thread's successful polls of the object plus its offset. -/
  wait : ∀ {g k e} {b : Mb} {par : Nat} {ok acq : Bool} {sc : MbarScope}, g < L.threads →
    At X g k e → e.kind = .wait (b.loc L (cta L g)) par ok acq sc →
    b.Poller L g ∧ acq = true ∧ par % 2 = (polls L X g k b + b.pollOffset) % 2
  /-- An arrival is by an arriver of the object, one arrival with release semantics, expecting
  the object's transaction bytes. -/
  arrive : ∀ {g k e} {b : Mb} {tx c : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    At X g k e → e.kind = .arrive (b.loc L (cta L g)) tx c rel sc →
    b.Arriver L g ∧ tx = b.txBytes ∧ c = 1 ∧ rel = true
  /-- A commit is by a committer of the object and notifies only the thread's own CTA. -/
  commit : ∀ {g k e} {sp : TcCommit.Spec}, g < L.threads → At X g k e →
    e.kind = .tc (.commit sp) →
    ∃ b : Mb, sp.mbar = b.loc L (cta L g) ∧ b.Committer L g ∧
      ∀ r m, TcCommit.target sp r = some m → m = sp.mbar
  /-- A tensor copy completes on an object of a copier. -/
  issue : ∀ {g k e a} {sp : TensorCopy.Spec}, g < L.threads → At X g k e →
    e.kind = .tensorIssue a sp → ∃ b : Mb, sp.mbar = b.loc L (cta L g) ∧ b.Copier L g
  /-- Every `cp.async` arrive-on is a no-increment arrive-on of an arriver-on. -/
  arriveOn : ∀ {g k e m} {noinc : Bool}, g < L.threads → At X g k e →
    e.kind = .asyncArrive m noinc → noinc = true ∧ ∃ b : Mb, m = b.loc L (cta L g) ∧
      b.ArriverOn L g
  /-- Only the leader of warp 0's full-mask election initializes objects, each with its count,
  once (`Ref/Startup`: the lane with `laneOf L g = ld` takes the initializations). -/
  init : ∀ {g k e m c}, g < L.threads → At X g k e → e.kind = .mbInit m c →
    warp L g = 0 ∧ (∃ j < k, ∃ pc inst, At X g j ⟨pc, .elect 4294967295 inst (lane L g)⟩) ∧
      ∃ b ∈ Mb.all, m = b.loc L (cta L g) ∧ c = b.count
  init_once : ∀ {g j k e f m c c'}, g < L.threads → At X g j e → At X g k f →
    e.kind = .mbInit m c → f.kind = .mbInit m c' → j = k
  /-- A warp-0 lane at its `bar.sync 0` has won or lost an election with leader `ld`; the leader
  has initialized all 34 objects and then fenced the initializations. -/
  init_all : ∀ {g k pc cnt}, g < L.threads → warp L g = 0 →
    At X g k ⟨pc, .bar barStart cnt .sync⟩ → ∃ j < k, ∃ pc' inst ld,
      At X g j ⟨pc', .elect 4294967295 inst ld⟩ ∧ (ld = lane L g → ∀ b ∈ Mb.all, ∃ i f, i < f ∧
        f < k ∧ (∃ pc', At X g i ⟨pc', .mbInit (b.loc L (cta L g)) b.count⟩) ∧
        ∃ pc', At X g f ⟨pc', .fenceMbarInit⟩)
  no_inval : ∀ {g k e m}, g < L.threads → At X g k e → e.kind ≠ .mbInval m
  /-- An arrival, commit or copy on an object with an elected producer follows the thread's
  winning of a full-mask election. -/
  elected : ∀ {g k e m} {b : Mb}, g < L.threads → At X g k e → namedMbar e.kind = some m →
    m = b.loc L (cta L g) → b.elected = true → (∀ par ok acq sc, e.kind ≠ .wait m par ok acq sc) →
    ∃ j < k, ∃ pc inst, At X g j ⟨pc, .elect 4294967295 inst (lane L g)⟩
  /-- Every thread arrives at barrier 0 (the startup's `bar.sync 0`) before it exits. -/
  exit_bar0 : ∀ {g k pc}, g < L.threads → At X g k ⟨pc, .exit⟩ →
    ∃ j < k, ∃ pc' cnt, At X g j ⟨pc', .bar barStart cnt .sync⟩
  /-- No thread issues a cluster launch control request. -/
  no_clc : ∀ {g k e} {sp : Clc.Spec} {tg : List Nat}, g < L.threads → At X g k e →
    e.kind ≠ .clcIssue sp tg
  /-- A commit notifies the object it names (its CTA rank is in the mask). -/
  commit_self : ∀ {g k e} {sp : TcCommit.Spec}, g < L.threads → At X g k e →
    e.kind = .tc (.commit sp) → ∃ r, TcCommit.target sp r = some sp.mbar
  /-- A commit targets only CTA rank 0 (clusters of one CTA). -/
  commit_rank : ∀ {g k e} {sp : TcCommit.Spec} {r : Fin 16} {l : Loc}, g < L.threads →
    At X g k e → e.kind = .tc (.commit sp) → TcCommit.target sp r = some l → r.val = 0
  /-- Every `cp.async` completes through the thread's async groups (none on an mbarrier). -/
  copy_group : ∀ {g k e} {s : AsyncCopy.Spec}, g < L.threads → At X g k e → e.kind = .copy s →
    s.completion = .asyncGroup

/-! ## Gates: production is preceded by the partner's polls -/

/-- **The loader warps' gates and copies** (warps 14 and 15). **[verify]** the exact slacks. -/
structure LdFacts (L : Launch) (X : Execution) : Prop where
  /-- Warp 14's `n`-th arrival on Q stage `st` follows its `n + 1`-th successful Q-empty poll
  (the fresh object passes the first). -/
  q_gate : ∀ {g k e} {st : Fin 2} {tx c : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    At X g k e → e.kind = .arrive ((Mb.qFull st).loc L (cta L g)) tx c rel sc →
    arrs L X g k (.qFull st) < polls L X g k (.qEmpty st)
  bias_gate : ∀ {g k e} {st : Fin 2} {tx c : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    At X g k e → e.kind = .arrive ((Mb.biasFull st).loc L (cta L g)) tx c rel sc →
    arrs L X g k (.biasFull st) < polls L X g k (.biasEmpty st)
  /-- A loader lane's `n`-th arrive-on on slot `j` follows its `n + 1`-th successful K/V-empty
  poll of the slot. -/
  kv_gate : ∀ {g k e} {j : Fin 3} {noinc : Bool}, g < L.threads → At X g k e →
    e.kind = .asyncArrive ((Mb.kvFull j).loc L (cta L g)) noinc →
    arriveOns L X g k (.kvFull j) < polls L X g k (.kvEmpty j)
  /-- The tensor copies of an object follow its arrival: at most `copiesPerArrive` per arrival. -/
  copy_after : ∀ {g k e a} {sp : TensorCopy.Spec} {b : Mb}, g < L.threads → At X g k e →
    e.kind = .tensorIssue a sp → sp.mbar = b.loc L (cta L g) →
    issues L X g k b + 1 ≤ b.copiesPerArrive * arrs L X g k b
  /-- The `n`-th packet of a loader lane (its copies between two arrive-ons) writes slot
  `n % 3` of the K/V ring: every `cp.async` of the lane writes inside the slot of its next
  arrive-on. -/
  kv_dst : ∀ {g k e} {s : AsyncCopy.Spec}, g < L.threads → IsLd L g → At X g k e →
    e.kind = .copy s → ∀ l, s.dst.Covers l →
      Sh.Contains L (cta L g) (.kv ⟨(arriveOns L X g k (.kvFull 0) + arriveOns L X g k (.kvFull 1)
        + arriveOns L X g k (.kvFull 2)) % 3, Nat.mod_lt _ (by decide)⟩) l
  /-- A loader lane exits only after draining: its successful K/V-empty polls exceed its
  arrive-ons on every slot (`Life/KV` of the old tree), and warp 14 has re-polled both Q-empty
  objects (`Life/Q`). -/
  exit_kv : ∀ {g k pc} {j : Fin 3}, g < L.threads → IsLd L g → At X g k ⟨pc, .exit⟩ →
    arriveOns L X g k (.kvFull j) < polls L X g k (.kvEmpty j)
  exit_q : ∀ {g k pc} {st : Fin 2}, g < L.threads → warp L g = 14 → At X g k ⟨pc, .exit⟩ →
    0 < issues L X g k (.qFull st) → 1 ≤ polls L X g k (.qEmpty 0) ∧ 2 ≤ polls L X g k (.qEmpty 1)
  /-- Every `cp.async` before an exit is closed by a later arrive-on (its packet's) before it. -/
  copy_arrive : ∀ {g k j pc pcx} {s : AsyncCopy.Spec}, g < L.threads →
    At X g k ⟨pc, .copy s⟩ → At X g j ⟨pcx, .exit⟩ →
    ∃ i, k < i ∧ i < j ∧ ∃ pci l noinc, At X g i ⟨pci, .asyncArrive l noinc⟩
  /-- Each Q stage is filled once (two copies). -/
  q_once : ∀ {g k pc a} {sp : TensorCopy.Spec} {st : Fin 2}, g < L.threads →
    At X g k ⟨pc, .tensorIssue a sp⟩ → sp.mbar = (Mb.qFull st).loc L (cta L g) →
    issues L X g k (.qFull st) < 2
  /-- The `n`-th Q copy of a stage writes box `n` of the stage. -/
  q_box : ∀ {g k pc a x y z l} {sp : TensorCopy.Spec} {st : Fin 2}, g < L.threads →
    At X g k ⟨pc, .tensorIssue a sp⟩ → sp.mbar = (Mb.qFull st).loc L (cta L g) →
    TensorCopy.writeLoc sp x y z = some l →
    (qBoxLoc L (cta L g) st.val (issues L X g k (.qFull st))).addr ≤ l.addr ∧
      l.addr < (qBoxLoc L (cta L g) st.val (issues L X g k (.qFull st))).addr + 16384
  /-- Tensor loads write their issuer's CTA. -/
  tma_cta : ∀ {g k pc a x y z l} {sp : TensorCopy.Spec}, g < L.threads →
    At X g k ⟨pc, .tensorIssue a sp⟩ → TensorCopy.writeLoc sp x y z = some l → l.cta = cta L g
  /-- One copy of a packet writes each byte of the slot (one lane per row chunk). -/
  kv_unique : ∀ {y y' jc jc' pc pc' l} {sp sp' : AsyncCopy.Spec}, y < L.threads →
    y' < L.threads → IsLd L y → IsLd L y' → cta L y = cta L y' →
    At X y jc ⟨pc, .copy sp⟩ → At X y' jc' ⟨pc', .copy sp'⟩ →
    kvPackets L X y jc = kvPackets L X y' jc' → sp.dst.Covers l → sp'.dst.Covers l →
    (y, jc) = (y', jc')
  /-- Every tensor copy moves a 16384-byte box. -/
  tma_bytes : ∀ {g k e a} {sp : TensorCopy.Spec}, g < L.threads → At X g k e →
    e.kind = .tensorIssue a sp → TensorTransfer.bytes sp.descriptor = 16384
  /-- Each K/V arrive-on tracks a copy made after the slot's empty poll of the packet. -/
  kv_copy : ∀ {g k e} {j : Fin 3} {noinc : Bool}, g < L.threads → At X g k e →
    e.kind = .asyncArrive ((Mb.kvFull j).loc L (cta L g)) noinc →
    ∃ i < k, ∃ pc s, At X g i ⟨pc, .copy s⟩ ∧
      arriveOns L X g k (.kvFull j) < polls L X g i (.kvEmpty j)
  /-- Two distinct `cp.async` of one lane in one async group write disjoint bytes. -/
  no_overlap : ∀ {g i j} {s s' : AsyncCopy.Spec}, g < L.threads → i ≠ j →
    SameAsyncGroup X (g, i) (g, j) → X.Copy (g, i) s → X.Copy (g, j) s' → ¬ s.dst.Overlap s'.dst
  /-- Warp 14 polls each Q-empty / Bias-empty object in step with the producing lane's
  arrivals on the matching full object (warp-collective elections between the polls). -/
  lock_q : ∀ {g h} {st : Fin 2}, g < L.threads → h < L.threads → cta L g = cta L h →
    warp L h = 14 →
    arrs L X g (X.tr g).length (.qFull st) ≤ polls L X h (X.tr h).length (.qEmpty st)
  lock_bias : ∀ {g h} {st : Fin 2}, g < L.threads → h < L.threads → cta L g = cta L h →
    warp L h = 14 →
    arrs L X g (X.tr g).length (.biasFull st) ≤ polls L X h (X.tr h).length (.biasEmpty st)

/-- **The MMA warp's gates and Tensor Memory writes** (warp 12). **[verify]** -/
structure MmaFacts (L : Launch) (X : Execution) : Prop where
  /-- The Q-empty and K/V-empty commits release what the lane has acquired. -/
  q_release : ∀ {g k e} {sp : TcCommit.Spec} {st : Fin 2}, g < L.threads → At X g k e →
    e.kind = .tc (.commit sp) → sp.mbar = (Mb.qEmpty st).loc L (cta L g) →
    commits L X g k (.qEmpty st) < polls L X g k (.qFull st)
  kv_release : ∀ {g k e} {sp : TcCommit.Spec} {j : Fin 3}, g < L.threads → At X g k e →
    e.kind = .tc (.commit sp) → sp.mbar = (Mb.kvEmpty j).loc L (cta L g) →
    commits L X g k (.kvEmpty j) < polls L X g k (.kvFull j)
  /-- Every MMA of warp 12 is the QK MMA `j` of score tile `u` of a stage (`Tm.Qk`) or its PV
  MMA `j` (`Tm.Pv`), with their operands, accumulation flags and the polls and commits they
  follow (`Lib/Tmem.lean`). -/
  mma : ∀ {g k e}, g < L.threads → IsMma L g → At X g k e → isMmaEv e = true →
    ∃ st < 2, ∃ u, ∃ j : Fin 8, Tm.Qk L X g k st u j ∨ Tm.Pv L X g k st u j
  /-- The `u`-th S-full commit of a stage follows the eight QK MMAs of tile `u`. -/
  s_commit : ∀ {g k e} {sp : TcCommit.Spec} {st : Fin 2}, g < L.threads → At X g k e →
    e.kind = .tc (.commit sp) → sp.mbar = (Mb.sFull st).loc L (cta L g) →
    ∀ j : Fin 8, ∃ i < k, Tm.Qk L X g i st.val (commits L X g k (.sFull st)) j
  /-- The O-full commit of a stage is the lane's only one, after every PV MMA of the stage. -/
  o_commit : ∀ {g k e} {sp : TcCommit.Spec} {st : Fin 2}, g < L.threads → At X g k e →
    e.kind = .tc (.commit sp) → sp.mbar = (Mb.oFull st).loc L (cta L g) →
    commits L X g k (.oFull st) = 0 ∧
      ∀ i u (j : Fin 8), Tm.Pv L X g i st.val u j → i < k
  /-- Only one lane of warp 12 issues `tcgen05` MMAs and commits; no `tcgen05.cp`/`shift`. -/
  one_lane : ∀ {g h i j e f}, g < L.threads → h < L.threads → IsMma L g → IsMma L h →
    cta L g = cta L h → At X g i e → At X h j f → isMmaEv e = true → isMmaEv f = true → g = h
  no_cp : ∀ {g k e} (c : TcCopy.Spec), g < L.threads → At X g k e → e.kind ≠ .tc (.cp c)
  no_shift : ∀ {g k e} (s : TcShift.Spec), g < L.threads → At X g k e → e.kind ≠ .tc (.shift s)
  /-- The lane's Tensor Memory resource operations: one allocation of 512 columns, one
  relinquish and one deallocation of column 0, in that order (`Tmem1Facts` of
  `Lemmas.Hw.Tmem.Tmem1Protocol`). -/
  tmem_ops : ∀ {g k e grp dst} {r : Tmem.Request}, g < L.threads → At X g k e →
    e.kind = .tc (.resource grp dst r) → IsMma L g
  /-- The resource operations of warp 12 in the shape of `Tmem.One.Tmem1Facts`: group one, the
  `n`-th operation of a lane has shape `n`, a deallocation frees column 0, and a lane of warp 12
  exits after its three operations. -/
  tmem1 : Tmem.One.Tmem1Ops L X 12
  /-- A lane of warp 12 exits after its three resource operations (`Tmem1Facts.exit`). The
  deallocated column (`Tmem1Facts.dealloc`) is a memory fact (`Protocol.tmem1Facts`). -/
  tmem_exit : ∀ {g k pc}, g < L.threads → IsMma L g → At X g k ⟨pc, .exit⟩ →
    Tmem.Pair.tmemOps (pre X g k) = 3
  /-- The stage-0 O-full commit follows every MMA of its CTA, in its own lane. -/
  o0_last : ∀ {g k e} {sp : TcCommit.Spec}, g < L.threads → At X g k e →
    e.kind = .tc (.commit sp) → sp.mbar = (Mb.oFull 0).loc L (cta L g) → ∀ {h j f},
    h < L.threads → cta L h = cta L g → At X h j f → isMmaEv f = true → h = g ∧ j < k
  /-- Every MMA lane polls each Q-full / K/V-full object in step with the committing lane's
  releases (warp-collective elections between the polls). -/
  lock_q : ∀ {g h} {st : Fin 2}, g < L.threads → h < L.threads → cta L g = cta L h → IsMma L h →
    commits L X g (X.tr g).length (.qEmpty st) ≤ polls L X h (X.tr h).length (.qFull st)
  lock_kv : ∀ {g h} {j : Fin 3}, g < L.threads → h < L.threads → cta L g = cta L h →
    IsMma L h →
    commits L X g (X.tr g).length (.kvEmpty j) ≤ polls L X h (X.tr h).length (.kvFull j)
  /-- The MMA-issuing lane is warp 12's election winner. -/
  mma_elected : ∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true →
    ∃ j < k, ∃ pc inst, At X g j ⟨pc, .elect 4294967295 inst (lane L g)⟩
  /-- Every O-full commit of either stage follows every MMA of its CTA, in its own lane. -/
  o_last : ∀ {g k e} {sp : TcCommit.Spec} {st : Fin 2}, g < L.threads → At X g k e →
    e.kind = .tc (.commit sp) → sp.mbar = (Mb.oFull st).loc L (cta L g) →
    ∀ {h j f}, h < L.threads → cta L h = cta L g → At X h j f → isMmaEv f = true → h = g ∧ j < k
  /-- QK step `j ≠ 0` of a tile directly follows step `j - 1` of the tile. -/
  qk_prev : ∀ {g k st u : Nat} {j : Fin 8}, Tm.Qk L X g k st u j → j ≠ 0 →
    ∃ i, k = i + 1 ∧ ∃ j' : Fin 8, j'.val + 1 = j.val ∧ Tm.Qk L X g i st u j'
  /-- The commit of a stage's S-full object follows QK step 7 of its tile, with an election
  between them. -/
  qk_commit : ∀ {g k st : Nat} {s : TcCommit.Spec}, st < 2 → X.Commit (g, k) s →
    s.mbar = Tm.sFull L (g / L.block) st →
    ∃ i, k = i + 2 ∧ Tm.Qk L X g i st (Tm.sCommits L X g st k) 7 ∧
      ∃ pc mk inst ld, X.get (g, i + 1) = some ⟨pc, .elect mk inst ld⟩
  /-- PV step `0` of a tile follows an election directly; a later step follows the step before,
  with only polls between them. -/
  pv_prev : ∀ {g k st u : Nat} {j : Fin 8}, Tm.Pv L X g k st u j →
    (j = 0 ∧ ∃ i pc mk inst ld, k = i + 1 ∧ X.get (g, i) = some ⟨pc, .elect mk inst ld⟩) ∨
      ∃ i j', i < k ∧ j'.val + 1 = j.val ∧ Tm.Pv L X g i st u j' ∧
        ∀ i', i < i' → i' < k → ∃ pc l q ok acq sc, X.get (g, i') = some ⟨pc, .wait l q ok acq sc⟩
  /-- An MMA or commit after the lane's poll of tile `v` of a stage's P-full object follows PV
  step 0 of tile `v`. -/
  pv_before : ∀ {g K pc st v : Nat} {k : TcKind}, st < 2 → warp L g = 12 →
    X.get (g, K) = some ⟨pc, .tc k⟩ →
    ((∃ d s acc mask, k = .mma d s acc mask) ∨ ∃ s, k = .commit s) →
    v + 1 ≤ Tm.pPolls L X g st K → ∃ i, i ≤ K ∧ Tm.Pv L X g i st v 0
  /-- A PV step is followed by the next step of its tile before every later MMA or commit. -/
  pv_next : ∀ {g i K pcK st u : Nat} {kK : TcKind} {j j' : Fin 8}, Tm.Pv L X g i st u j →
    j.val + 1 = j'.val → i < K → X.get (g, K) = some ⟨pcK, .tc kK⟩ →
    ((∃ d s acc mask, kK = .mma d s acc mask) ∨ ∃ s, kK = .commit s) →
    ∃ i', i < i' ∧ i' ≤ K ∧ Tm.Pv L X g i' st u j'
  /-- The PV steps of a tile are issued in order. -/
  pv_order : ∀ {g k k' st u : Nat} {j j' : Fin 8}, Tm.Pv L X g k st u j →
    Tm.Pv L X g k' st u j' → k < k' → j.val < j'.val
  /-- Only warp 12 issues MMAs. -/
  mma_role : ∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true → IsMma L g
  /-- One lane of a CTA issues its MMAs and makes its commits. -/
  tc_one : ∀ {i i' : EvId}, Tmem.Access.IsMma X i →
    (Tmem.Access.IsMma X i' ∨ ∃ s, X.Commit i' s) →
    i.1 / L.block = i'.1 / L.block → i.1 = i'.1
  /-- An accumulating QK MMA follows a QK MMA of its tile writing the cell. -/
  qk_acc : ∀ {i : EvId} {d : Nat} {s : TcMma.OperandSpec} {mask : List Nat}
    {cell : TcMma.Cell} {st : Nat}, st < 2 → X.MmaIssue i d s true mask → X.MmaCell i cell →
    Tm.InS st cell →
    ∃ k < i.2, X.MmaCell (i.1, k) cell ∧ Tm.sCommits L X i.1 st k = Tm.sCommits L X i.1 st i.2
  /-- An accumulating PV MMA follows a PV MMA of its tile or the tile before writing the cell. -/
  pv_acc : ∀ {i : EvId} {d : Nat} {s : TcMma.OperandSpec} {mask : List Nat}
    {cell : TcMma.Cell} {st : Nat}, X.MmaIssue i d s true mask → X.MmaCell i cell → Tm.InO st cell →
    ∃ k < i.2, X.MmaCell (i.1, k) cell ∧ Tm.pPolls L X i.1 st i.2 ≤ Tm.pPolls L X i.1 st k + 1
  /-- The `u`-th S-full commit of a stage follows an election at which every MMA lane of the CTA
  has made `u` P-full and second-P polls of the stage (old `mma_s_commit`). -/
  s_route : ∀ {g k e} {sp : TcCommit.Spec} {st : Fin 2}, g < L.threads → At X g k e →
    e.kind = .tc (.commit sp) → sp.mbar = (Mb.sFull st).loc L (cta L g) →
    ∃ j < k, ∃ pc inst ld, At X g j ⟨pc, .elect 4294967295 inst ld⟩ ∧
      ∀ y e' pc' inst' ld', y < L.threads → cta L y = cta L g → IsMma L y →
        At X y e' ⟨pc', .elect 4294967295 inst' ld'⟩ →
        (pre X y e').countP isElect = (pre X g j).countP isElect →
        commits L X g k (.sFull st) ≤ polls L X y e' (.pFull st) ∧
        commits L X g k (.sFull st) ≤ polls L X y e' (.p2Full st)
  /-- The O-full commit of a stage follows an election at which every MMA lane of the CTA has
  made all its P-full polls of the stage (old `mma_o_commit`). -/
  o_route : ∀ {g k e} {sp : TcCommit.Spec} {st : Fin 2}, g < L.threads → At X g k e →
    e.kind = .tc (.commit sp) → sp.mbar = (Mb.oFull st).loc L (cta L g) →
    ∃ j < k, ∃ pc inst ld, At X g j ⟨pc, .elect 4294967295 inst ld⟩ ∧
      ∀ y e' pc' inst' ld', y < L.threads → cta L y = cta L g → IsMma L y →
        At X y e' ⟨pc', .elect 4294967295 inst' ld'⟩ →
        (pre X y e').countP isElect = (pre X g j).countP isElect →
        polls L X y e' (.pFull st) = polls L X y (X.tr y).length (.pFull st)
  /-- An allocation writes its result to the CTA's allocation word. -/
  alloc_dst : ∀ {g k pc grp dst n}, g < L.threads →
    At X g k ⟨pc, .tc (.resource grp dst (.alloc n))⟩ → dst = some (wordLoc L (cta L g))
  /-- Lane 0's event after its allocation is the allocation's result store. -/
  alloc_store : ∀ {g j pc grp dst n}, g < L.threads → lane L g = 0 →
    At X g j ⟨pc, .tc (.resource grp (some dst) (.alloc n))⟩ → j + 1 < (X.tr g).length →
    ∃ bs, At X g (j + 1) ⟨pc, .wr { loc := dst, size := 4 } bs⟩
  /-- A deallocation frees the column its lane read from the allocation word after its
  allocation. -/
  dealloc_word : ∀ {g k pc grp dst a n}, g < L.threads →
    At X g k ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩ →
    ∃ j r pcj pcr grp' nn ra bs, j < r ∧ r < k ∧
      At X g j ⟨pcj, .tc (.resource grp' (some (wordLoc L (cta L g))) (.alloc nn))⟩ ∧
      At X g r ⟨pcr, .rd ra bs⟩ ∧ ra.loc = wordLoc L (cta L g) ∧ ra.size = 4 ∧
      ∀ col, bs = (colBytes col).map some → a = col % 2 ^ 32
  /-- A lane of warp 12 allocates before its first barrier-2 event. -/
  alloc_bar : ∀ {g i pc cnt md}, g < L.threads → IsMma L g →
    At X g i ⟨pc, .bar barTmem cnt md⟩ →
    ∃ j < i, ∃ pc' grp dst n, At X g j ⟨pc', .tc (.resource grp dst (.alloc n))⟩ ∧
      bars X g j barTmem = 0
  /-- A deallocation follows two barrier-2 events of its lane. -/
  dealloc_bar : ∀ {g k pc grp dst a n}, g < L.threads →
    At X g k ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩ → 2 ≤ bars X g k barTmem
  /-- An MMA follows a barrier-2 event of its lane. -/
  mma_bar : ∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true → 1 ≤ bars X g k barTmem

/-- **The softmax warps' gates and Tensor Memory accesses** (warps 0-7, stage `softStage`).
**[verify]** -/
structure SoftFacts (L : Launch) (X : Execution) : Prop where
  /-- A softmax lane's `u`-th P-full arrival (and second-P arrival) closes the round of its `u+1`-th
  successful S-full poll. -/
  p_gate : ∀ {g k e} {st : Fin 2} {tx c : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    IsSoft L g → At X g k e → e.kind = .arrive ((Mb.pFull st).loc L (cta L g)) tx c rel sc →
    arrs L X g k (.pFull st) + 1 = polls L X g k (.sFull st)
  p2_gate : ∀ {g k e} {st : Fin 2} {tx c : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    At X g k e → e.kind = .arrive ((Mb.p2Full st).loc L (cta L g)) tx c rel sc →
    arrs L X g k (.p2Full st) + 1 = polls L X g k (.sFull st)
  bias_gate : ∀ {g k e} {st : Fin 2} {tx c : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    At X g k e → e.kind = .arrive ((Mb.biasEmpty st).loc L (cta L g)) tx c rel sc →
    arrs L X g k (.biasEmpty st) < polls L X g k (.biasFull st) ∧ lane L g = 0
  /-- Score loads read the stage's scores, after a successful S-full poll of the round; a
  `wait::ld` follows each load before the lane's next P-full arrival. -/
  ld : ∀ {g k a vals}, g < L.threads → IsSoft L g → X.TLd (g, k) a vals .s32x32b →
    1 ≤ polls L X g k (.sFull ⟨softStage L g % 2, Nat.mod_lt _ (by decide)⟩) ∧
    ∀ j < vals.length, Tm.InS (softStage L g) (tcDataCell32 L g a j)
  /-- Probability stores write the stage's probability columns: all low or all high columns. -/
  st : ∀ {g k a vals}, g < L.threads → IsSoft L g → X.TSt (g, k) a vals .s32x32b →
    (∀ j < vals.length, Tm.InP (softStage L g) (tcDataCell32 L g a j)) ∧
    ((∀ j < vals.length, ¬ Tm.InPHigh (softStage L g) (tcDataCell32 L g a j)) ∨
      ∀ j < vals.length, Tm.InPHigh (softStage L g) (tcDataCell32 L g a j))
  /-- A store's `wait::st` precedes the lane's next non-`tcgen05` event after the store. -/
  st_wait : ∀ {g k a vals}, g < L.threads → IsSoft L g → X.TSt (g, k) a vals .s32x32b →
    ∀ f, Tm.NonTcAfter X g k f → ∃ w pc, k < w ∧ w < f ∧ At X g w ⟨pc, .tc .waitSt⟩
  /-- The statistics stores of round `u` (`u` = the lane's statistics-barrier arrivals) follow
  its `u`-th successful credit poll. -/
  stat_wr : ∀ {g k e} {a : Acc} {bs : List Byte}, g < L.threads → IsSoft L g → At X g k e →
    e.kind = .wr a bs → Sh.Contains L (cta L g) .stats a.loc ∧
      bars X g k (statId (softStage L g) (warp L g % 4)) ≤ polls L X g k
        (.credit ⟨softStage L g % 2, Nat.mod_lt _ (by decide)⟩) + 1
  /-- Shared reads are Bias reads of the stage's Bias buffer after a successful Bias-full poll. -/
  bias_rd : ∀ {g k e} {a : Acc} {bs : List (Option Byte)}, g < L.threads → IsSoft L g →
    At X g k e → e.kind = .rd a bs → a.loc.space = .shared →
    ∃ st : Fin 2, Sh.Contains L (cta L g) (.bias st) a.loc ∧
      arrs L X g k (.biasEmpty st) < polls L X g k (.biasFull st)
  /-- A score load's `wait::ld` precedes the lane's next barrier-2 event (in a first or Bias
  round it is delayed past the Bias poll, reads, fence and stage barrier). -/
  ld_wait : ∀ {g k a vals}, g < L.threads → IsSoft L g → X.TLd (g, k) a vals .s32x32b →
    ∀ f pc cnt md, k < f → At X g f ⟨pc, .bar barTmem cnt md⟩ →
    ∃ w pc', k < w ∧ w < f ∧ At X g w ⟨pc', .tc .waitLd⟩
  /-- The lanes of a softmax warp poll each Bias-full object in step with lane 0's Bias-empty
  arrivals (the stage barrier between them). -/
  lock_bias : ∀ {g h} {st : Fin 2}, g < L.threads → h < L.threads → cta L g = cta L h →
    warp L g = warp L h → IsSoft L h →
    arrs L X g (X.tr g).length (.biasEmpty st) ≤ polls L X h (X.tr h).length (.biasFull st)
  /-- Lane 0 of a softmax warp that exits has polled every Bias load of its stage (both counts
  are the tile's Bias rounds). -/
  exit_bias : ∀ {g k pc y}, g < L.threads → IsSoft L g → lane L g = 0 → At X g k ⟨pc, .exit⟩ →
    y < L.threads → warp L y = 14 → cta L y = cta L g →
    arrs L X y (X.tr y).length (.biasFull ⟨softStage L g % 2, Nat.mod_lt _ (by decide)⟩) ≤
      polls L X g k (.biasFull ⟨softStage L g % 2, Nat.mod_lt _ (by decide)⟩)
  /-- A statistics store follows the round's credit poll (one credit poll before the rounds and
  one at the end of each round). -/
  stat_wr_poll : ∀ {h i pc a bs}, h < L.threads → IsSoft L h →
    At X h i ⟨pc, .wr a bs⟩ → StatWrAt L h a →
    polls L X h i (.credit ⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩) =
      bars X h i (statId (softStage L h) (warp L h % 4)) + 1
  /-- A softmax lane's warp barriers have the full mask. -/
  wb_full : ∀ {g b mask inst}, g < L.threads → warp L g < 8 →
    X.WarpBar (g, b) mask inst → mask = 4294967295
  /-- The second-P arrival of tile `u` follows the lane's warp barrier of tile `u`. -/
  p2_wb : ∀ {g k pc tx cnt rel sc} {st : Fin 2}, g < L.threads → warp L g < 8 →
    At X g k ⟨pc, .arrive ((Mb.p2Full st).loc L (cta L g)) tx cnt rel sc⟩ →
    ∃ b < k, ∃ mask inst, X.WarpBar (g, b) mask inst ∧ warpBars X g b = arrs L X g k (.p2Full st)
  /-- A high-P store of tile `u` comes after `u` warp barriers. -/
  st_wb : ∀ {g i a} {vals : List Value}, g < L.threads → warp L g < 8 →
    X.TSt (g, i) a vals .s32x32b → (∀ j < vals.length, Tm.InPHigh (warp L g / 4)
      (tcDataCell32 L g a j)) → warpBars X g i + 1 = Tm.sPolls L X g (warp L g / 4) i
  /-- A statistics arrival of ordinal `u ≥ 1` follows the lane's word-0 store of the same
  ordinal (a round's factor, or the row sum before the final arrival). -/
  stat_stored : ∀ {h i pc cnt md}, h < L.threads → IsSoft L h →
    At X h i ⟨pc, .bar (statId (softStage L h) (warp L h % 4)) cnt md⟩ →
    1 ≤ bars X h i (statId (softStage L h) (warp L h % 4)) →
    ∃ k < i, ∃ pc' a bs, At X h k ⟨pc', .wr a bs⟩ ∧
      a.loc = statLoc L (cta L h) (softStage L h) (row L h) 0 ∧
      bars X h k (statId (softStage L h) (warp L h % 4)) =
        bars X h i (statId (softStage L h) (warp L h % 4))
  /-- A score load of tile `u` reads its row of its stage's scores, after `u + 1` S-full polls
  and `u` P-full arrivals; a `wait::ld` comes between it and the lane's later P-full arrivals. -/
  ld_round : ∀ {h i a : Nat} {vals : List Value}, h < L.threads → warp L h < 8 →
    X.TLd (h, i) a vals .s32x32b →
      (∀ j < vals.length, Tm.InS (warp L h / 4) (tcDataCell32 L h a j)) ∧
      (∀ e ev, i < e → X.get (h, e) = some ev →
        arrivesOn (Tm.pFull L (h / L.block) (warp L h / 4)) ev = true →
        ∃ w pc, i < w ∧ w < e ∧ X.get (h, w) = some ⟨pc, .tc .waitLd⟩) ∧
      Tm.pArr L X h (warp L h / 4) i + 1 = Tm.sPolls L X h (warp L h / 4) i
  /-- A probability store of tile `u`: its stage's probability columns, all below or all from
  column `112`, the low ones before the tile's P-full arrival; a `wait::st` of the tile follows
  it before every later non-`tcgen05` event. -/
  st_round : ∀ {h i a : Nat} {vals : List Value}, h < L.threads → warp L h < 8 →
    X.TSt (h, i) a vals .s32x32b →
      (∀ j < vals.length, Tm.InP (warp L h / 4) (tcDataCell32 L h a j)) ∧
      ((∀ j < vals.length, ¬ Tm.InPHigh (warp L h / 4) (tcDataCell32 L h a j)) ∨
        ∀ j < vals.length, Tm.InPHigh (warp L h / 4) (tcDataCell32 L h a j)) ∧
      1 ≤ Tm.sPolls L X h (warp L h / 4) i ∧
      ((∀ j < vals.length, Tm.InPHigh (warp L h / 4) (tcDataCell32 L h a j)) ∨
        Tm.pArr L X h (warp L h / 4) i + 1 = Tm.sPolls L X h (warp L h / 4) i) ∧
      ∀ e, Tm.NonTcAfter X h i e →
      ∃ w pc, i < w ∧ w < e ∧ X.get (h, w) = some ⟨pc, .tc .waitSt⟩ ∧
        Tm.sPolls L X h (warp L h / 4) w = Tm.sPolls L X h (warp L h / 4) i
  /-- The lane's loads of a tile come before its stores of the tile. -/
  ld_st : ∀ {h i i' a a' : Nat} {vals vals' : List Value}, h < L.threads →
    warp L h < 8 → X.TLd (h, i) a vals .s32x32b → X.TSt (h, i') a' vals' .s32x32b →
    Tm.sPolls L X h (warp L h / 4) i = Tm.sPolls L X h (warp L h / 4) i' → i < i'
  /-- The lane stores each cell once per tile. -/
  st_one : ∀ {h i i' a a' j j' : Nat} {vals vals' : List Value}, h < L.threads →
    warp L h < 8 → X.TSt (h, i) a vals .s32x32b → X.TSt (h, i') a' vals' .s32x32b →
    j < vals.length → j' < vals'.length → tcDataCell32 L h a j = tcDataCell32 L h a' j' →
    Tm.sPolls L X h (warp L h / 4) i = Tm.sPolls L X h (warp L h / 4) i' → i = i'
  /-- The probabilities below column `112` of the lane's row are stored before its P-full arrival
  of the tile. -/
  low : ∀ {h e pc tx cnt col : Nat} {rel : Bool} {sc : MbarScope},
    warp L h < 8 → X.get (h, e) = some ⟨pc,
      .arrive (Tm.pFull L (h / L.block) (warp L h / 4)) tx cnt rel sc⟩ →
    Tm.InP (warp L h / 4) (tcDataCell32 L h 0 col) →
    ¬ Tm.InPHigh (warp L h / 4) (tcDataCell32 L h 0 col) →
    ∃ k a j, ∃ vals : List Value, k < e ∧ X.TSt (h, k) a vals .s32x32b ∧ j < vals.length ∧
      tcDataCell32 L h a j = tcDataCell32 L h 0 col ∧
      Tm.sPolls L X h (warp L h / 4) k = Tm.pArr L X h (warp L h / 4) e + 1
  /-- The probabilities from column `112` of the lane's row are stored before its warp barrier of
  the tile. -/
  high : ∀ {h b mask inst col : Nat}, warp L h < 8 →
    X.WarpBar (h, b) mask inst → Tm.InP (warp L h / 4) (tcDataCell32 L h 0 col) →
    Tm.InPHigh (warp L h / 4) (tcDataCell32 L h 0 col) →
    ∃ k a j, ∃ vals : List Value, k < b ∧ X.TSt (h, k) a vals .s32x32b ∧ j < vals.length ∧
      tcDataCell32 L h a j = tcDataCell32 L h 0 col ∧
      Tm.sPolls L X h (warp L h / 4) k = warpBars X h b + 1
  /-- The lane's `u`-th statistics arrival follows its `u + 1`-th successful credit poll (one
  credit poll before the rounds, one at the end of each round; old `soft_bar`). -/
  stat_bar : ∀ {g k pc id cnt md}, g < L.threads → IsSoft L g →
    At X g k ⟨pc, .bar id cnt md⟩ → id = statId (softStage L g) (warp L g % 4) →
    bars X g k id + 1 = polls L X g k (.credit ⟨softStage L g % 2, Nat.mod_lt _ (by decide)⟩)
  /-- A round's statistics arrival follows the round's S-full poll; the final one (after the row
  maximum store) follows all of them. -/
  stat_arrive : ∀ {g k pc id cnt md}, g < L.threads → IsSoft L g →
    At X g k ⟨pc, .bar id cnt md⟩ → id = statId (softStage L g) (warp L g % 4) →
    polls L X g k (.sFull ⟨softStage L g % 2, Nat.mod_lt _ (by decide)⟩) = bars X g k id + 1 ∨
      (polls L X g k (.sFull ⟨softStage L g % 2, Nat.mod_lt _ (by decide)⟩) = bars X g k id ∧
        ∃ i < k, ∃ pc' a bs, At X g i ⟨pc', .wr a bs⟩ ∧
          a.loc = statLoc L (cta L g) (softStage L g) (row L g) 1)
  /-- A softmax lane that exits has made at least the statistics syncs of its correction
  partner (both make one per round and a final one). -/
  exit_stat : ∀ {g k pc y}, g < L.threads → IsSoft L g → At X g k ⟨pc, .exit⟩ → y < L.threads →
    IsCorr L y → cta L y = cta L g → warp L y - 8 = warp L g % 4 →
    bars X y (X.tr y).length (statId (softStage L g) (warp L g % 4)) ≤
      bars X g k (statId (softStage L g) (warp L g % 4))

/-- **The correction warps' gates and accesses** (warps 8-11). **[verify]** -/
structure CorrFacts (L : Launch) (X : Execution) : Prop where
  /-- The accumulator stores of a stage, with their waits before later non-TMEM events. -/
  st : ∀ {g k a vals}, g < L.threads → IsCorr L g → X.TSt (g, k) a vals .s32x32b →
    ∃ st < 2, (∀ j < vals.length, Tm.InO st (tcDataCell32 L g a j)) ∧
      ∀ f, Tm.NonTcAfter X g k f → ∃ w pc, k < w ∧ w < f ∧ At X g w ⟨pc, .tc .waitSt⟩
  /-- The ready arrival of stage `st` follows a successful free poll (staging free). -/
  ready_gate : ∀ {g k e} {st : Fin 2} {tx c : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    At X g k e → e.kind = .arrive ((Mb.ready st).loc L (cta L g)) tx c rel sc →
    arrs L X g k (.ready st) < polls L X g k (.free st)
  /-- A credit arrival of stage `st` follows the lane's statistics-barrier sync of the round. -/
  credit_gate : ∀ {g k e} {st : Fin 2} {tx c : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    At X g k e → e.kind = .arrive ((Mb.credit st).loc L (cta L g)) tx c rel sc →
    arrs L X g k (.credit st) < bars X g k (statId st (warp L g - 8))
  /-- Shared accesses: reads of the statistics words, writes of the staging buffer of a stage
  after its free poll and before its ready arrival, and fences. -/
  stat_rd : ∀ {g k e} {a : Acc} {bs : List (Option Byte)}, g < L.threads → IsCorr L g →
    At X g k e → e.kind = .rd a bs → a.loc.space = .shared → Sh.Contains L (cta L g) .stats a.loc
  stage_wr : ∀ {g k e} {a : Acc} {bs : List Byte}, g < L.threads → IsCorr L g → At X g k e →
    e.kind = .wr a bs → a.loc.space = .shared →
    ∃ st : Fin 2, Sh.Contains L (cta L g) (.staging st) a.loc ∧
      arrs L X g k (.ready st) < polls L X g k (.free st) ∧
      polls L X g k (.oFull st) = 1
  /-- Global writes are the LSE words. -/
  lse_wr : ∀ {g k e} {a : Acc} {bs : List Byte}, g < L.threads → IsCorr L g → At X g k e →
    e.kind = .wr a bs → a.loc.space = .global → a.size = 4
  /-- An accumulator load of P-full arrival count `q ≥ 1`; its `wait::ld` is the next event. -/
  ld_round : ∀ {h i a : Nat} {vals : List Value}, h < L.threads → 8 ≤ warp L h →
    warp L h < 12 → X.TLd (h, i) a vals .s32x32b → ∃ st < 2,
      (∀ j < vals.length, Tm.InO st (tcDataCell32 L h a j)) ∧
      (∀ e, Tm.NonTcAfter X h i e → ∃ pc, X.get (h, i + 1) = some ⟨pc, .tc .waitLd⟩) ∧
      1 ≤ Tm.pArr L X h st i
  /-- An accumulator store of P-full arrival count `q ≥ 1`; a `wait::st` of the same count
  follows it before every later non-`tcgen05` event. -/
  st_round : ∀ {h i a : Nat} {vals : List Value}, h < L.threads → 8 ≤ warp L h →
    warp L h < 12 → X.TSt (h, i) a vals .s32x32b → ∃ st < 2,
      (∀ j < vals.length, Tm.InO st (tcDataCell32 L h a j)) ∧ 1 ≤ Tm.pArr L X h st i ∧
      ∀ e, Tm.NonTcAfter X h i e →
        ∃ w pc, i < w ∧ w < e ∧ X.get (h, w) = some ⟨pc, .tc .waitSt⟩ ∧
          Tm.pArr L X h st w = Tm.pArr L X h st i
  /-- A load of a cell comes before the store of the cell of the same count. -/
  ld_st : ∀ {h i i' a a' j j' st : Nat} {vals vals' : List Value}, h < L.threads →
    8 ≤ warp L h → warp L h < 12 → X.TLd (h, i) a vals .s32x32b →
    X.TSt (h, i') a' vals' .s32x32b →
    j < vals.length → j' < vals'.length → tcDataCell32 L h a j = tcDataCell32 L h a' j' →
    Tm.InO st (tcDataCell32 L h a j) → Tm.pArr L X h st i = Tm.pArr L X h st i' → i < i'
  /-- The lane stores each cell once per count. -/
  st_one : ∀ {h i i' a a' j j' st : Nat} {vals vals' : List Value}, h < L.threads →
    8 ≤ warp L h → warp L h < 12 → X.TSt (h, i) a vals .s32x32b →
    X.TSt (h, i') a' vals' .s32x32b →
    j < vals.length → j' < vals'.length → tcDataCell32 L h a j = tcDataCell32 L h a' j' →
    Tm.InO st (tcDataCell32 L h a j) → Tm.pArr L X h st i = Tm.pArr L X h st i' → i = i'
  /-- The lane arrives on each ready object once (one tile per CTA). -/
  ready_once : ∀ {g k e} {st : Fin 2} {tx c : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    At X g k e → e.kind = .arrive ((Mb.ready st).loc L (cta L g)) tx c rel sc →
    arrs L X g k (.ready st) = 0
  /-- A P-full arrival after the first follows the stage's statistics sync of its round, or (the
  final one) a successful O-full poll of the stage. -/
  p_route : ∀ {g k e} {st : Fin 2} {tx c : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    IsCorr L g → At X g k e → e.kind = .arrive ((Mb.pFull st).loc L (cta L g)) tx c rel sc →
    1 ≤ arrs L X g k (.pFull st) →
    (∃ j < k, ∃ pc, At X g j ⟨pc, .bar (statId st.val (warp L g - 8)) (some 64) .sync⟩ ∧
        bars X g j (statId st.val (warp L g - 8)) = arrs L X g k (.pFull st)) ∨
      ∃ j < k, ∃ pc par acq sc', At X g j ⟨pc, .wait ((Mb.oFull st).loc L (cta L g)) par true
        acq sc'⟩
  /-- A correction lane of a CTA whose MMA lane issues an MMA polls stage 0's O-full object before
  its second barrier-2 arrival (with the tile schedule). -/
  corr_end : ∀ {g h i j pc cnt md e}, g < L.threads → h < L.threads → IsCorr L g → IsMma L h →
    cta L g = cta L h → At X g i ⟨pc, .bar barTmem cnt md⟩ → bars X g i barTmem = 1 →
    At X h j e → isMmaEv e = true → 1 ≤ polls L X g i (.oFull 0)
  /-- A P-full arrival before the lane's O-full poll of the stage (the start's or a rescale
  round's, P-full ordinal `u ≤ t.n - 1`) meets a softmax statistics arrival of ordinal `u` that is
  not the final one (tile round counts of both lanes). -/
  sync_not_final : ∀ {y k e h i pc cnt md} {st : Fin 2} {tx c : Nat} {rel : Bool}
    {sc : MbarScope}, y < L.threads → IsCorr L y → At X y k e →
    e.kind = .arrive ((Mb.pFull st).loc L (cta L y)) tx c rel sc →
    (∀ j < k, ∀ pc' par acq sc', ¬ At X y j ⟨pc', .wait ((Mb.oFull st).loc L (cta L y)) par true
      acq sc'⟩) →
    h < L.threads → IsSoft L h → cta L h = cta L y → warp L h = warp L y - 8 + 4 * st.val →
    At X h i ⟨pc, .bar (statId st.val (warp L y - 8)) cnt md⟩ →
    bars X h i (statId st.val (warp L y - 8)) = arrs L X y k (.pFull st) →
    polls L X h i (.sFull st) ≠ bars X h i (statId st.val (warp L y - 8))
  /-- Once the MMA lane has made the O-full commit of a stage, every MMA lane of the CTA has made
  at least as many P-full polls of the stage as any correction lane makes P-full arrivals (both
  are the tile's rounds). -/
  o_final : ∀ {y k e g i f h} {sp : TcCommit.Spec} {st : Fin 2} {tx c : Nat} {rel : Bool}
    {sc : MbarScope}, y < L.threads → IsCorr L y → At X y k e →
    e.kind = .arrive ((Mb.pFull st).loc L (cta L y)) tx c rel sc → g < L.threads →
    cta L g = cta L y → At X g i f → f.kind = .tc (.commit sp) →
    sp.mbar = (Mb.oFull st).loc L (cta L g) → h < L.threads → cta L h = cta L y → IsMma L h →
    arrs L X y k (.pFull st) ≤ polls L X h (X.tr h).length (.pFull st)
  /-- A statistics read lies between the round's statistics sync and its credit arrival. -/
  stat_rd_round : ∀ {y j pc a bs} {st : Fin 2} {n : Nat}, y < L.threads → IsCorr L y →
    At X y j ⟨pc, .rd a bs⟩ → a.loc = statLoc L (cta L y) st (row L y) n →
    bars X y j (statId st (warp L y - 8)) = arrs L X y j (.credit st) + 1
  /-- If the lane makes its ready arrival, its final stores precede the proxy fence and the
  fence precedes the arrival. -/
  fst_fence : ∀ {h i pc a bs kr evr} {st : Fin 2}, h < L.threads → IsCorr L h →
    At X h i ⟨pc, .wr a bs⟩ → FstAt L h st a → At X h kr evr →
    arrivesOn ((Mb.ready st).loc L (cta L h)) evr = true →
    ∃ kf, i < kf ∧ kf < kr ∧ X.IsProxyFence (h, kf) (.async (some (.shared .cta))) none
  /-- Before its ready arrival on stage `st` the lane has written every staging word of its row
  in the stage. -/
  fst_all : ∀ {h i ev} {st : Fin 2}, h < L.threads → IsCorr L h → At X h i ev →
    arrivesOn ((Mb.ready st).loc L (cta L h)) ev = true → ∀ d < 128, ∃ j < i, ∃ pc a bs,
      At X h j ⟨pc, .wr a bs⟩ ∧ a.loc = stageLoc L (cta L h) st.val (row L h) d 0 ∧ a.size = 4
  /-- An accumulator access follows the statistics sync of its P-full count, whose softmax
  partner arrival is a round's (not the final one), or (final) an O-full poll. -/
  o_access : ∀ {h i a st} {vals : List Value}, h < L.threads → 8 ≤ warp L h → warp L h < 12 →
    (X.TLd (h, i) a vals .s32x32b ∨ X.TSt (h, i) a vals .s32x32b) →
    (∀ j < vals.length, Tm.InO st (tcDataCell32 L h a j)) →
    (∃ j < i, ∃ pc, At X h j ⟨pc, .bar (statId st (warp L h - 8)) (some 64) .sync⟩ ∧
      bars X h j (statId st (warp L h - 8)) = Tm.pArr L X h st i ∧
      ∀ {g e pc' cnt md}, g < L.threads → cta L g = cta L h → warp L g = warp L h - 8 + 4 * st →
        At X g e ⟨pc', .bar (statId st (warp L h - 8)) cnt md⟩ →
        bars X g e (statId st (warp L h - 8)) = Tm.pArr L X h st i →
        Tm.sPolls L X g st e = Tm.pArr L X h st i + 1) ∨
    ∃ j < i, ∃ pc par acq sc, At X h j ⟨pc, .wait (Tm.oFull L (cta L h) st) par true acq sc⟩

/-- **The output warp's facts** (warp 13). **[verify]** -/
structure EpiFacts (L : Launch) (X : Execution) : Prop where
  free_gate : ∀ {g k e} {st : Fin 2} {tx c : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    At X g k e → e.kind = .arrive ((Mb.free st).loc L (cta L g)) tx c rel sc →
    arrs L X g k (.free st) < polls L X g k (.ready st)
  /-- A tensor store reads only stage `st`'s staging buffer, after the stage's ready poll and a
  proxy fence, and before the stage's free arrival. -/
  store : ∀ {g k e a} {sp : TensorStore.Spec}, g < L.threads → IsEpi L g → At X g k e →
    e.kind = .tensorStore a sp → ∃ st : Fin 2,
      (∀ x y b l, TensorStore.readLoc sp x y b = some l → Sh.Contains L (cta L g) (.staging st) l) ∧
      arrs L X g k (.free st) < polls L X g k (.ready st)
  /-- A `bulkWait .read` precedes each free arrival after the stage's stores. -/
  drain : ∀ {g k e} {st : Fin 2} {tx c : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    IsEpi L g → At X g k e → e.kind = .arrive ((Mb.free st).loc L (cta L g)) tx c rel sc →
    ∃ j < k, ∃ pc r, At X g j ⟨pc, .bulkWait .read r⟩
  /-- No generic shared or global accesses. -/
  no_rdwr : ∀ {g k e} {a : Acc} {bs : List Byte}, g < L.threads → IsEpi L g → At X g k e →
    e.kind = .wr a bs → a.loc.space = .local
  /-- Every tensor store's source reads are waited for (`bulkWait .read`) before the lane exits. -/
  store_wait : ∀ {g k j pc pcx a} {s : TensorStore.Spec}, g < L.threads →
    At X g k ⟨pc, .tensorStore a s⟩ → At X g j ⟨pcx, .exit⟩ →
    ∃ w, k < w ∧ w < j ∧ BulkWaitsFor X .read (g, k) (g, w)
  /-- The lane arrives on each free object once (one tile per CTA). -/
  free_once : ∀ {g k e} {st : Fin 2} {tx c : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    At X g k e → e.kind = .arrive ((Mb.free st).loc L (cta L g)) tx c rel sc →
    arrs L X g k (.free st) = 0

/-! ## Warp-uniform schedules -/

/-- The thread count a CTA barrier is used with. -/
@[expose] def barCount (id : Nat) : Option Nat :=
  if id = barStart then none
  else if id = barTmem then some barTmemCount
  else if id = barSoft 0 ∨ id = barSoft 1 then some 128
  else some 64

/-- Whether an event is a CTA-barrier event. -/
@[expose] def isBarEv (e : Event) : Bool := match e.kind with | .bar .. => true | _ => false

/-- Whether an event is an mbarrier poll. -/
@[expose] def isWaitEv (e : Event) : Bool := match e.kind with | .wait .. => true | _ => false

/-- The warps that take part in CTA barrier `id`: all of them in barrier 0, warps 0-12 in
barrier 2, the stage's softmax warps in barriers 11 and 12, softmax warp `k + 4 st` and
correction warp `8 + k` in statistics barrier `statId st k`. -/
@[expose] def barGroup (id : Nat) : Finset Nat :=
  if id = barStart then Finset.range 16
  else if id = barTmem then Finset.range 13
  else if id = barSoft 0 then Finset.range 4
  else if id = barSoft 1 then (Finset.range 4).image (· + 4)
  else if 3 ≤ id ∧ id < 11 then {(id - 3) % 4 + 4 * ((id - 3) / 4), 8 + (id - 3) % 4}
  else ∅

/-- **The schedules of collective operations.** -/
structure SchedFacts (L : Launch) (X : Execution) : Prop where
  /-- Every event on barrier 0 is a `bar.sync` (the startup's). -/
  bar0 : ∀ {g k pc cnt md}, g < L.threads → At X g k ⟨pc, .bar barStart cnt md⟩ → md = .sync
  /-- Every CTA-barrier event uses its barrier's count. -/
  bar_count : ∀ {g k e id cnt md}, g < L.threads → At X g k e → e.kind = .bar id cnt md →
    cnt = barCount id
  /-- The `n`-th CTA-barrier events of two lanes of one warp are the same barrier, count and
  mode (`noBarMismatch_of_schedule`). -/
  bar_uniform : ∀ {g h i j e f}, g < L.threads → h < L.threads → cta L g = cta L h →
    warp L g = warp L h → At X g i e → At X h j f → isBarEv e = true → isBarEv f = true →
    (pre X g i).countP isBarEv = (pre X h j).countP isBarEv → e.kind = f.kind
  /-- Each thread issues at most one `setmaxnreg`, the same request in each warpgroup. -/
  reg_once : ∀ {g i j e f inc inc' n n' t t'}, g < L.threads → At X g i e → At X g j f →
    e.kind = .setMaxReg inc n t → f.kind = .setMaxReg inc' n' t' → i = j
  reg_uniform : ∀ {g h i j e f inc inc' n n' t t'}, g < L.threads → h < L.threads →
    cta L g = cta L h → warp L g / 4 = warp L h / 4 → At X g i e → At X h j f →
    e.kind = .setMaxReg inc n t → f.kind = .setMaxReg inc' n' t' → inc = inc' ∧ n = n'
  /-- Two lanes of a warp polling at one position are ordered unless they poll one object
  (`V5.PollSynced`, for `not_warpDivergent_synced`). -/
  poll_synced : V5.PollSynced L kernel Assumptions.all X
  /-- Every `elect.sync` has the full mask. -/
  elect_full : ∀ {g k pc mask inst ld}, g < L.threads → At X g k ⟨pc, .elect mask inst ld⟩ →
    mask = 4294967295
  /-- Every CTA-barrier event is by a member warp of the barrier (`barGroup`). -/
  bar_group : ∀ {g k pc id cnt md}, g < L.threads → At X g k ⟨pc, .bar id cnt md⟩ →
    warp L g ∈ barGroup id
  /-- `bar.arrive` is used only on barrier 2 and the statistics barriers. -/
  arrive_ids : ∀ {g k pc id cnt}, g < L.threads → At X g k ⟨pc, .bar id cnt .arrive⟩ →
    id = barTmem ∨ ∃ st < 2, ∃ q < 4, id = statId st q
  /-- A barrier-2 `bar.arrive` is the thread's last barrier-2 event. -/
  bar2_last : ∀ {g i j pc cnt f}, g < L.threads → At X g i ⟨pc, .bar barTmem cnt .arrive⟩ →
    i < j → At X g j f → isBarId barTmem f = false
  /-- On a statistics barrier the softmax warp arrives and the correction warp syncs. -/
  stat_mode : ∀ {g k pc cnt md} {st q : Nat}, g < L.threads → st < 2 → q < 4 →
    At X g k ⟨pc, .bar (statId st q) cnt md⟩ →
    (warp L g = q + 4 * st ∧ md = .arrive) ∨ (warp L g = 8 + q ∧ md = .sync)
  /-- Barrier 2 is used by warps 0 to 12. -/
  bar_warp : ∀ {g k pc cnt md}, g < L.threads → At X g k ⟨pc, .bar barTmem cnt md⟩ →
    warp L g < 13
  /-- Warp 12's barrier-2 events and every thread's first one are syncs. -/
  bar_sync : ∀ {g k pc cnt md}, g < L.threads → At X g k ⟨pc, .bar barTmem cnt md⟩ →
    (IsMma L g ∨ bars X g k barTmem = 0) → md = .sync
  /-- A thread of warps 0 to 12 exits after two barrier-2 events. -/
  bar_exit : ∀ {g k pc}, g < L.threads → warp L g < 13 → At X g k ⟨pc, .exit⟩ →
    2 ≤ bars X g k barTmem
  /-- A `tcgen05.ld`/`st` is a softmax or correction lane's, between its two barrier-2 events. -/
  ldst : ∀ {g k e}, g < L.threads → At X g k e → isLdSt e = true →
    (IsSoft L g ∨ IsCorr L g) ∧ bars X g k barTmem = 1
  /-- Every `tcgen05.ld`/`st` has the shape `.32x32b`. -/
  ldst_shape : ∀ {g k pc a vals sh}, g < L.threads →
    (At X g k ⟨pc, .tc (.ld a vals sh)⟩ ∨ At X g k ⟨pc, .tc (.st a vals sh)⟩) → sh = .s32x32b

/-! ## The bundle -/

/-- **The thread facts** of an execution: everything the upper layers know of the threads. -/
structure ThreadFacts (L : Launch) (X : Execution) : Prop where
  ring : RingFacts L X
  ld : LdFacts L X
  mma : MmaFacts L X
  soft : SoftFacts L X
  corr : CorrFacts L X
  epi : EpiFacts L X
  sched : SchedFacts L X

end
end PTX.Kernels.TmlFa4Fwd.Proof.Iface
