-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Protocol.Layout
public import Lemmas.Kernel.SharedLifetime
import Lemmas.Kernel.ExitChain
import Lemmas.Hw.Step.BulkWaitReady
import Lemmas.Protocol.ObjectSource
import Lemmas.Protocol.Region
import Lemmas.Hw.Tensor.TensorTransfer
import Lemmas.Hw.Tensor.TensorCompleteConsistentRead
public import Lemmas.Hw.Step.StoreDone
public import Kernels.FlashKdaFwd.Proof.Top.Safety
public import Lemmas.Protocol.UnitReachBlocker
import Lemmas.V5.Cert.StaticSafe
import Lemmas.V5.Domain.LocalMem
public import Lemmas.Exec.Order.GuardObserver
public import Lemmas.Protocol.RegionOrder
public import Lemmas.Hw.TensorStore.SourceBytes
public import Lemmas.Hw.TensorStore.StoreWrite
public import Lemmas.Exec.Order.GuardOrder
import Kernels.FlashKdaFwd.Proof.Progress.Progress

open PTX.Kernels.FlashKdaFwd.Protocol (MbarOf usesMbar_mbarOf)

/-! # Protocol ownership and output readback -/

section

public section

/-! # Asynchronous uses of shared memory end before the CTA exits

The rule
(`SharedLifetimeUnsafe`, one class of `Unsafe`): once every thread of a CTA has exited, each use
of the CTA's shared memory must have completed before an exit of one of its threads. A thread
instruction completes before its own thread's exit. The asynchronous uses of this kernel are

* the source reads of an asynchronous store (stage `.readsDone`): completed before the store
  leader's exit because the leader executes `cp.async.bulk.wait_group.read 0` after every
  `commit_group` (3093 in the tile loop, 3833 after the final-state stores); `store_finished`,
  by the library's `Step.BulkWait.stages_of_returned`, `witness_of_waitsFor` and
  `SharedFinished.of_observer_exit`;
* the byte writes and the completion notification of an asynchronous load: completed before
  the exit of a thread whose successful poll observed the load. For one of the 16 loads of the
  initial state that thread is the load leader itself, which like every thread polls the state
  barrier before it can exit. For one of the 70 loads of a tile it is a compute thread, which
  polls `loadFull s` once for each use of stage `s`. `loads_finished`, by
  `AsyncCopy.WaitObserves.notify_finished` and `AsyncCopy.load_write_finished`
  (`Lemmas/Protocol/LoadObserved.lean`).

`asyncFinished` is the case split over the kinds of asynchronous use (`SharedUse`); every other
kind needs an instruction the kernel does not have (`NoEvents`). Its conclusion has the shape of
the field `asyncFinished` of `Top.SafetyFacts`. It takes as a hypothesis that every use is of
the issuer's own CTA (the field `sharedOwn`; `Export.lean` derives it from the memory frames).

Model: `Kernels/TmlFa4Fwd/Proof/Protocol/Life/Use.lean` and `Life/Q.lean`. -/

namespace PTX.Kernels.FlashKdaFwd.Protocol
open PTX PTX.Frame AsyncCopy MBarrier
open PTX.V5 (okPolls)

/-- **Every asynchronous load of an exited CTA has completed**: each of its writes and its
notification completed before an exit of a thread of the CTA. -/
@[expose]
def LoadsFinished (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ i a (s : TensorCopy.Spec), X.TensorIssue i a s → CtaExited L X (i.1 / L.block) →
    (∀ x y k, (TensorTransfer.slotAt s.descriptor x y k).isSome →
      SharedFinished L K A X (.async i (.write (.load x y k))) (i.1 / L.block)) ∧
    SharedFinished L K A X (.async i (.notify .load)) (i.1 / L.block)

/-- **Thread-layer facts for the lifetime rule.** `T c` is the number of tiles of CTA `c`, as
in `BarFacts`; `uses 3 (T c) s` is the number of tiles that use load stage `s`. -/
structure LifeFacts (L : Launch) (X : Execution) (T : Nat → Nat) : Prop where
  /-- A thread that issues an asynchronous store and exits has executed, between the two, a
  `.read` bulk-group wait that covers the store. -/
  store_wait : ∀ {g k j pc a pcx : Nat} {s : TensorStore.Spec},
    X.get (g, k) = some ⟨pc, .tensorStore a s⟩ → X.get (g, j) = some ⟨pcx, .exit⟩ →
      ∃ w, k < w ∧ w < j ∧ BulkWaitsFor X .read (g, k) (g, w)
  /-- A thread that exits has polled the state barrier of its CTA successfully (384). -/
  state_polled : ∀ {g j pcx : Nat}, g < L.threads → X.get (g, j) = some ⟨pcx, .exit⟩ →
    1 ≤ okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take j)
  /-- The load leader issues at most 70 loads on `loadFull s` for each use of stage `s`. -/
  full_issues : ∀ {c : Nat} (s : Fin 3), c < L.grid →
    (X.tr (loadLeader L c)).countP (issuesTo ((Bar.loadFull s).loc L c)) ≤
      70 * uses 3 (T c) s
  /-- A compute thread that exits has polled `loadFull s` successfully once for each use of
  stage `s`. -/
  full_polled : ∀ {c j pcx : Nat} (s : Fin 3) (a : Fin 128), c < L.grid →
    X.get (computeThread L c a, j) = some ⟨pcx, .exit⟩ →
      uses 3 (T c) s ≤
        okPolls ((Bar.loadFull s).loc L c) ((X.tr (computeThread L c a)).take j)

variable {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}
  {T : Nat → Nat}

/-- A thread of an exited CTA ends with an exit. -/
theorem exit_of_exited {c g : Nat} (hx : CtaExited L X c) (hg : g < L.threads)
    (hc : g / L.block = c) : ∃ pc, X.get (g, (X.tr g).length - 1) = some ⟨pc, .exit⟩ := by
  obtain ⟨pc, hl⟩ := hx g hg hc
  rw [List.getLast?_eq_getElem?] at hl
  exact ⟨pc, hl⟩

namespace LifeFacts

/-- **A store's source reads complete before its thread's exit.** -/
theorem store_finished (hF : LifeFacts L X T) (hX : Consistent L K A mem0 X) {i : EvId}
    {a : Nat} {s : TensorStore.Spec} (hi : X.TensorStoreIssue i a s)
    (hx : CtaExited L X (i.1 / L.block)) :
    SharedFinished L K A X (.async i .readsDone) (i.1 / L.block) := by
  obtain ⟨g, k⟩ := i
  obtain ⟨pc, he⟩ := hi
  have hg : g < L.threads := V5.Frame.lt_of_get hX he
  obtain ⟨pcx, hxg⟩ := exit_of_exited hx hg rfl
  have hlen : (X.tr g).length - 1 < (X.tr g).length := (List.getElem?_eq_some_iff.mp hxg).1
  obtain ⟨w, hkw, hwl, hwait⟩ := hF.store_wait he hxg
  have hq : Part.readsDone ∈ GroupWaitStages X (g, k) (.bulk .read) := by
    simp [GroupWaitStages, he]
  have hpres : X.AsyncPresent (g, k) .readsDone :=
    Step.BulkWait.stages_of_returned hX hwait (by simp only; omega) _ hq
  obtain ⟨pcw, rem, hwt, -⟩ := id hwait
  exact SharedFinished.of_observer_exit (finish := (g, (X.tr g).length - 1)) hpres
    (Step.BulkWait.witness_of_waitsFor hwait hq hpres)
    (Resumes.of_blocking hwt (b := false) rfl ⟨rfl, hwl, hlen⟩) ⟨hg, rfl, _, hxg⟩

/-- **Every asynchronous load completes before an exit of a thread of its CTA.** A load of the
initial state was observed by the load leader's own poll of the state barrier; a load of a tile
by compute thread 0's poll of `loadFull s` for the load's use. -/
theorem loads_finished (hF : LifeFacts L X T) (hLd : LoadFacts L X) (hS : StateFacts L X)
    (hSt : StoreFacts L X) (hI : InitFacts L X) (hB : BarFacts L X T) (hN : NoEvents K X)
    (hX : Consistent L K A mem0 X) (hb : L.block = 192) : LoadsFinished L K A X := by
  rintro ⟨g, k⟩ a sp ⟨pc, he⟩ hx
  have hg : g < L.threads := V5.Frame.lt_of_get hX he
  have hc : g / L.block < L.grid := cta_lt hb hg
  suffices hfin : SharedFinished L K A X (.async (g, k) (.notify .load)) (g / L.block) from
    ⟨fun x y z hsl => load_write_finished hX ⟨pc, he⟩ hfin hsl, hfin⟩
  obtain ⟨b, hm, -⟩ := hI.use_ev hg he (m := sp.mbar) rfl (fun n h => by cases h)
  simp only at hx ⊢
  generalize hcc : g / L.block = c at hm hx hc ⊢
  have hspin : ∀ (w : EvId) (m : Loc) (acq : Bool) (sc : MbarScope) (pc par : Nat),
      X.get w = some ⟨pc, .wait m par true acq sc⟩ → ∃ ex, K.CanonicalSpin pc ex :=
    fun w m acq sc pc par h => hN.spins w pc m par acq sc h
  cases b with
  | loadFull s =>
    obtain ⟨rfl, -, -, -⟩ := hLd.full_issue hg he hm
    have hh := computeThread_lt hb hc 0
    obtain ⟨pcx, hexit⟩ := exit_of_exited hx hh (computeThread_div hb 0)
    have hpolled := hF.full_polled s 0 hc hexit
    have hiss := hF.full_issues s hc
    have hq : ((X.tr (loadLeader L c)).take k).countP (issuesTo ((Bar.loadFull s).loc L c)) + 1
        ≤ (X.tr (loadLeader L c)).countP (issuesTo ((Bar.loadFull s).loc L c)) := by
      have h1 := V5.Core.countP_take_succ (p := issuesTo ((Bar.loadFull s).loc L c)) he
        (by simp [issuesTo, hm])
      have h2 := (List.take_sublist (k + 1) (X.tr (loadLeader L c))).countP_le
        (p := issuesTo ((Bar.loadFull s).loc L c))
      omega
    obtain ⟨j, pcw, par, acq, sc, -, hw, hu⟩ := MbarRing.UnitHandoff.exists_poll
      (c := ((X.tr (loadLeader L c)).take k).countP (issuesTo ((Bar.loadFull s).loc L c)) / 70)
      (X := X) (m := (Bar.loadFull s).loc L c) (h := computeThread L c 0)
      (f := (X.tr (computeThread L c 0)).length - 1) (by omega)
    obtain ⟨hobs, -⟩ := load_observed hLd hI hB hN hX hb hc s he hm 0 hw hu
    exact hobs.notify_finished hX (hspin _ _ _ _) hh (computeThread_div hb 0) hexit
  | state =>
    obtain ⟨rfl, -, -⟩ := hS.issue hg he hm
    obtain ⟨pcx, hexit⟩ := exit_of_exited hx hg hcc
    have hpolled := hF.state_polled hg hexit
    rw [hcc] at hpolled
    obtain ⟨j, pcw, par, acq, sc, -, hw, -⟩ :=
      MbarRing.UnitHandoff.exists_poll (X := X) (c := 0) hpolled
    obtain ⟨hobs, -⟩ := init_observed hS hI hB hN hX hb hc he hm hw
    exact hobs.notify_finished hX (hspin _ _ _ _) hg hcc hexit
  | loadEmpty s => exact (hLd.no_tensor_empty he hm).elim
  | storeFull o => exact ((hSt.no_tensor he).1 hm).elim
  | storeEmpty o => exact ((hSt.no_tensor he).2 hm).elim

/-- **Every asynchronous use of a CTA's shared memory is finished once the CTA has exited.**
`hown`: every use is of the issuer's own CTA. The uses are the byte writes and the notification
of a load (`hload`) and the source reads of a store (`store_finished`); every other kind of use
needs an instruction the kernel does not have. -/
theorem asyncFinished (hF : LifeFacts L X T) (hN : NoEvents K X)
    (hX : Consistent L K A mem0 X)
    (hown : ∀ e c, SharedUse L X e c → c = e.issuer.1 / L.block)
    (hload : LoadsFinished L K A X) :
    ∀ i p c, SharedUse L X (.async i p) c → CtaExited L X c →
      SharedFinished L K A X (.async i p) c := by
  intro i p c huse hx
  obtain rfl : c = i.1 / L.block := hown _ _ huse
  have hstore : ∀ {a : Nat} {s : TensorStore.Spec}, X.TensorStoreIssue i a s →
      SharedFinished L K A X (.async i .readsDone) (i.1 / L.block) :=
    fun hi => hF.store_finished hX hi hx
  rcases huse with ⟨hpres, ⟨a, w, hint, hsp, -⟩ | ⟨addr, act, hact⟩⟩ |
      ⟨i', s, heq, -⟩ | ⟨i', address, s, x, y, k, heq, hi, hsl, -⟩ |
      ⟨i', address, s, heq, hi, -⟩ | ⟨i', q, heq, hfin, hsu⟩
  · -- a stage that accesses shared memory
    cases p with
    | mmaRead isB idx =>
      obtain ⟨-, -, hfp⟩ := hint
      rcases hfp with ⟨d, sp, acc, mask, ⟨pc, he⟩, -⟩ | ⟨c', k', cta, ⟨pc, he⟩, -⟩
      · exact (hN.tc _ _ _ he).elim
      · exact (hN.tc _ _ _ he).elim
    | readStore x y k =>
      obtain ⟨-, sp, addr, hti, -⟩ := hint
      have hf := hstore hti
      exact SharedFinished.of_stage (j := i) (q := .readsDone) hpres
        (.inr ⟨rfl, rfl, rfl, hpres, hf.1⟩) hf
    | readLoad x y k =>
      obtain ⟨-, sp, addr, -, hl, -⟩ := hint
      rw [Execution.tensor_readLoc_global hl] at hsp
      cases hsp
    | readPrefetch x y k =>
      obtain ⟨-, sp, addr, -, hl, -⟩ := hint
      rw [TensorTransfer.sourceLoc_global hl] at hsp
      cases hsp
    | readCopy =>
      obtain ⟨-, ⟨s, hcopy, -⟩ | hb⟩ := hint
      · exact (hN.copy _ _ hcopy).elim
      · exact (hN.prefetch _ _ hb).elim
    | writeStore x y k =>
      obtain ⟨-, sp, addr, -, hl, -⟩ := hint
      rw [Execution.store_writeLoc_global hl] at hsp
      cases hsp
    | oldStore x y k =>
      obtain ⟨-, sp, addr, -, -, hl, -⟩ := hint
      rw [Execution.store_writeLoc_global hl] at hsp
      cases hsp
    | writeLoad x y k =>
      obtain ⟨-, sp, addr, hti, hl, -⟩ := hint
      simp only [TensorCopy.writeLoc, Option.map_eq_some_iff] at hl
      obtain ⟨slot, hslot, -⟩ := hl
      exact (hload _ _ _ hti hx).1 x y k (by simp [hslot])
    | writeCta c' =>
      obtain ⟨-, s, tg, hcl, -⟩ := hint
      exact (hN.clc _ _ _ hcl).elim
    | writeCopy =>
      obtain ⟨-, s, hcopy, -⟩ := hint
      exact (hN.copy _ _ hcopy).elim
    | writeElem j =>
      obtain ⟨-, s, hcopy, -⟩ := hint
      exact (hN.copy _ _ hcopy).elim
    | oldElem j =>
      obtain ⟨-, s, r, hcopy, -⟩ := hint
      exact (hN.copy _ _ hcopy).elim
    | _ => exact hint.2.elim
  · -- a stage that acts on an mbarrier object
    have hsrc := objectAction_source
      (r := (⟨.async i p, act, { state := none }, none⟩ : Record Ref)) hact
    cases hsrc with
    | init hid _ _ | inval hid _ _ | arrive hid _ _ | wait hid _ _ | increment hid _ _ =>
      cases hid
    | tensor hid he _ _ =>
      cases hid
      exact (hload _ _ _ ⟨_, he⟩ hx).2
    | arriveOn _ he _ _ _ => exact (hN.asyncArrive _ _ _ ⟨_, he⟩).elim
    | bulk _ he _ _ _ => exact (hN.copy _ _ ⟨_, he⟩).elim
    | commit _ he _ _ => exact (hN.commit _ _ ⟨_, he⟩).elim
    | clc _ he _ _ _ => exact (hN.clc _ _ _ ⟨_, he⟩).elim
  · cases heq
  · -- a byte write of a load, performed or not
    cases heq
    exact (hload _ _ _ hi hx).1 x y k hsl
  · -- the source reads of a store
    cases heq
    exact hstore hi
  · -- the final stage of an operation
    cases heq
    rcases hfin with ⟨s, l, hcopy, -⟩ | ⟨s, hcopy, -⟩ | ⟨l, noinc, harr, -⟩ | ⟨-, rfl⟩ |
        ⟨s, tg, c', hcl, -⟩ | ⟨a, s, hti, rfl⟩ | ⟨a, s, -, rfl⟩ | ⟨s, rank, l, hcm, -⟩
    · exact (hN.copy _ _ hcopy).elim
    · exact (hN.copy _ _ hcopy).elim
    · exact (hN.asyncArrive _ _ _ harr).elim
    · rcases hsu with ⟨d, s, acc, mask, ⟨pc, he⟩, -⟩ | ⟨cp, ⟨pc, he⟩, -⟩
      · exact (hN.tc _ _ _ he).elim
      · exact (hN.tc _ _ _ he).elim
    · exact (hN.clc _ _ _ hcl).elim
    · exact (hload _ _ _ hti hx).2
    · exact hsu.elim
    · exact (hN.commit _ _ hcm).elim

end LifeFacts

end PTX.Kernels.FlashKdaFwd.Protocol

end

public section

/-! # The union region: classification of its accesses, and their order

The union region of a CTA (`InUnion L c`, offsets 32768 to 98304 of its shared-memory window)
is the FP32 state buffer; the three input buffers and the two output buffers of the tile loop
occupy the same bytes. `Union.lean` proves, for each pair of the nine classes of access, the
order of two accesses from counts. This file states the classification as a contract for the
thread layer and derives the order of every conflict from it:

* `UnionFacts L X T O`: the contract (below);
* `UnionFacts.ordered`: `∀ c, ConflictsOrdered L X (InUnion L c)`, from `UnionFacts`, the other
  thread-fact structures and `NoEvents`. `Export.lean` uses it for the field `bufOrdered` of
  `Top.SafetyFacts`. With it "the list of pairs is complete" is a Lean proof.

## The contract

Every field is about the events of one thread, or about one operation that one thread issues,
and about counts over the prefix of that thread's trace before the event: the number of
`bar.sync 0` (`bar0Before`), of arrivals on an mbarrier (`arrivals`), of successful polls of one
(`okPolls`), and of tensor loads that complete on one (`issuesTo`).

* `thread`: a thread access of a byte of the union region is of the thread's own CTA, follows
  the thread's successful poll of the state barrier, and has a `ThreadClass`:
  `early` (a read with at most five `bar.sync 0` before it), `input` (a compute thread's read
  of input buffer `s` with six before it, between its poll of `loadFull s` and its arrival on
  `loadEmpty s`: fewer arrivals than successful polls), `output` (a compute thread's write of
  output buffer `o` with six before it, between its poll of `storeEmpty o` and its arrival on
  `storeFull o`, of a byte it owns), `leader` (the store leader's read of output buffer `o` with
  six before it, between its poll of `storeFull o` and its arrival on `storeEmpty o`), `final`
  (a compute thread's write with seven before it, of a byte it owns).
* `load`: a tensor load that writes a byte of the region has a `LoadClass`: `init` (it
  completes on the state barrier and with `q` earlier such loads writes block `q`) or `tile`
  (it completes on `loadFull s`, is issued with six `bar.sync 0` before it and after the
  issuer's poll of the state barrier, writes input buffer `s`, and with `q` earlier loads on
  that barrier writes piece `q % 70`).
* `store`: a tensor store that reads a byte of the region is the store leader's, after its
  poll of the state barrier, and has a `StoreClass`: `tile` (six `bar.sync 0` before it, source
  in output buffer `o`, between the poll of `storeFull o` and the arrival on `storeEmpty o`) or
  `final` (eight before it).
* `bar_fence`: the sixth and the eighth `bar.sync 0` of a thread directly follow a proxy fence.
* `store_bar_wait`: between a store and a later `bar.sync 0` the store leader executes a
  `.read` bulk-group wait that covers the store.
* `polled`: after seven `bar.sync 0` a compute thread has polled `loadFull s` once per use.

"Owns" and "block", "piece" refer to four functions `O : Owners` from bytes to writers, a
parameter of the contract: two writers that may run at the same time (two compute threads in a
tile or in the final phase, two loads of a tile, two loads of the initial state) are told apart
by the value of the function at the byte. The thread layer picks the functions.

## What the simulator showed (`Gen/simulate.py`; all 192 threads; 0, 1, 16, 17, 37, 48, 80 tokens)

Every statement of the contract was tested on these runs before it was used, with no failure:

* every thread access of the region falls in one of the five classes with the stated count of
  `bar.sync 0` (3 or 5; 6; 7) and the stated inequality (which is an equality in the runs);
  every thread access follows the thread's poll of the state barrier;
* loads: issuer thread 128; a load of the initial state with `q` earlier ones has destination
  `32768 + 4096 q`; a tile load on `loadFull s` with `q` earlier ones has destination
  `32768 + 18048 s + pieceOff (q % 70)`, `pieceOff p = 256 p` for `p ≤ 16`, `256 p - 128` for
  `17 ≤ p ≤ 65`, `256 p + 128` for `p ≥ 66` (64 bytes at 16, 512 at 65, a 64-byte hole after
  16); six `bar.sync 0` and the state poll before it;
* stores: issuer thread 160; a tile store reads a 256-byte box of one output buffer; the
  final-state stores have eight `bar.sync 0` before them and sources `32768 + 4096 k`;
* writers: in every tile each byte of the output buffer has one writing thread, the same in
  all tiles, namely `32 * (x / 1024) + x % 512 / 16` for the byte at offset `x` of the buffer;
  each of the 65536 bytes of the final state has one writing thread;
* the event before a thread's sixth and eighth `bar.sync 0` is a proxy fence; no store is
  without a later `.read` group wait at a `bar.sync 0`, an arrival or the exit; a compute
  thread's events with seven `bar.sync 0` before them have all polls of `loadFull`.

The simulator does not model the byte layout inside a load's or a store's box, so "a load
writes only its block / its piece" was tested on the box start and size only.

## For the value layer: which write a read returns

`ConflictsOrdered.read_of_last` (`Lemmas/Protocol/RegionOrder.lean`) asks, for a read, a write
that is visible to it and such that every other visible write of the byte is that write or is
visible to it. From the lemmas here and in `Union.lean`:

* an `early` read (conversion loop, carry loads): the write of the initial-state load whose
  block holds the byte (`init_before_thread`). Every other writer of the byte is a tile load, an
  output write or a final-state write; the read is visible to each of them (`load_thread`,
  `bar_before`), so none of them is visible to the read.
* an `input` read in tile `t`: the write of the load of tile `t` whose piece holds the byte
  (`load_before_thread`); the loads of earlier uses of the stage and the initial-state load are
  visible to that load (`load_before_load`, `init_before_async`), and the read is visible to the
  loads of later uses (`LoadFacts.publish_input`) and to the final-state writes. A byte of the
  64-byte hole has no tile load; its last write is the initial-state load's.
* a store's source read or the store leader's generic read of an output buffer in tile `t`:
  the owner's write of tile `t` (`StoreFacts.publish_output`, `output_before_leader`); the
  owner's earlier writes precede it in its thread, the initial-state load is visible to it, and
  the read is visible to the owner's later writes (`StoreFacts.release_output`,
  `leader_before_output`) and to the final-state writes (`release_of_bar`, `bar_before`).
* a final-state store's source read: the owner's final-state write (`publish_of_bar`); every
  other writer of the byte is visible to that write (`bar_before`, `load_before_thread`,
  `init_before_thread`).

"Not visible" above uses that visibility at a byte has no cycle; these read-back lemmas are not
stated here.

## `storeSources`

The progress premise `storeSources` needs, beyond the order proved here, that the source writes
have been made. That is the contract `StoreCover` of `StoreCover.lean`, where
`UnionFacts.visibleReadSources` proves the premise's statement for one store. -/

namespace PTX.Kernels.FlashKdaFwd.Protocol
open PTX PTX.Frame AsyncCopy MBarrier
open PTX.V5 (arrivals okPolls)

/-- **Which thread or which load writes a byte**, for the four classes of writers that run
concurrently. The contract `UnionFacts` is stated for any such four functions; the thread layer
chooses them (for example `out l = 32 * (x / 1024) + x % 512 / 16` for the byte at offset `x`
of an output buffer, which the simulator confirms). -/
structure Owners where
  /-- The compute thread (its index in the CTA) that writes a byte of an output buffer. -/
  out : Loc → Nat
  /-- The compute thread that writes a byte of the final state. -/
  final : Loc → Nat
  /-- The position, among the 70 loads of a tile, of the load that writes a byte of an input
  buffer. -/
  piece : Loc → Nat
  /-- The one of the 16 loads of the initial state that writes a byte. -/
  block : Loc → Nat

/-- **The class of a thread access** of byte `l` of the union region of CTA `c`, by event `i`
of thread `g`; `w` says whether it writes. -/
inductive ThreadClass (L : Launch) (X : Execution) (O : Owners) (c g i : Nat) (w : Bool)
    (l : Loc) : Prop
  /-- `R1`: a generic read of the conversion loop or of the carry loads, before the sixth
  `bar.sync 0`. -/
  | early (hw : w = false) (hbar : bar0Before X (g, i) ≤ 5)
  /-- `RI`: a compute thread's read of input buffer `s` in the tile loop, between its poll of
  `loadFull s` and its arrival on `loadEmpty s`. -/
  | input (a : Fin 128) (s : Fin 3) (hg : g = computeThread L c a) (hw : w = false)
      (hbar : bar0Before X (g, i) = 6) (hl : InInput L c s.val l)
      (hgate : arrivals ((Bar.loadEmpty s).loc L c) ((X.tr g).take i) + 1 ≤
        okPolls ((Bar.loadFull s).loc L c) ((X.tr g).take i))
  /-- `WO`: a compute thread's write of output buffer `o` in the tile loop, between its poll of
  `storeEmpty o` and its arrival on `storeFull o`; the byte is the thread's own. -/
  | output (a : Fin 128) (o : Fin 2) (hg : g = computeThread L c a) (hw : w = true)
      (hbar : bar0Before X (g, i) = 6) (hl : InOutput L c o.val l)
      (hgate : arrivals ((Bar.storeFull o).loc L c) ((X.tr g).take i) + 1 ≤
        okPolls ((Bar.storeEmpty o).loc L c) ((X.tr g).take i))
      (hown : O.out l = a.val)
  /-- `RG`: the store leader's generic read of output buffer `o` (the partial last tile),
  between its poll of `storeFull o` and its arrival on `storeEmpty o`. -/
  | leader (o : Fin 2) (hg : g = storeLeader L c) (hw : w = false)
      (hbar : bar0Before X (g, i) = 6) (hl : InOutput L c o.val l)
      (hgate : arrivals ((Bar.storeEmpty o).loc L c) ((X.tr g).take i) + 1 ≤
        okPolls ((Bar.storeFull o).loc L c) ((X.tr g).take i))
  /-- `WF`: a compute thread's write of the final state, after the seventh `bar.sync 0`; the
  byte is the thread's own. -/
  | final (a : Fin 128) (hg : g = computeThread L c a) (hw : w = true)
      (hbar : bar0Before X (g, i) = 7) (hown : O.final l = a.val)

/-- **The class of a byte write of a tensor load** issued at event `i` of thread `g` with
specification `sp`, at byte `l` of the union region of CTA `c`. -/
inductive LoadClass (L : Launch) (X : Execution) (O : Owners) (c g i : Nat)
    (sp : TensorCopy.Spec) (l : Loc) : Prop
  /-- `A0`: a load of the initial state; with `q` earlier ones it writes block `q`. -/
  | init (hm : sp.mbar = Bar.state.loc L c)
      (hblock : O.block l = ((X.tr g).take i).countP (issuesTo (Bar.state.loc L c)))
  /-- `WL`: a load of a tile into input buffer `s`, issued in the tile loop after the issuer's
  poll of the state barrier; with `q` earlier ones on `loadFull s` it writes piece `q % 70`. -/
  | tile (s : Fin 3) (hm : sp.mbar = (Bar.loadFull s).loc L c)
      (hbar : bar0Before X (g, i) = 6) (hl : InInput L c s.val l)
      (hpiece : O.piece l =
        ((X.tr g).take i).countP (issuesTo ((Bar.loadFull s).loc L c)) % 70)
      (hpoll : 1 ≤ okPolls (Bar.state.loc L c) ((X.tr g).take i))

/-- **The class of a source read of a tensor store** issued at event `i` of thread `g`, at
byte `l` of the union region of CTA `c`. -/
inductive StoreClass (L : Launch) (X : Execution) (c g i : Nat) (l : Loc) : Prop
  /-- `RS`: a store of a full tile from output buffer `o`, between the store leader's poll of
  `storeFull o` and its arrival on `storeEmpty o`. -/
  | tile (o : Fin 2) (hbar : bar0Before X (g, i) = 6) (hl : InOutput L c o.val l)
      (hgate : arrivals ((Bar.storeEmpty o).loc L c) ((X.tr g).take i) + 1 ≤
        okPolls ((Bar.storeFull o).loc L c) ((X.tr g).take i))
  /-- `RF`: a store of the final state, after the eighth `bar.sync 0`. -/
  | final (hbar : bar0Before X (g, i) = 8)

/-- **The contract for the union region** (offsets 32768 to 98304 of a CTA's window). Every
field is about the events of one thread, or about one operation that one thread issues, and
about counts over the prefix of its trace before the event. `T c` is the number of tiles of CTA
`c`; `O` names the writers of a byte (`Owners`). -/
structure UnionFacts (L : Launch) (X : Execution) (T : Nat → Nat) (O : Owners) : Prop where
  /-- A thread access of a byte of the union region is the thread's own CTA's, follows the
  thread's successful poll of the state barrier, and is of one of the five thread classes. -/
  thread : ∀ {g i c : Nat} {a : Acc} {w : Bool} {l : Loc}, X.Access (g, i) a w → a.Covers l →
    InUnion L c l → g / L.block = c ∧ 1 ≤ okPolls (Bar.state.loc L c) ((X.tr g).take i) ∧
      ThreadClass L X O c g i w l
  /-- A tensor load that writes a byte of the union region is of one of the two load
  classes. -/
  load : ∀ {g i pc al x y z c : Nat} {sp : TensorCopy.Spec} {l : Loc},
    X.get (g, i) = some ⟨pc, .tensorIssue al sp⟩ → TensorCopy.writeLoc sp x y z = some l →
    InUnion L c l → LoadClass L X O c g i sp l
  /-- A tensor store that reads a byte of the union region is the store leader's, follows its
  successful poll of the state barrier, and is of one of the two store classes. -/
  store : ∀ {g i pc al x y z c : Nat} {sp : TensorStore.Spec} {l : Loc},
    X.get (g, i) = some ⟨pc, .tensorStore al sp⟩ → TensorStore.readLoc sp x y z = some l →
    InUnion L c l → g = storeLeader L c ∧
      1 ≤ okPolls (Bar.state.loc L c) ((X.tr g).take i) ∧ StoreClass L X c g i l
  /-- The sixth and the eighth `bar.sync 0` of a thread (1402 and 3775) directly follow a
  `fence.proxy.async.shared::cta` (1401 and 3774). -/
  bar_fence : ∀ {g e pc : Nat} {cnt : Option Nat} {mode : BarMode},
    X.get (g, e) = some ⟨pc, .bar 0 cnt mode⟩ →
    bar0Before X (g, e) = 5 ∨ bar0Before X (g, e) = 7 →
      0 < e ∧ ∃ pcf, X.get (g, e - 1) =
        some ⟨pcf, .fenceProxy (.async (some (.shared .cta))) none⟩
  /-- Between a store of the store leader and a later `bar.sync 0` of the leader, the leader
  executes a `.read` bulk-group wait that covers the store (3093, 3833). -/
  store_bar_wait : ∀ {c k e pc addr pce : Nat} {cnt : Option Nat} {mode : BarMode}
    {s : TensorStore.Spec}, X.get (storeLeader L c, k) = some ⟨pc, .tensorStore addr s⟩ →
    k < e → X.get (storeLeader L c, e) = some ⟨pce, .bar 0 cnt mode⟩ →
      ∃ w, k < w ∧ w < e ∧ BulkWaitsFor X .read (storeLeader L c, k) (storeLeader L c, w)
  /-- After the tile loop (seven `bar.sync 0`) a compute thread has polled `loadFull s`
  successfully once for each use of stage `s`. -/
  polled : ∀ {c e : Nat} {ev : Event} (s : Fin 3) (a : Fin 128), c < L.grid →
    X.get (computeThread L c a, e) = some ev → 7 ≤ bar0Before X (computeThread L c a, e) →
      uses 3 (T c) s ≤
        okPolls ((Bar.loadFull s).loc L c) ((X.tr (computeThread L c a)).take e)

variable {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}
  {T : Nat → Nat} {O : Owners}

/-! ## Helpers -/

/-- A one-byte footprint covers its own location only. -/
theorem covers_one {a : Acc} {l : Loc} (hs : a.size = 1) (h : a.Covers l) : a.loc = l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases l with ⟨sp, ct, ad⟩
  rcases hloc : a.loc with ⟨sp', ct', ad'⟩
  rw [hloc] at h1 h2 h3 h4
  simp only at h1 h2 h3 h4
  subst h1 h2
  congr
  omega

/-- The event of a thread access: a read, a write or an atomic. -/
theorem access_kind {e : EvId} {a : Acc} {w : Bool} (h : X.Access e a w) :
    ∃ ev, X.get e = some ev ∧ ev.acc.isSome ∧ Execution.isBarId 0 ev = false := by
  rcases h with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨o, n, pc, he⟩ <;>
    exact ⟨_, he, rfl, rfl⟩

/-- **The kinds of operation that touch a byte of the union region**: a thread access, a byte
write of a tensor load, or a source read of a tensor store. Every other asynchronous stage
touches global memory or needs an instruction the kernel does not have. -/
theorem intent_cases (hN : NoEvents K X) {ref : Ref} {a : Acc} {w : Bool} {l : Loc} {c : Nat}
    (hi : X.Intent ref a w) (ha : a.Covers l) (hl : InUnion L c l) :
    (∃ g i, ref = .thread (g, i) ∧ X.Access (g, i) a w) ∨
    (∃ g i pc al sp x y z, ref = .async (g, i) (.write (.load x y z)) ∧ w = true ∧
      X.get (g, i) = some ⟨pc, .tensorIssue al sp⟩ ∧ TensorCopy.writeLoc sp x y z = some l) ∨
    (∃ g i pc al sp x y z, ref = .async (g, i) (.read (.store x y z)) ∧ w = false ∧
      X.get (g, i) = some ⟨pc, .tensorStore al sp⟩ ∧ TensorStore.readLoc sp x y z = some l) := by
  have hsh : a.loc.space = .shared := ha.1.symm.trans hl.1
  rcases ref with ⟨g, i⟩ | ⟨⟨g, i⟩, p⟩
  · exact .inl ⟨g, i, rfl, hi⟩
  · obtain ⟨hw, hfp⟩ := hi
    cases p with
    | mmaRead isB idx =>
      obtain ⟨-, hfp⟩ := hfp
      rcases hfp with ⟨d, sp, acc, mask, ⟨pc, he⟩, -⟩ | ⟨c', k', cta, ⟨pc, he⟩, -⟩
      · exact (hN.tc _ _ _ he).elim
      · exact (hN.tc _ _ _ he).elim
    | readStore x y k =>
      obtain ⟨sp, addr, ⟨pc, he⟩, hloc, hsz⟩ := hfp
      rw [covers_one hsz ha] at hloc
      exact .inr (.inr ⟨g, i, pc, addr, sp, x, y, k, rfl, hw, he, hloc⟩)
    | writeLoad x y k =>
      obtain ⟨sp, addr, ⟨pc, he⟩, hloc, hsz⟩ := hfp
      rw [covers_one hsz ha] at hloc
      exact .inr (.inl ⟨g, i, pc, addr, sp, x, y, k, rfl, hw, he, hloc⟩)
    | readLoad x y k =>
      obtain ⟨sp, addr, -, hloc, -⟩ := hfp
      rw [Execution.tensor_readLoc_global hloc] at hsh
      cases hsh
    | readPrefetch x y k =>
      obtain ⟨sp, addr, -, hloc, -⟩ := hfp
      rw [TensorTransfer.sourceLoc_global hloc] at hsh
      cases hsh
    | readCopy =>
      rcases hfp with ⟨s, hcopy, -⟩ | hb
      · exact (hN.copy _ _ hcopy).elim
      · exact (hN.prefetch _ _ hb).elim
    | writeStore x y k =>
      obtain ⟨sp, addr, -, hloc, -⟩ := hfp
      rw [Execution.store_writeLoc_global hloc] at hsh
      cases hsh
    | oldStore x y k =>
      obtain ⟨sp, addr, -, -, hloc, -⟩ := hfp
      rw [Execution.store_writeLoc_global hloc] at hsh
      cases hsh
    | writeCta c' =>
      obtain ⟨s, tg, hcl, -⟩ := hfp
      exact (hN.clc _ _ _ hcl).elim
    | writeCopy =>
      obtain ⟨s, hcopy, -⟩ := hfp
      exact (hN.copy _ _ hcopy).elim
    | writeElem j =>
      obtain ⟨s, hcopy, -⟩ := hfp
      exact (hN.copy _ _ hcopy).elim
    | oldElem j =>
      obtain ⟨s, r, hcopy, -⟩ := hfp
      exact (hN.copy _ _ hcopy).elim
    | _ => exact hfp.elim

/-- A byte lies in one input buffer. -/
theorem input_stage_unique {c s s' : Nat} {l : Loc} (h : InInput L c s l)
    (h' : InInput L c s' l) : s = s' := by
  simp only [InInput, InShared] at h h'
  omega

/-- A byte lies in one output buffer. -/
theorem output_stage_unique {c o o' : Nat} {l : Loc} (h : InOutput L c o l)
    (h' : InOutput L c o' l) : o = o' := by
  simp only [InOutput, InShared] at h h'
  omega

/-- **A passed `bar.sync 0` has every thread's arrival of its ordinal**: when thread `h` has an
event after its `bar.sync 0` with `q` earlier ones, every thread `g` of the CTA has made its
`bar.sync 0` with `q` earlier ones. -/
theorem BarFacts.peer_bar0 (hB : BarFacts L X T) (hX : Consistent L K A mem0 X)
    (hb : L.block = 192) {g h k q : Nat} (hg : g < L.threads)
    (hcta : g / L.block = h / L.block) (hk : k < (X.tr h).length)
    (hq : q + 1 ≤ bar0Before X (h, k)) :
    ∃ e pc md, X.get (g, e) = some ⟨pc, .bar 0 none md⟩ ∧ bar0Before X (g, e) = q := by
  obtain ⟨j, pc, hjk, hbar, hord⟩ := hB.nth_bar0 hX hq
  have hh : h < L.threads := V5.Frame.lt_of_get hX hbar
  have hq9 : q + 1 ≤ 9 := by
    have h9 := hB.bar0_le hh
    have hm := countP_take_mono (Execution.isBarId 0) (X.tr h) hk.le
    rw [List.take_length] at hm
    unfold bar0Before at hq
    simp only at hq
    omega
  obtain ⟨i, pc', md, hi, hio⟩ := (hB.sources0 hb).member_arrival_any hX (shape0 hb) hbar
    (show j + 1 < (X.tr h).length by omega) (g := g) hcta
    (Finset.mem_range.mpr (by rw [hb]; omega)) (by
      rintro ⟨jx, pcx, hx⟩
      have h9 := hB.bar0_exit hg hx
      obtain ⟨i, pci, -, hi, hio⟩ := hB.nth_bar0 hX (g := g) (k := (X.tr g).length) (q := q)
        (by rw [List.take_length, h9]; exact hq9)
      exact ⟨i, pci, .sync, hi, hio.trans hord.symm⟩)
  exact ⟨i, pc', md, hi, hio.trans hord⟩

/-- **The proxy fence between an access and the next publishing CTA barrier.** An access of
thread `g` with at most `q` `bar.sync 0` before it (`q` is 5 or 7) is followed, once a thread
`h` of the CTA has passed its `bar.sync 0` with `q` earlier ones, by a proxy fence of `g` with
fewer `bar.sync 0` up to it than `h` has. -/
theorem UnionFacts.fence_before (U : UnionFacts L X T O) (hB : BarFacts L X T)
    (hX : Consistent L K A mem0 X) (hb : L.block = 192) {g i h k q : Nat} {a : Acc} {w : Bool}
    (hacc : X.Access (g, i) a w) (hq : q = 5 ∨ q = 7) (hi : bar0Before X (g, i) ≤ q)
    (hcta : g / L.block = h / L.block) (hk : k < (X.tr h).length)
    (hlt : q + 1 ≤ bar0Before X (h, k)) :
    ∃ f pcf, i < f ∧
      X.get (g, f) = some ⟨pcf, .fenceProxy (.async (some (.shared .cta))) none⟩ ∧
      bar0UpTo X (g, f) < bar0Before X (h, k) := by
  obtain ⟨ev, hev, hacc', hnb⟩ := access_kind hacc
  have hg := V5.Frame.lt_of_get hX hev
  obtain ⟨e, pc, md, he, heq⟩ := hB.peer_bar0 hX hb hg hcta hk hlt
  obtain ⟨hpos, pcf, hf⟩ := U.bar_fence he (by
    rcases hq with rfl | rfl
    · exact .inl heq
    · exact .inr heq)
  have hie : i < e := by
    by_contra hcon
    have hei : e < i := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_gt hcon) with h1 | h1
      · exact h1
      · subst h1
        rw [hev] at he
        cases he
        simp [Execution.isBarId] at hnb
    have h1 := V5.Core.countP_take_succ (p := Execution.isBarId 0) he (by simp [Execution.isBarId])
    have h2 := countP_take_mono (Execution.isBarId 0) (X.tr g) (show e + 1 ≤ i from hei)
    unfold bar0Before at hi heq
    simp only at hi heq
    omega
  have hne : i ≠ e - 1 := by
    intro h1
    rw [h1, hf] at hev
    cases hev
    simp [Event.acc] at hacc'
  refine ⟨e - 1, pcf, by omega, hf, ?_⟩
  unfold bar0UpTo
  unfold bar0Before at heq hlt ⊢
  simp only at heq hlt ⊢
  rw [show e - 1 + 1 = e by omega]
  omega

/-! ## Two thread accesses -/

/-- A compute thread's write of an output buffer and the store leader's generic read of it are
ordered through the store pipeline, one way or the other by the counts. -/
theorem output_leader (hSt : StoreFacts L X) (hI : InitFacts L X) (hB : BarFacts L X T)
    (hN : NoEvents K X) (hX : Consistent L K A mem0 X) (hb : L.block = 192) {c : Nat}
    (hc : c < L.grid) {o o' : Fin 2} (ga : Fin 128) {i k : Nat} {l : Loc}
    (hl1 : InOutput L c o.val l) (hl2 : InOutput L c o'.val l)
    (hi : i < (X.tr (computeThread L c ga)).length) (hk : k < (X.tr (storeLeader L c)).length)
    (hgt1 : arrivals ((Bar.storeFull o).loc L c) ((X.tr (computeThread L c ga)).take i) + 1 ≤
      okPolls ((Bar.storeEmpty o).loc L c) ((X.tr (computeThread L c ga)).take i))
    (hgt2 : arrivals ((Bar.storeEmpty o').loc L c) ((X.tr (storeLeader L c)).take k) + 1 ≤
      okPolls ((Bar.storeFull o').loc L c) ((X.tr (storeLeader L c)).take k)) :
    modelCausality L X l (.thread (computeThread L c ga, i)) (.thread (storeLeader L c, k)) ∨
      modelCausality L X l (.thread (storeLeader L c, k))
        (.thread (computeThread L c ga, i)) := by
  obtain rfl : o = o' := Fin.ext (output_stage_unique hl1 hl2)
  by_cases h : arrivals ((Bar.storeFull o).loc L c) ((X.tr (computeThread L c ga)).take i) + 1 ≤
      okPolls ((Bar.storeFull o).loc L c) ((X.tr (storeLeader L c)).take k)
  · exact .inl (output_before_leader hSt hI hB hN hX hb hc o ga le_rfl hk h)
  · exact .inr (leader_before_output hSt hI hB hN hX hb hc o ga le_rfl hi (by omega))

/-- **Two conflicting thread accesses of a byte of the union region are ordered.** -/
theorem UnionFacts.thread_thread (U : UnionFacts L X T O) (hSt : StoreFacts L X)
    (hI : InitFacts L X) (hB : BarFacts L X T) (hN : NoEvents K X)
    (hX : Consistent L K A mem0 X) (hb : L.block = 192) {c g i h k : Nat} {a b : Acc}
    {w w' : Bool} {l : Loc} (he : X.Access (g, i) a w) (hf : X.Access (h, k) b w')
    (hne : (g, i) ≠ (h, k)) (hw : w = true ∨ w' = true) (ha : a.Covers l) (hb' : b.Covers l)
    (hl : InUnion L c l) :
    modelCausality L X l (.thread (g, i)) (.thread (h, k)) ∨
      modelCausality L X l (.thread (h, k)) (.thread (g, i)) := by
  obtain ⟨hgc, -, hce⟩ := U.thread he ha hl
  obtain ⟨hhc, -, hcf⟩ := U.thread hf hb' hl
  obtain ⟨ev1, hev1, -, -⟩ := access_kind he
  obtain ⟨ev2, hev2, -, -⟩ := access_kind hf
  have hg := V5.Frame.lt_of_get hX hev1
  have hh := V5.Frame.lt_of_get hX hev2
  have hc : c < L.grid := hgc ▸ cta_lt hb hg
  have hi : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp hev1).1
  have hk : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp hev2).1
  rcases Nat.lt_trichotomy (bar0Before X (g, i)) (bar0Before X (h, k)) with hlt | heq | hgt
  · exact .inl (bar_before hB hX hb ⟨hg, hh, hgc.trans hhc.symm⟩ hk
      (by rw [bar0UpTo_of_access he]; exact hlt))
  · -- the same phase
    have same : g = h → modelCausality L X l (.thread (g, i)) (.thread (h, k)) ∨
        modelCausality L X l (.thread (h, k)) (.thread (g, i)) := by
      intro hgh
      subst hgh
      rcases Nat.lt_trichotomy i k with h1 | h1 | h1
      · exact .inl (same_thread he hf h1 ha hb')
      · exact absurd (by rw [h1]) hne
      · exact .inr (same_thread hf he h1 hb' ha)
    rcases hce with ⟨hw1, hb1⟩ | ⟨a1, s1, hg1, hw1, hb1, hl1, hgt1⟩ |
      ⟨a1, o1, hg1, hw1, hb1, hl1, hgt1, hown1⟩ | ⟨o1, hg1, hw1, hb1, hl1, hgt1⟩ |
      ⟨a1, hg1, hw1, hb1, hown1⟩
    · rcases hcf with ⟨hw2, hb2⟩ | ⟨a2, s2, hg2, hw2, hb2, hl2, hgt2⟩ |
        ⟨a2, o2, hg2, hw2, hb2, hl2, hgt2, hown2⟩ | ⟨o2, hg2, hw2, hb2, hl2, hgt2⟩ |
        ⟨a2, hg2, hw2, hb2, hown2⟩
      · subst hw1 hw2
        simp at hw
      all_goals omega
    · rcases hcf with ⟨hw2, hb2⟩ | ⟨a2, s2, hg2, hw2, hb2, hl2, hgt2⟩ |
        ⟨a2, o2, hg2, hw2, hb2, hl2, hgt2, hown2⟩ | ⟨o2, hg2, hw2, hb2, hl2, hgt2⟩ |
        ⟨a2, hg2, hw2, hb2, hown2⟩
      · omega
      · subst hw1 hw2
        simp at hw
      · exact (input_output_apart s1.isLt hl1 hl2).elim
      · subst hw1 hw2
        simp at hw
      · omega
    · rcases hcf with ⟨hw2, hb2⟩ | ⟨a2, s2, hg2, hw2, hb2, hl2, hgt2⟩ |
        ⟨a2, o2, hg2, hw2, hb2, hl2, hgt2, hown2⟩ | ⟨o2, hg2, hw2, hb2, hl2, hgt2⟩ |
        ⟨a2, hg2, hw2, hb2, hown2⟩
      · omega
      · exact (input_output_apart s2.isLt hl2 hl1).elim
      · obtain rfl : a1 = a2 := Fin.ext (hown1.symm.trans hown2)
        exact same (hg1.trans hg2.symm)
      · subst hg1 hg2
        exact output_leader hSt hI hB hN hX hb hc a1 hl1 hl2 hi hk hgt1 hgt2
      · omega
    · rcases hcf with ⟨hw2, hb2⟩ | ⟨a2, s2, hg2, hw2, hb2, hl2, hgt2⟩ |
        ⟨a2, o2, hg2, hw2, hb2, hl2, hgt2, hown2⟩ | ⟨o2, hg2, hw2, hb2, hl2, hgt2⟩ |
        ⟨a2, hg2, hw2, hb2, hown2⟩
      · omega
      · subst hw1 hw2
        simp at hw
      · subst hg1 hg2
        exact (output_leader hSt hI hB hN hX hb hc a2 hl2 hl1 hk hi hgt2 hgt1).symm
      · subst hw1 hw2
        simp at hw
      · omega
    · rcases hcf with ⟨hw2, hb2⟩ | ⟨a2, s2, hg2, hw2, hb2, hl2, hgt2⟩ |
        ⟨a2, o2, hg2, hw2, hb2, hl2, hgt2, hown2⟩ | ⟨o2, hg2, hw2, hb2, hl2, hgt2⟩ |
        ⟨a2, hg2, hw2, hb2, hown2⟩
      · omega
      · omega
      · omega
      · omega
      · obtain rfl : a1 = a2 := Fin.ext (hown1.symm.trans hown2)
        exact same (hg1.trans hg2.symm)
  · exact .inr (bar_before hB hX hb ⟨hh, hg, hhc.trans hgc.symm⟩ hi
      (by rw [bar0UpTo_of_access hf]; exact hgt))

/-! ## A tensor load and a thread access -/

/-- An event that is no `bar.sync 0` and has no more `bar.sync 0` before it than a `bar.sync 0`
event of its thread comes before that event. -/
theorem before_bar {g i e pc : Nat} {cnt : Option Nat} {mode : BarMode} {ev : Event}
    (he : X.get (g, e) = some ⟨pc, .bar 0 cnt mode⟩) (hev : X.get (g, i) = some ev)
    (hnb : Execution.isBarId 0 ev = false)
    (hle : bar0Before X (g, i) ≤ bar0Before X (g, e)) : i < e := by
  by_contra hcon
  have hei : e < i := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_gt hcon) with h1 | h1
    · exact h1
    · subst h1
      rw [hev] at he
      cases he
      simp [Execution.isBarId] at hnb
  have h1 := V5.Core.countP_take_succ (p := Execution.isBarId 0) he (by simp [Execution.isBarId])
  have h2 := countP_take_mono (Execution.isBarId 0) (X.tr g) (show e + 1 ≤ i from hei)
  unfold bar0Before at hle
  simp only at hle
  omega

/-- The footprint of a byte write of a load covers its byte. -/
theorem load_covers {g i pc al x y z : Nat} {sp : TensorCopy.Spec} {l : Loc}
    (hiss : X.get (g, i) = some ⟨pc, .tensorIssue al sp⟩)
    (hwl : TensorCopy.writeLoc sp x y z = some l) :
    AsyncCovers X (g, i) (.write (.load x y z)) l :=
  ⟨{ loc := l, size := 1 }, true, ⟨rfl, sp, al, ⟨pc, hiss⟩, hwl, rfl⟩,
    ⟨rfl, rfl, le_rfl, Nat.lt_succ_self _⟩⟩

/-- The footprint of a source read of a store covers its byte. -/
theorem store_covers {g i pc al x y z : Nat} {sp : TensorStore.Spec} {l : Loc}
    (hiss : X.get (g, i) = some ⟨pc, .tensorStore al sp⟩)
    (hrl : TensorStore.readLoc sp x y z = some l) :
    AsyncCovers X (g, i) (.read (.store x y z)) l :=
  ⟨{ loc := l, size := 1 }, false, ⟨rfl, sp, al, ⟨pc, hiss⟩, hrl, rfl⟩,
    ⟨rfl, rfl, le_rfl, Nat.lt_succ_self _⟩⟩

/-- An issue of a load has fewer earlier issues on its barrier than the thread has in all. -/
theorem issues_lt {g i pc al : Nat} {sp : TensorCopy.Spec} {m : Loc}
    (hiss : X.get (g, i) = some ⟨pc, .tensorIssue al sp⟩) (hm : sp.mbar = m) :
    ((X.tr g).take i).countP (issuesTo m) + 1 ≤ (X.tr g).countP (issuesTo m) := by
  have h1 := V5.Core.countP_take_succ (p := issuesTo m) hiss (by simp [issuesTo, hm])
  have h2 := (List.take_sublist (i + 1) (X.tr g)).countP_le (p := issuesTo m)
  omega

section pairs
variable (U : UnionFacts L X T O) (hF : LifeFacts L X T) (hLd : LoadFacts L X)
  (hSt : StoreFacts L X) (hS : StateFacts L X) (hI : InitFacts L X) (hB : BarFacts L X T)
  (hN : NoEvents K X) (hX : Consistent L K A mem0 X) (hb : L.block = 192)
include U hF hLd hSt hS hI hB hN hX hb

omit hSt in
/-- **A byte write of a tensor load and a thread access of the same byte are ordered.** -/
theorem UnionFacts.load_thread {c gl il pc al x y z h k : Nat} {sp : TensorCopy.Spec}
    {b : Acc} {w' : Bool} {l : Loc}
    (hiss : X.get (gl, il) = some ⟨pc, .tensorIssue al sp⟩)
    (hwl : TensorCopy.writeLoc sp x y z = some l) (hf : X.Access (h, k) b w')
    (hb' : b.Covers l) (hl : InUnion L c l) :
    modelCausality L X l (.async (gl, il) (.write (.load x y z))) (.thread (h, k)) ∨
      modelCausality L X l (.thread (h, k)) (.async (gl, il) (.write (.load x y z))) := by
  have hcov := load_covers hiss hwl
  obtain ⟨hhc, hpoll, hcf⟩ := U.thread hf hb' hl
  have hcl := U.load hiss hwl hl
  obtain ⟨ev2, hev2, -, -⟩ := access_kind hf
  have hh := V5.Frame.lt_of_get hX hev2
  have hgl := V5.Frame.lt_of_get hX hiss
  have hc : c < L.grid := hhc ▸ cta_lt hb hh
  have hk : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp hev2).1
  have hil : il < (X.tr gl).length := (List.getElem?_eq_some_iff.mp hiss).1
  have hldiv : loadLeader L c / L.block = c := thr_div hb (by decide)
  rcases hcl with ⟨hm, hblock⟩ | ⟨s, hm, hbar, hlin, hpiece, hpollL⟩
  · -- a load of the initial state: the thread polled the state barrier
    obtain ⟨rfl, -, -⟩ := hS.issue hgl hiss hm
    obtain ⟨j, pcw, par, acq, sc, hjk, hw, -⟩ :=
      MbarRing.UnitHandoff.exists_poll (X := X) (c := 0) hpoll
    exact .inl (init_before_thread hS hI hB hN hX hb hc hiss hm hw hjk hk hcov)
  · obtain ⟨rfl, -, hge, -⟩ := hLd.full_issue hgl hiss hm
    rcases hcf with ⟨hw2, hb2⟩ | ⟨a2, s2, hg2, hw2, hb2, hl2, hgt2⟩ |
      ⟨a2, o2, hg2, hw2, hb2, hl2, hgt2, hown2⟩ | ⟨o2, hg2, hw2, hb2, hl2, hgt2⟩ |
      ⟨a2, hg2, hw2, hb2, hown2⟩
    · -- an early read: the thread's fence 1401, then the CTA barrier
      obtain ⟨f, pcf, hif, hfget, hlt⟩ := U.fence_before hB hX hb hf (.inl rfl) hb2
        (hhc.trans hldiv.symm) hil (by omega)
      exact .inr (publish_of_bar (hB.handoff0 hX hb) hif hfget
        ⟨hh, hgl, hhc.trans hldiv.symm⟩ hil hlt hl.1 (hl.2.1.trans hhc.symm) hcov)
    · -- a read of the input buffer
      obtain rfl : s = s2 := Fin.ext (input_stage_unique hlin hl2)
      subst hg2
      by_cases hq : ((X.tr (loadLeader L c)).take il).countP
          (issuesTo ((Bar.loadFull s).loc L c)) / 70 + 1 ≤
          okPolls ((Bar.loadFull s).loc L c) ((X.tr (computeThread L c a2)).take k)
      · exact .inl (load_before_thread hLd hI hB hN hX hb hc s hiss hm a2 hk hq hcov)
      · exact .inr (hLd.publish_input hI hB hN hX hb hc s a2 hf hb' hl2 le_rfl hil
          (by omega) hcov)
    · exact (input_output_apart s.isLt hlin hl2).elim
    · exact (input_output_apart s.isLt hlin hl2).elim
    · -- a write of the final state: the thread polled every use
      subst hg2
      have hp := U.polled s a2 hc hev2 (by omega)
      have h1 := hF.full_issues s hc
      have h2 := issues_lt hiss hm
      exact .inl (load_before_thread hLd hI hB hN hX hb hc s hiss hm a2 hk (by omega) hcov)

omit hF hLd hS in
/-- **A source read of a tensor store and a thread write of the same byte are ordered.** -/
theorem UnionFacts.store_thread {c gs is pc al x y z h k : Nat} {sp : TensorStore.Spec}
    {b : Acc} {l : Loc} (hiss : X.get (gs, is) = some ⟨pc, .tensorStore al sp⟩)
    (hrl : TensorStore.readLoc sp x y z = some l) (hf : X.Access (h, k) b true)
    (hb' : b.Covers l) (hl : InUnion L c l) :
    modelCausality L X l (.async (gs, is) (.read (.store x y z))) (.thread (h, k)) ∨
      modelCausality L X l (.thread (h, k)) (.async (gs, is) (.read (.store x y z))) := by
  have hcov := store_covers hiss hrl
  obtain ⟨rfl, hpollS, hcs⟩ := U.store hiss hrl hl
  obtain ⟨hhc, -, hcf⟩ := U.thread hf hb' hl
  obtain ⟨ev2, hev2, -, -⟩ := access_kind hf
  have hh := V5.Frame.lt_of_get hX hev2
  have hgs := V5.Frame.lt_of_get hX hiss
  have hc : c < L.grid := hhc ▸ cta_lt hb hh
  have hk : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp hev2).1
  have his : is < (X.tr (storeLeader L c)).length := (List.getElem?_eq_some_iff.mp hiss).1
  have hsdiv : storeLeader L c / L.block = c := thr_div hb (by decide)
  -- the final-state stores: the thread's fence 3774, then the CTA barrier
  have hfinal : bar0Before X (storeLeader L c, is) = 8 → bar0Before X (h, k) ≤ 7 →
      modelCausality L X l (.thread (h, k))
        (.async (storeLeader L c, is) (.read (.store x y z))) := by
    intro h8 h7
    obtain ⟨f, pcf, hif, hfget, hlt⟩ := U.fence_before hB hX hb hf (.inr rfl) h7
      (hhc.trans hsdiv.symm) his (by omega)
    exact publish_of_bar (hB.handoff0 hX hb) hif hfget ⟨hh, hgs, hhc.trans hsdiv.symm⟩ his hlt
      hl.1 (hl.2.1.trans hhc.symm) hcov
  rcases hcf with ⟨hw2, hb2⟩ | ⟨a2, s2, hg2, hw2, hb2, hl2, hgt2⟩ |
    ⟨a2, o2, hg2, hw2, hb2, hl2, hgt2, hown2⟩ | ⟨o2, hg2, hw2, hb2, hl2, hgt2⟩ |
    ⟨a2, hg2, hw2, hb2, hown2⟩
  · cases hw2
  · cases hw2
  · -- a write of the output buffer
    rcases hcs with ⟨o, hbar, hlo, hgate⟩ | hbar8
    · obtain rfl : o = o2 := Fin.ext (output_stage_unique hlo hl2)
      subst hg2
      by_cases hq : arrivals ((Bar.storeFull o).loc L c)
          ((X.tr (computeThread L c a2)).take k) + 1 ≤
          okPolls ((Bar.storeFull o).loc L c) ((X.tr (storeLeader L c)).take is)
      · exact .inr (hSt.publish_output hI hB hN hX hb hc o a2 hf hb' hl2 le_rfl his hq hcov)
      · exact .inl (hSt.release_output hI hB hN hX hb hc o a2 hiss hrl hlo le_rfl hk
          (by omega) hcov)
    · exact .inr (hfinal hbar8 (by omega))
  · cases hw2
  · -- a write of the final state
    rcases hcs with ⟨o, hbar, hlo, hgate⟩ | hbar8
    · -- the leader's group wait before its seventh `bar.sync 0`
      obtain ⟨e, pce, md, he, heq⟩ := hB.peer_bar0 hX hb hgs (hsdiv.trans hhc.symm) hk
        (show 6 + 1 ≤ bar0Before X (h, k) by omega)
      have hise : is < e := before_bar he hiss rfl (by omega)
      obtain ⟨w, hkw, hwe, hwait⟩ := U.store_bar_wait hiss hise he
      have hel : e < (X.tr (storeLeader L c)).length := (List.getElem?_eq_some_iff.mp he).1
      refine .inl (release_of_bar hX (hB.handoff0 hX hb) hwait (by omega)
        ⟨hgs, hh, hsdiv.trans hhc.symm⟩ hk ?_ hcov)
      have hm := countP_take_mono (Execution.isBarId 0) (X.tr (storeLeader L c))
        (show w + 1 ≤ e from hwe)
      unfold bar0UpTo
      unfold bar0Before at heq hb2 ⊢
      simp only at heq hb2 ⊢
      omega
    · exact .inr (hfinal hbar8 (by omega))

omit U hF hLd hSt hS hI hB hN hX hb in
/-- Two byte writes of one load at one byte are one stage: distinct slots of a load have
distinct bytes. -/
theorem same_load {g i x y z x' y' z' : Nat} {sp : TensorCopy.Spec} {l : Loc}
    (hw1 : TensorCopy.writeLoc sp x y z = some l)
    (hw2 : TensorCopy.writeLoc sp x' y' z' = some l) :
    (Ref.async (g, i) (.write (.load x y z))) = .async (g, i) (.write (.load x' y' z')) := by
  obtain ⟨s1, hs1, hl1⟩ := Option.map_eq_some_iff.mp hw1
  obtain ⟨s2, hs2, hl2⟩ := Option.map_eq_some_iff.mp hw2
  have hslot : s1 = s2 :=
    TensorTransfer.sharedByte_injective _ _ (congrArg Loc.addr (hl1.trans hl2.symm))
  obtain ⟨a1, a2, a3⟩ := TensorCopy.slotAt_coordinates hs1
  obtain ⟨b1, b2, b3⟩ := TensorCopy.slotAt_coordinates hs2
  subst hslot
  rw [← a1, ← a2, ← a3, ← b1, ← b2, ← b3]

omit hF hSt in
/-- **Two byte writes of tensor loads at one byte are ordered.** -/
theorem UnionFacts.load_load {c g1 i1 pc1 al1 x y z g2 i2 pc2 al2 x' y' z' : Nat}
    {sp1 sp2 : TensorCopy.Spec} {l : Loc}
    (h1 : X.get (g1, i1) = some ⟨pc1, .tensorIssue al1 sp1⟩)
    (hw1 : TensorCopy.writeLoc sp1 x y z = some l)
    (h2 : X.get (g2, i2) = some ⟨pc2, .tensorIssue al2 sp2⟩)
    (hw2 : TensorCopy.writeLoc sp2 x' y' z' = some l)
    (hne : (Ref.async (g1, i1) (.write (.load x y z))) ≠
      .async (g2, i2) (.write (.load x' y' z')))
    (hl : InUnion L c l) :
    modelCausality L X l (.async (g1, i1) (.write (.load x y z)))
        (.async (g2, i2) (.write (.load x' y' z'))) ∨
      modelCausality L X l (.async (g2, i2) (.write (.load x' y' z')))
        (.async (g1, i1) (.write (.load x y z))) := by
  have hcov1 := load_covers h1 hw1
  have hcov2 := load_covers h2 hw2
  have hc1 := U.load h1 hw1 hl
  have hc2 := U.load h2 hw2 hl
  have hg1 := V5.Frame.lt_of_get hX h1
  have hg2 := V5.Frame.lt_of_get hX h2
  have hk1 : i1 < (X.tr g1).length := (List.getElem?_eq_some_iff.mp h1).1
  have hk2 : i2 < (X.tr g2).length := (List.getElem?_eq_some_iff.mp h2).1
  -- one issue: the two stages are the same
  have hsame : g1 = g2 → i1 = i2 → False := by
    rintro rfl rfl
    rw [h1] at h2
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorIssue.injEq] at h2
    obtain ⟨-, -, rfl⟩ := h2
    exact hne (same_load hw1 hw2)
  have hldiv : loadLeader L c / L.block = c := thr_div hb (by decide)
  rcases hc1 with ⟨hm1, hblock1⟩ | ⟨s1, hm1, hbar1, hl1, hpiece1, hpoll1⟩
  · obtain ⟨rfl, -, -⟩ := hS.issue hg1 h1 hm1
    have hc : c < L.grid := by
      have := cta_lt hb hg1
      rwa [hldiv] at this
    rcases hc2 with ⟨hm2, hblock2⟩ | ⟨s2, hm2, hbar2, hl2, hpiece2, hpoll2⟩
    · -- two loads of the initial state write different blocks
      obtain ⟨rfl, -, -⟩ := hS.issue hg2 h2 hm2
      exact (hsame rfl (nthEv_unique (p := issuesTo (Bar.state.loc L c)) h1
        (by simp [issuesTo, hm1]) h2 (by simp [issuesTo, hm2])
        (hblock1.symm.trans hblock2))).elim
    · obtain ⟨rfl, -, -, -⟩ := hLd.full_issue hg2 h2 hm2
      obtain ⟨j, pcw, par, acq, sc, hjk, hw, -⟩ :=
        MbarRing.UnitHandoff.exists_poll (X := X) (c := 0) hpoll2
      exact .inl (init_before_async hS hI hB hN hX hb hc h1 hm1 hw hjk hk2 hcov1 hcov2)
  · obtain ⟨rfl, -, hge1, -⟩ := hLd.full_issue hg1 h1 hm1
    have hc : c < L.grid := by
      have := cta_lt hb hg1
      rwa [hldiv] at this
    rcases hc2 with ⟨hm2, hblock2⟩ | ⟨s2, hm2, hbar2, hl2, hpiece2, hpoll2⟩
    · obtain ⟨rfl, -, -⟩ := hS.issue hg2 h2 hm2
      obtain ⟨j, pcw, par, acq, sc, hjk, hw, -⟩ :=
        MbarRing.UnitHandoff.exists_poll (X := X) (c := 0) hpoll1
      exact .inr (init_before_async hS hI hB hN hX hb hc h2 hm2 hw hjk hk1 hcov2 hcov1)
    · -- two loads of tiles
      obtain rfl : s1 = s2 := Fin.ext (input_stage_unique hl1 hl2)
      obtain ⟨rfl, -, hge2, -⟩ := hLd.full_issue hg2 h2 hm2
      rcases Nat.lt_trichotomy
          (((X.tr (loadLeader L c)).take i1).countP
            (issuesTo ((Bar.loadFull s1).loc L c)) / 70)
          (((X.tr (loadLeader L c)).take i2).countP
            (issuesTo ((Bar.loadFull s1).loc L c)) / 70) with hlt | heq | hgt
      · exact .inl (load_before_load hLd hI hB hN hX hb hc s1 h1 hm1 hk2 (by omega)
          hcov1 hcov2)
      · -- one tile: different loads write different pieces
        refine (hsame rfl (nthEv_unique (p := issuesTo ((Bar.loadFull s1).loc L c)) h1
          (by simp [issuesTo, hm1]) h2 (by simp [issuesTo, hm2]) ?_)).elim
        have hp := hpiece1.symm.trans hpiece2
        omega
      · exact .inr (load_before_load hLd hI hB hN hX hb hc s1 h2 hm2 hk1 (by omega)
          hcov2 hcov1)

omit hSt in
/-- **A byte write of a tensor load is visible to a source read of a tensor store of the same
byte.** -/
theorem UnionFacts.load_store {c g1 i1 pc1 al1 x y z g2 i2 pc2 al2 x' y' z' : Nat}
    {sp1 : TensorCopy.Spec} {sp2 : TensorStore.Spec} {l : Loc}
    (h1 : X.get (g1, i1) = some ⟨pc1, .tensorIssue al1 sp1⟩)
    (hw1 : TensorCopy.writeLoc sp1 x y z = some l)
    (h2 : X.get (g2, i2) = some ⟨pc2, .tensorStore al2 sp2⟩)
    (hr2 : TensorStore.readLoc sp2 x' y' z' = some l) (hl : InUnion L c l) :
    modelCausality L X l (.async (g1, i1) (.write (.load x y z)))
      (.async (g2, i2) (.read (.store x' y' z'))) := by
  have hcov1 := load_covers h1 hw1
  have hcov2 := store_covers h2 hr2
  obtain ⟨rfl, hpollS, hcs⟩ := U.store h2 hr2 hl
  have hc1 := U.load h1 hw1 hl
  have hg1 := V5.Frame.lt_of_get hX h1
  have hg2 := V5.Frame.lt_of_get hX h2
  have hk2 : i2 < (X.tr (storeLeader L c)).length := (List.getElem?_eq_some_iff.mp h2).1
  have hsdiv : storeLeader L c / L.block = c := thr_div hb (by decide)
  have hc : c < L.grid := by
    have := cta_lt hb hg2
    rwa [hsdiv] at this
  rcases hc1 with ⟨hm1, hblock1⟩ | ⟨s, hm1, hbar1, hl1, hpiece1, hpoll1⟩
  · -- a load of the initial state: the store leader polled the state barrier
    obtain ⟨rfl, -, -⟩ := hS.issue hg1 h1 hm1
    obtain ⟨j, pcw, par, acq, sc, hjk, hw, -⟩ :=
      MbarRing.UnitHandoff.exists_poll (X := X) (c := 0) hpollS
    exact init_before_async hS hI hB hN hX hb hc h1 hm1 hw hjk hk2 hcov1 hcov2
  · obtain ⟨rfl, -, -, -⟩ := hLd.full_issue hg1 h1 hm1
    rcases hcs with ⟨o, hbar, hlo, hgate⟩ | hbar8
    · exact (input_output_apart s.isLt hl1 hlo).elim
    · -- a final-state store: compute thread 0 polled the load's use before its eighth
      -- `bar.sync 0`, which the store leader has passed
      have hc0 := computeThread_lt hb hc 0
      have hc0div : computeThread L c 0 / L.block = c := computeThread_div hb 0
      obtain ⟨e, pce, md, he, heq⟩ := hB.peer_bar0 hX hb hc0 (hc0div.trans hsdiv.symm) hk2
        (show 7 + 1 ≤ bar0Before X (storeLeader L c, i2) by omega)
      have hp := U.polled s 0 hc he (by omega)
      have h3 := hF.full_issues s hc
      have h4 := issues_lt h1 hm1
      obtain ⟨j, pcw, par, acq, sc, hje, hw, hu⟩ := MbarRing.UnitHandoff.exists_poll
        (X := X) (m := (Bar.loadFull s).loc L c) (h := computeThread L c 0) (f := e)
        (c := ((X.tr (loadLeader L c)).take i1).countP
          (issuesTo ((Bar.loadFull s).loc L c)) / 70) (by omega)
      have hbc : baseCausality L X (computeThread L c 0, j) (storeLeader L c, i2) := by
        refine hB.handoff0 hX hb _ _ _ _ ⟨hc0, hg2, hc0div.trans hsdiv.symm⟩ hk2 ?_
        have hm := countP_take_mono (Execution.isBarId 0) (X.tr (computeThread L c 0))
          (show j + 1 ≤ e from hje)
        unfold bar0UpTo
        unfold bar0Before at heq hbar8 ⊢
        simp only at heq hbar8 ⊢
        omega
      exact load_before_async hLd hI hB hN hX hb hc s h1 hm1 0 hw hu
        ⟨hg1, hg2, (thr_div hb (by decide)).trans hsdiv.symm⟩ hbc hcov1 hcov2

/-- **Every conflict on the union region of a CTA is ordered**: the case split over the kinds
and classes of the two operations. This is the premise of `Facts.bufOrdered`. -/
theorem UnionFacts.ordered (c : Nat) : ConflictsOrdered L X (InUnion L c) := by
  intro e f a b l hconf ha hb' hl
  obtain ⟨hne, we, wf, hie, hif, hwr, -⟩ := hconf
  rcases intent_cases hN hie ha hl with ⟨g1, i1, rfl, he⟩ |
      ⟨g1, i1, pc1, al1, sp1, x1, y1, z1, rfl, rfl, he, hle⟩ |
      ⟨g1, i1, pc1, al1, sp1, x1, y1, z1, rfl, rfl, he, hle⟩ <;>
    rcases intent_cases hN hif hb' hl with ⟨g2, i2, rfl, hf⟩ |
      ⟨g2, i2, pc2, al2, sp2, x2, y2, z2, rfl, rfl, hf, hlf⟩ |
      ⟨g2, i2, pc2, al2, sp2, x2, y2, z2, rfl, rfl, hf, hlf⟩
  · exact U.thread_thread hSt hI hB hN hX hb he hf (fun h => hne (by rw [h])) hwr ha hb' hl
  · exact (U.load_thread hF hLd hS hI hB hN hX hb hf hlf he ha hl).symm
  · have hw : we = true := by simpa using hwr
    subst hw
    exact (U.store_thread hSt hI hB hN hX hb hf hlf he ha hl).symm
  · exact U.load_thread hF hLd hS hI hB hN hX hb he hle hf hb' hl
  · exact U.load_load hLd hS hI hB hN hX hb he hle hf hlf hne hl
  · exact .inl (U.load_store hF hLd hS hI hB hN hX hb he hle hf hlf hl)
  · have hw : wf = true := by simpa using hwr
    subst hw
    exact U.store_thread hSt hI hB hN hX hb he hle hf hb' hl
  · exact .inr (U.load_store hF hLd hS hI hB hN hX hb hf hlf he hle hl)
  · simp at hwr

end pairs

end PTX.Kernels.FlashKdaFwd.Protocol

end

end

section

public section

/-! # The source bytes of the tensor stores

The progress premise `storeSources` (`Proof/Progress/Progress.lean`) asks, for every byte that
a tensor store reads (`Step.StoreDone.VisibleReadSources`),

1. a write that has been performed, covers the byte and is visible to the store's read of it;
2. that every such write has a defined byte there.

For a store of a full tile the write of (1) is the `stmatrix` write of the byte by the compute
thread that owns it, in the same tile; for a store of the final state it is the owner's
`st.b32` in the epilogue (also with no tile at all: the compute threads then store the
unchanged state). That these writes exist is not a consequence of the classification of the
union region (`UnionFacts` says what an access is, not that it has been made), so it is a
contract of its own:

* `StoreCover L X O`, for the same functions `O : Owners` as `UnionFacts`:
  - `store_in`: every byte a tensor store reads lies in the union region of the issuer's CTA;
  - `out_cover`: at its arrival on `storeFull o` a compute thread has written, since its
    previous arrival on that barrier, every byte of output buffer `o` that it owns;
  - `final_cover`: at its eighth `bar.sync 0` a compute thread has written, after its seventh,
    every byte of the union region that it owns in the final state;
  - `matrix_len`: the write event of a `stmatrix` lane carries 16 bytes;
  - `out_lt`, `final_lt`: the owner of a byte of an output buffer, and the final owner of a
    byte of the union region, is one of the 128 compute threads.
  Each of the first four is about the events of one thread; the last two are about `O` only.
* `UnionFacts.visibleReadSources`: `VisibleReadSources` for every tensor store, from
  `UnionFacts`, `StoreCover`, the store pipeline (`StoreFacts`) and two facts about write
  events (a write event carries as many bytes as its footprint; no atomic). `Export.lean`
  proves them by scans of the code, the first one for every write instruction but the 18
  `stmatrix`, for which it uses `matrix_len`.

Why the writer's event exists when the store is issued: a store of a tile follows the store
leader's successful poll of `storeFull o`, which observed the arrival of every compute thread
(`StoreFacts.full_handoff`), and the owner's arrival follows its writes (`out_cover`); a store
of the final state follows the leader's eighth `bar.sync 0`, so every thread has made its
eighth (`BarFacts.peer_bar0`), after its writes (`final_cover`). The order is
`StoreFacts.publish_output` for a tile and the proxy fence 3774 with the CTA barrier
(`publish_of_bar`) for the final state.

The simulator (`Gen/simulate.py`; the 128 compute threads and the store leader; 0, 1, 16, 17,
37 and 48 tokens, so with no tile, with one partial tile, and with a partial last tile)
confirms the five fields, with `out l = 32 * (x / 1024) + x % 512 / 16` at offset `x` of an
output buffer and `final` the one thread that writes the byte in the epilogue. A partial last
tile issues no tensor store of the output; its bytes leave through the store leader's generic
reads. -/

namespace PTX.Kernels.FlashKdaFwd.Protocol
open PTX PTX.Frame AsyncCopy MBarrier
open PTX.V5 (arrivals okPolls)

/-- The positions of the 18 `stmatrix` instructions (two write an output buffer, sixteen the
bf16 state copy). The write event of a `stmatrix` lane follows its matrix event, and its bytes
are the lane's row as the thread state holds it, so their number is a fact about the thread's
state and not about the instruction alone. -/
@[expose]
def stmatrixPcs : List Nat :=
  [2503, 2505, 2543, 2564, 2593, 2614, 2643, 2664, 2693, 2714, 2743, 2764, 2793, 2814, 2843,
    2864, 2889, 2910]

/-- **The contract for the source bytes of the tensor stores** (see the module comment). -/
structure StoreCover (L : Launch) (X : Execution) (O : Owners) : Prop where
  /-- Every byte a tensor store reads lies in the union region of the issuer's CTA. -/
  store_in : ∀ {g i pc al x y z : Nat} {sp : TensorStore.Spec} {l : Loc},
    X.get (g, i) = some ⟨pc, .tensorStore al sp⟩ → TensorStore.readLoc sp x y z = some l →
      InUnion L (g / L.block) l
  /-- At its arrival on `storeFull o` a compute thread has written, since its previous arrival
  on that barrier, every byte of output buffer `o` that it owns. -/
  out_cover : ∀ {c e pce tx cnt : Nat} {rel : Bool} {sc : MbarScope} (a : Fin 128) (o : Fin 2)
    {l : Loc},
    X.get (computeThread L c a, e) =
      some ⟨pce, .arrive ((Bar.storeFull o).loc L c) tx cnt rel sc⟩ →
    InOutput L c o.val l → O.out l = a.val →
      ∃ i pcw aw bs, i < e ∧ X.get (computeThread L c a, i) = some ⟨pcw, .wr aw bs⟩ ∧
        aw.Covers l ∧
        arrivals ((Bar.storeFull o).loc L c) ((X.tr (computeThread L c a)).take i) =
          arrivals ((Bar.storeFull o).loc L c) ((X.tr (computeThread L c a)).take e)
  /-- At its eighth `bar.sync 0` a compute thread has written, after its seventh, every byte of
  the union region that it owns in the final state. -/
  final_cover : ∀ {c e pce : Nat} {cnt : Option Nat} {mode : BarMode} (a : Fin 128) {l : Loc},
    X.get (computeThread L c a, e) = some ⟨pce, .bar 0 cnt mode⟩ →
    bar0Before X (computeThread L c a, e) = 7 → InUnion L c l → O.final l = a.val →
      ∃ i pcw aw bs, i < e ∧ X.get (computeThread L c a, i) = some ⟨pcw, .wr aw bs⟩ ∧
        aw.Covers l ∧ bar0Before X (computeThread L c a, i) = 7
  /-- The write event of a `stmatrix` lane carries as many bytes as its footprint (16). For
  every other write instruction this is a property of the instruction (`Export.write_length`). -/
  matrix_len : ∀ {g i pc : Nat} {a : Acc} {bs : List Byte},
    X.get (g, i) = some ⟨pc, .wr a bs⟩ → pc ∈ stmatrixPcs → bs.length = a.size
  /-- The owner of a byte of an output buffer is a compute thread. -/
  out_lt : ∀ {c o : Nat} {l : Loc}, o < 2 → InOutput L c o l → O.out l < 128
  /-- The final owner of a byte of the union region is a compute thread. -/
  final_lt : ∀ {c : Nat} {l : Loc}, InUnion L c l → O.final l < 128

variable {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}
  {T : Nat → Nat} {O : Owners}

/-- **Every performed write has a defined byte at each byte it covers**, when write events
carry as many bytes as their footprint (`hlen`) and there is no atomic (`hrmw`): the two facts
about the code. -/
theorem write_defined (hN : NoEvents K X)
    (hlen : ∀ e pc a bs, X.get e = some ⟨pc, .wr a bs⟩ → bs.length = a.size)
    (hrmw : ∀ e pc a o n, X.get e ≠ some ⟨pc, .rmw a o n⟩) {w : Ref} {a : Acc}
    {bs : List Byte} {l : Loc} (hw : X.MemWrites w a bs) (hc : a.Covers l) :
    ∃ v, wbyte a bs l = some v := by
  have hl : bs.length = a.size → ∃ v, wbyte a bs l = some v := fun h => by
    obtain ⟨-, -, h1, h2⟩ := hc
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  apply hl
  rcases w with ⟨g, k⟩ | ⟨i, part⟩
  · rcases hw with ⟨pc, he⟩ | ⟨old, pc, he⟩
    · exact hlen _ _ _ _ he
    · exact (hrmw _ _ _ _ _ he).elim
  · cases part
    case async.writeStore x y z =>
      obtain ⟨_, _, b, -, -, -, -, hs, rfl, -⟩ := hw
      rw [hs]; rfl
    case async.writeLoad x y z =>
      obtain ⟨_, _, b, -, -, -, -, hs, rfl, -⟩ := hw
      rw [hs]; rfl
    case async.writeCopy =>
      obtain ⟨s, hcp, -⟩ := hw
      exact (hN.copy _ _ hcp).elim
    case async.writeElem j =>
      obtain ⟨s, hcp, -⟩ := hw
      exact (hN.copy _ _ hcp).elim
    case async.writeCta c =>
      obtain ⟨_, _, hi, -⟩ := hw
      exact (hN.clc _ _ _ hi).elim
    all_goals exact hw.elim

/-- **Every byte a tensor store reads has a performed visible source write, and every visible
write of it has a defined byte** (`Step.StoreDone.VisibleReadSources`). -/
theorem UnionFacts.visibleReadSources (U : UnionFacts L X T O) (C : StoreCover L X O)
    (hSt : StoreFacts L X) (hI : InitFacts L X) (hB : BarFacts L X T) (hN : NoEvents K X)
    (hX : Consistent L K A mem0 X) (hb : L.block = 192)
    (hlen : ∀ e pc a bs, X.get e = some ⟨pc, .wr a bs⟩ → bs.length = a.size)
    (hrmw : ∀ e pc a o n, X.get e ≠ some ⟨pc, .rmw a o n⟩) {g i pc al : Nat}
    {sp : TensorStore.Spec} (hiss : X.get (g, i) = some ⟨pc, .tensorStore al sp⟩) :
    Step.StoreDone.VisibleReadSources L X (g, i) sp := by
  intro slot loc _
  refine ⟨?_, fun w a' bs hw hcov' _ => write_defined hN hlen hrmw hw hcov'⟩
  have hslotAt : TensorTransfer.slotAt sp.descriptor slot.1.val slot.2.1.val slot.2.2.val =
      some slot := by
    simp only [TensorTransfer.slotAt, dite_eq_left slot.1.isLt, dite_eq_left slot.2.1.isLt,
      dite_eq_left slot.2.2.isLt]
  have hrl : TensorStore.readLoc sp slot.1.val slot.2.1.val slot.2.2.val =
      some (sp.sharedLoc slot) := by
    simp only [TensorStore.readLoc, hslotAt, Option.map_some]
  have hin := C.store_in hiss hrl
  have hcov := store_covers hiss hrl
  have hg := V5.Frame.lt_of_get hX hiss
  have hc := cta_lt hb hg
  have his : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp hiss).1
  change ∃ w a bs, X.MemWrites w a bs ∧ a.Covers (sp.sharedLoc slot) ∧
    ByteCausality L X (sp.sharedLoc slot) w
      (.async (g, i) (.read (.store slot.1.val slot.2.1.val slot.2.2.val)))
  generalize sp.sharedLoc slot = l at hrl hin hcov ⊢
  generalize hcc : g / L.block = c at hin hc
  obtain ⟨rfl, hpollS, hcs⟩ := U.store hiss hrl hin
  have hsdiv : storeLeader L c / L.block = c := hcc
  rcases hcs with ⟨o, hbar, hlo, hgate⟩ | hbar8
  · -- a store of a full tile: the owner's write of the tile, before its arrival
    obtain ⟨j, pcj, par, acq, sc, hji, hw, hq⟩ := MbarRing.UnitHandoff.exists_poll (X := X)
      (m := (Bar.storeFull o).loc L c) (h := storeLeader L c) (f := i)
      (c := okPolls ((Bar.storeFull o).loc L c) ((X.tr (storeLeader L c)).take i) - 1)
      (by omega)
    obtain ⟨xa, hxa, hs⟩ := hSt.full_handoff hI hB hN hX hb hc o (storeLeader L c) j pcj par
      acq sc (okPolls ((Bar.storeFull o).loc L c) ((X.tr (storeLeader L c)).take i) - 1)
      ⟨0, rfl⟩ hw hq (computeThread L c ⟨O.out l, C.out_lt o.isLt hlo⟩) ⟨_, rfl⟩
    obtain ⟨rs, ⟨tx, cnt, pcx, hxget⟩, -⟩ := id hs
    obtain ⟨iw, pcw, aw, bs, hiw, hwget, hwcov, harr⟩ :=
      C.out_cover ⟨O.out l, C.out_lt o.isLt hlo⟩ o hxget hlo rfl
    have hj : arrivals ((Bar.storeFull o).loc L c)
        ((X.tr (computeThread L c ⟨O.out l, C.out_lt o.isLt hlo⟩)).take iw) ≤
        okPolls ((Bar.storeFull o).loc L c) ((X.tr (storeLeader L c)).take i) - 1 :=
      (harr.trans hxa).le
    have hp : okPolls ((Bar.storeFull o).loc L c) ((X.tr (storeLeader L c)).take i) - 1 + 1 ≤
        okPolls ((Bar.storeFull o).loc L c) ((X.tr (storeLeader L c)).take i) := by omega
    exact ⟨.thread (_, iw), aw, bs, .inl ⟨pcw, hwget⟩, hwcov,
      .direct (hSt.publish_output hI hB hN hX hb hc o ⟨O.out l, C.out_lt o.isLt hlo⟩
        (.inr (.inl ⟨bs, ⟨pcw, hwget⟩, rfl⟩)) hwcov hlo hj his hp hcov)⟩
  · -- a store of the final state: the owner's write of the epilogue, before its fence 3774
    have hlt := computeThread_lt hb hc ⟨O.final l, C.final_lt hin⟩
    have hdiv : computeThread L c ⟨O.final l, C.final_lt hin⟩ / L.block = c :=
      computeThread_div hb _
    obtain ⟨e, pce, md, he, heq⟩ := hB.peer_bar0 hX hb hlt (hdiv.trans hsdiv.symm) his
      (show 7 + 1 ≤ bar0Before X (storeLeader L c, i) by omega)
    obtain ⟨iw, pcw, aw, bs, hiw, hwget, hwcov, hb7⟩ :=
      C.final_cover ⟨O.final l, C.final_lt hin⟩ he heq hin rfl
    have hacc : X.Access (computeThread L c ⟨O.final l, C.final_lt hin⟩, iw) aw true :=
      .inr (.inl ⟨bs, ⟨pcw, hwget⟩, rfl⟩)
    obtain ⟨f, pcf, hif, hfget, hlt'⟩ := U.fence_before hB hX hb hacc (.inr rfl) hb7.le
      (hdiv.trans hsdiv.symm) his (by omega)
    exact ⟨.thread (_, iw), aw, bs, .inl ⟨pcw, hwget⟩, hwcov,
      .direct (publish_of_bar (hB.handoff0 hX hb) hif hfget ⟨hlt, hg, hdiv.trans hsdiv.symm⟩
        his hlt' hin.1 (hin.2.1.trans hdiv.symm) hcov)⟩

end PTX.Kernels.FlashKdaFwd.Protocol

end
end

section

public section

/-! # What the protocol layer hands to the top skeleton

The top skeleton asks for kernel-specific facts in two structures: `Top.SafetyFacts`
(`Proof/Top/Safety.lean`, the premises of the safety classes) and `Progress.Premises`
(`Proof/Progress/Progress.lean`, the premises of the progress skeleton). This file derives the
fields of the two that belong to the synchronization protocol, from the thread-fact structures
of the protocol layer, bundled as `Facts P L X` (the contract the thread layer's exports have
to meet), from the launch precondition `Pre`, and from scans of the decoded program.

## `SafetyFacts`

| field | here | from |
|---|---|---|
| `mbarInitFirst` | `Facts.mbarInitFirst` | `init`, `bars` |
| `mbarPublished` | `Facts.mbarPublished` | `init`, `bars` |
| `mbarFaultFree` | `Facts.mbarFaultFree` | `init`, `bars`, `load`, `store`, `state` |
| `mbarInitBefore` | `Facts.mbarInitBefore` | `init`, `bars` |
| `sharedOwn` | `Facts.sharedOwn` | `init` and the field `sharedFrame` |
| `asyncFinished` | `Facts.asyncFinished` | all but `stateAcc`, and `sharedFrame` |
| `accOrdered` | `Facts.accOrdered` | `stateAcc`, `bars`, `sharedFrame` |
| `bufOrdered` | `Facts.bufOrdered` | `sharedFrame` and `UnionFacts` (`UnionClass.lean`) |
| `barShape` | `Facts.barShape` | `bars` |
| `wholeBars` | `Facts.wholeBars` | `bars` |

`NoEvents kernel X`, which most of the protocol lemmas take, is proved here from the code
(`noEvents`), so it is no obligation of the thread layer.

`bufOrdered` takes the contract for the union region, `UnionFacts L X (ctaTiles P) O`
(`UnionClass.lean`: the classification of every access of offsets 32768 to 98304, for four
functions `O` that name the writer of a byte). It is kept apart from `Facts` because of the
parameter `O`. `UnionFacts.ordered` is the case split over the classes.

The field `mbarFrame` of `SafetyFacts` also follows from the contract (`mbar_bar`: an event
that names an mbarrier names `b.loc L (g / L.block)` for one of the eleven `b : Bar`); it is
not restated here because its address form (`P.sharedBase + 98304 + 8 * j`) is one unfolding of
`Bar.loc` and `Bar.off` away.

## `Premises` (progress)

* `barGroup`: `barGroup` here, for a relation `G` with `G 0 w` for `w < 6` and `G 8 w` for
  `w < 4`.
* `barLag`, the half "has not exited": `barLag_not_exited` here, for `G 8 w → w < 4`. The half
  "is no later" is about the time table (a thread with at most `n` arrivals on a barrier is at
  a state no later than the state of an arrival with `n` earlier ones) and is not derived.
* `pollState`: `Facts.pollState_of_owner`, `Facts.pollState`, `Facts.pollState_of_two` here;
  see below.
* `pollBlk`: the count-level blockers; see below.
* `tensorSources`: not derived. It is about the route, the descriptor and the global source
  bytes of each load (thread layer and `Pre`); nothing of the protocol.
* `storeSources`: `Facts.storeSources` here, in the type of the field's conclusion, from
  `UnionFacts` and `StoreCover` (`StoreCover.lean`: every byte a store reads lies in the union
  region; a compute thread has written its bytes of an output buffer at its arrival on
  `storeFull`, and its bytes of the final state at its eighth `bar.sync 0`; the write event of
  a `stmatrix` lane carries 16 bytes). That every other write event carries as many bytes as
  its footprint and that there is no atomic are scans of the code (`write_length`, `no_rmw`).
* `coll.released`: no part of the protocol layer. It is about warp collectives (shuffles,
  elections), which no mbarrier and no barrier of this file orders.

`pollState` asks for a state of the polled barrier at a *poll state* of the thread machine.
`Facts.pollState_of_owner` gives it from the count of `bar.sync 0` of the barrier's owner (the
thread that initializes it), `Facts.pollState` from the count of the polling thread `g` itself
(`b.gen + 1 ≤` its `bar.sync 0`) together with the hypothesis that the `bar.sync 0` with
`b.gen` earlier ones is not the last event of `g`, and `Facts.pollState_of_two` from
`b.gen + 2 ≤` the count of `g`, which covers every poll of the ten pipeline barriers. The extra
hypothesis of `Facts.pollState` cannot be dropped: at its first visit of the poll of the state
barrier (384) a thread's last event is its third `bar.sync 0` (379), and that the load leader
has arrived at that barrier, hence has initialized the state barrier, follows only from the
release of the barrier (`Step.Released`), which the field `pollState` does not have among its
hypotheses although its one use (`poll_steps`) has it in scope.

`pollBlk` concludes `PollBlocker M X g`, a statement about the time table. The protocol layer gives
the count-level half: when the polled barrier's phase has the parity at which the poll fails,
which thread or which asynchronous operation the poll waits for.

* `loadFull s`, `LoadFacts.full_blocked`: the load leader's arrival of the use, or a load of
  the use that has not notified.
* `loadEmpty s`, `LoadFacts.empty_blocked`: a compute thread with fewer arrivals than the
  phase.
* `storeFull o`, `StoreFacts.full_blocked`: a compute thread with fewer arrivals than the
  phase.
* `storeEmpty o`, `StoreFacts.empty_blocked`: the store leader's arrival.
* `state`, `StateFacts.short`: the load leader's arrival, or one of the 16 loads.

Each takes the parity hypothesis in terms of the thread's count of successful polls
(`LoadFacts.full_poll` and its siblings give the parity of a poll event from that count, in the
execution `Y` of `pollBlk`). Turning "thread `y` has fewer arrivals than the phase" into
`PollBlocker M X g` needs the time table (`y` is pending at an earlier time). -/

namespace PTX.Kernels.FlashKdaFwd.Protocol
open PTX PTX.Frame AsyncCopy MBarrier Recurrence
open PTX.V5 (arrivals)
open PTX.V5.Cert PTX.V5.Domain

/-- The number of tiles of CTA `c`: the tiles of the sequence `c % N` it works on
(`Top.tilesOf P L g` is `ctaTiles P (g / L.block)`). -/
@[expose]
def ctaTiles (P : Params) (c : Nat) : Nat := tiles (P.length (c % P.sequences))

/-- **The contract of the exports layer**: the thread-fact structures of the protocol layer,
for one execution. `Proof/Thread` has to prove this for every consistent execution. -/
structure Facts (P : Params) (L : Launch) (X : Execution) : Prop where
  /-- Barrier events (`Bars.lean`). -/
  bars : BarFacts L X (ctaTiles P)
  /-- Initialization and use of the mbarriers (`Init.lean`). -/
  init : InitFacts L X
  /-- The load pipeline (`LoadRing.lean`). -/
  load : LoadFacts L X
  /-- The store pipeline (`StoreRing.lean`). -/
  store : StoreFacts L X
  /-- The state barrier (`StateBar.lean`). -/
  state : StateFacts L X
  /-- The bf16 state copy `state_acc` (`Regions.lean`). -/
  stateAcc : StateAccFacts L X
  /-- Exits (`Life.lean`). -/
  life : LifeFacts L X (ctaTiles P)

variable {P : Params} {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0}
  {X : Execution} {T : Nat → Nat}

/-! ## The absent kinds, from the code -/

private theorem noAsyncArriveCode :
    kernel.code.all (fun ins => !Scan.asyncArriveOp ins.op) = true := by decide +kernel

private theorem noBulkPrefetchCode :
    kernel.code.all (fun ins => !Scan.bulkPrefetchOp ins.op) = true := by decide +kernel

/-- **`NoEvents` holds for the kernel**: every field is one scan of the decoded program
(`Proof/Top/Safety.lean`, and two scans here). -/
theorem noEvents (hX : Consistent L kernel A mem0 X) : NoEvents kernel X where
  inval := Proof.Top.noMbarInval hX
  asyncArrive := fun _ _ _ ⟨_, he⟩ => noAsyncArrive_of_scan hX noAsyncArriveCode he
  copy := Proof.Top.noCopy hX
  tc := Proof.Top.noTc hX
  prefetch := fun _ _ ⟨_, he⟩ => noBulkPrefetch_of_scan hX noBulkPrefetchCode he
  clc := fun _ _ _ h => Proof.Top.noClcIssue hX h
  spins := fun _ _ _ _ _ _ h => Proof.Top.poll_canonical hX h

private theorem sizedWriteCode :
    OpPcsFast kernel.code (fun op => !Scan.sizedWrite op) stmatrixPcs = true := by
  decide +kernel

private theorem noAtomicCode : kernel.code.all (fun ins => !Scan.rmwOp ins.op) = true := by
  decide +kernel

/-- **A write event carries as many bytes as its footprint**: for every write instruction but
the 18 `stmatrix` this is a property of the instruction (the scan `sizedWriteCode`); for a
`stmatrix` lane it is the field `matrix_len` of `StoreCover`. -/
theorem write_length {O : Owners} (hX : Consistent L kernel A mem0 X) (C : StoreCover L X O)
    {e : EvId} {pc : Nat} {a : Acc} {bs : List Byte} (he : X.get e = some ⟨pc, .wr a bs⟩) :
    bs.length = a.size := by
  rcases V5.Core.get_source hX he with ⟨_, hu⟩ | ⟨t, ins, o, -, hcode, hf⟩
  · cases hu
  cases hs : Scan.sizedWrite ins.op
  · obtain ⟨g, i⟩ := e
    exact C.matrix_len he (OpPcsFast.mem sizedWriteCode hcode (by simp [hs]))
  · exact fires_write_length hf rfl hs

/-- **The kernel has no atomic instruction.** -/
theorem no_rmw (hX : Consistent L kernel A mem0 X) {e : EvId} {pc : Nat} {a : Acc}
    {o : List (Option Byte)} {n : Option (List Byte)} :
    X.get e ≠ some ⟨pc, .rmw a o n⟩ := fun he =>
  noRmw_of_scan hX noAtomicCode he

/-! ## The mbarrier objects -/

section mbar
variable (hI : InitFacts L X) (hB : BarFacts L X T) (hX : Consistent L K A mem0 X)
  (hb : L.block = 192)
include hI hX hb

omit hb in
/-- An event that names an mbarrier names one of the eleven barriers of its thread's CTA. -/
theorem mbar_bar {g k : Nat} {ev : Event} {m : Loc} (hget : X.get (g, k) = some ev)
    (hm : MbarOf ev m) : ∃ b : Bar, m = b.loc L (g / L.block) := by
  have hg := V5.Frame.lt_of_get hX hget
  by_cases hi : ∃ n, ev.kind = .mbInit m n
  · obtain ⟨n, hn⟩ := hi
    obtain ⟨pc, kd⟩ := ev
    simp only at hn
    subst hn
    obtain ⟨b, hmb, -⟩ := hI.init_ev hg hget
    exact ⟨b, hmb⟩
  · push Not at hi
    obtain ⟨b, hmb, -⟩ := hI.use_ev hg hget hm hi
    exact ⟨b, hmb⟩

/-- **Every mbarrier object with a record is one of the eleven barriers of a CTA.** -/
theorem object_bar {m : Loc} {r : Record Ref} (hr : r ∈ X.objects m) :
    ∃ (b : Bar) (c : Nat), c < L.grid ∧ m = b.loc L c := by
  obtain ⟨ev, hget, hm, -⟩ := ObjectInit.record_issuer hX hr
  rcases hiss : r.id.issuer with ⟨g, k⟩
  rw [hiss] at hget
  obtain ⟨b, hmb⟩ := mbar_bar hI hX hget hm
  exact ⟨b, _, cta_lt hb (V5.Frame.lt_of_get hX hget), hmb⟩

include hB

/-- **`SafetyFacts.mbarInitFirst`.** -/
theorem mbarInitFirst : ∀ m, X.objects m ≠ [] → ∃ c, PairTmaRing.InitFirst X m c := by
  intro m hne
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨b, c, -, rfl⟩ := object_bar hI hX hb hr
  exact ⟨b.count, hI.initFirst hB hX hb c b⟩

/-- **`SafetyFacts.mbarPublished`.** -/
theorem mbarPublished : ∀ m e c, X.MbInit e m c → ∀ s ∈ X.objects m,
    (∀ n, s.action ≠ .init n) → InitPublished L X e s.id.issuer m := by
  intro m e c he s hs hn
  obtain ⟨ev', hget', hm', hnot⟩ := ObjectInit.record_issuer hX hs
  rcases hiss' : s.id.issuer with ⟨g', k'⟩
  rw [hiss'] at hget'
  have hni : ∀ n, ev'.kind ≠ .mbInit m n := fun n hc' =>
    (hnot ⟨n, hc'⟩).elim fun n' hn' => hn n' hn'
  obtain ⟨b', i, hmb, ⟨pci, hi⟩, hbc⟩ := hI.published hB hX hb hget' hm' hni
  subst hmb
  obtain rfl := (hI.init_site hX he i pci _ hi).1
  exact .inl hbc

/-- **`SafetyFacts.mbarInitBefore`.** -/
theorem mbarInitBefore : ∀ e m, X.UsesMbar e m → (∀ count, ¬ X.MbInit e m count) →
    ∃ i count, X.MbInit i m count ∧ baseCausality L X i e := by
  rintro ⟨g, k⟩ m hu hni
  obtain ⟨e, he, hm⟩ := usesMbar_mbarOf hu
  obtain ⟨b, i, -, hinit, hbc⟩ := hI.published hB hX hb he hm
    (fun c h => hni c ⟨e.pc, by simpa only [← h] using he⟩)
  exact ⟨i, _, hinit, hbc⟩

/-- **`SafetyFacts.mbarFaultFree`** (for every record, initializations included). -/
theorem mbarFaultFree (hLd : LoadFacts L X) (hSt : StoreFacts L X) (hS : StateFacts L X)
    (hN : NoEvents K X) : ∀ m r, r ∈ X.objects m → r.fault = none := by
  intro m r hr
  obtain ⟨b, c, hc, rfl⟩ := object_bar hI hX hb hr
  cases b with
  | loadFull s => exact hLd.full_faultFree hI hB hN hX hb hc s r hr
  | loadEmpty s => exact hLd.empty_faultFree hI hB hN hX hb hc s r hr
  | storeFull o => exact hSt.full_faultFree hI hB hN hX hb hc o r hr
  | storeEmpty o => exact hSt.empty_faultFree hI hB hN hX hb hc o r hr
  | state => exact hS.faultFree hI hB hN hX hb hc r hr

end mbar

/-! ## The shared-memory lifetime -/

/-- A tensor store's source is in its issuer's CTA (generic: the instruction's source operand
is a shared address of the executing thread). -/
theorem store_own (hX : Consistent L K A mem0 X) {i : EvId} {a : Nat} {s : TensorStore.Spec}
    (h : X.TensorStoreIssue i a s) : s.sharedBase.cta = i.1 / L.block := by
  obtain ⟨pc, he⟩ := h
  rcases V5.Core.get_source hX he with ⟨_, hi⟩ | ⟨t, ins, o, -, hc, hf⟩
  · cases hi
  · have hop := fires_tensorStore_op hf rfl
    cases ins with
    | mk _ op =>
      cases op <;> simp only [V5.Domain.tensorStoreOp, Bool.false_eq_true] at hop
      rename_i map cs src off policy mode reduce
      simp only [eventTmpl, tensorStoreTmpl] at hf
      cases hs : tensorStoreSpec L i.1 t map cs src off policy mode reduce with
      | error f =>
        simp [hs, bind, Except.bind, ofExec, Fires] at hf
      | ok spec =>
        obtain ⟨base, spec⟩ := spec
        simp only [hs, bind, Except.bind, pure, Except.pure, ofExec, Fires] at hf
        obtain ⟨heq, -⟩ := hf
        cases heq
        unfold tensorStoreSpec at hs
        simp only [bind, Except.bind, pure, Except.pure] at hs
        repeat' (first | split at hs | (cases hs; done))
        all_goals
          simp only [Except.ok.injEq, Prod.mk.injEq] at hs
          obtain ⟨-, rfl⟩ := hs
          exact (sharedEffAddr_local ‹sharedEffAddr L i.1 t false src off = .ok _›).2

/-- A tensor load's destination is shared memory (generic: the route check of the
instruction). -/
theorem load_space (hX : Consistent L K A mem0 X) {i : EvId} {a : Nat} {s : TensorCopy.Spec}
    (h : X.TensorIssue i a s) : s.sharedBase.space = .shared := by
  obtain ⟨pc, he⟩ := h
  rcases V5.Core.get_source hX he with ⟨_, hi⟩ | ⟨t, ins, o, -, hc, hf⟩
  · cases hi
  · exact fires_tensorIssue_base_shared hf

/-- **`SafetyFacts.sharedOwn`**: every use of shared memory is of the issuer's own CTA.
`hframe` is the first part of the field `sharedFrame` (every access of shared memory, by a
thread or by a stage of an asynchronous operation, is to the issuer's CTA); the mbarrier
operands are of the issuer's CTA by `InitFacts`; the other kinds of use need an instruction the
kernel does not have. -/
theorem sharedOwn (hI : InitFacts L X) (hN : NoEvents K X) (hX : Consistent L K A mem0 X)
    (hframe : ∀ e a, X.MemTouches e a → a.loc.space = .shared →
      a.loc.cta = e.issuer.1 / L.block) :
    ∀ e c, SharedUse L X e c → c = e.issuer.1 / L.block := by
  intro e c huse
  have hmb : ∀ {i : EvId} {ev : Event} {l : Loc}, X.get i = some ev → MbarOf ev l →
      l.cta = i.1 / L.block := by
    rintro ⟨g, k⟩ ev l he hm
    obtain ⟨b, rfl⟩ := mbar_bar hI hX he hm
    rfl
  rcases huse with ⟨hpres, ⟨a, w, hint, hsp, hcta⟩ | ⟨addr, act, hact⟩⟩ |
      ⟨i, s, rfl, hc, -⟩ | ⟨i, address, s, x, y, k, rfl, hi, hsl, hcta⟩ |
      ⟨i, address, s, rfl, hi, hcta⟩ | ⟨i, q, rfl, hfin, hsu⟩
  · exact hcta ▸ hframe e a (.inl ⟨w, hint⟩) hsp
  · have hsrc := objectAction_source
      (r := (⟨e, act, { state := none }, none⟩ : Record Ref)) hact
    have key : ∃ ev, X.get e.issuer = some ev ∧ MbarOf ev ⟨.shared, c, addr⟩ := by
      cases hsrc with
      | init hid he _ | inval hid he _ | arrive hid he _ | wait hid he _
      | increment hid he _ =>
        simp only at hid
        subst hid
        exact ⟨_, he, rfl⟩
      | tensor hid he hm _ =>
        simp only at hid
        subst hid
        exact ⟨_, he, hm⟩
      | arriveOn _ he _ _ _ => exact (hN.asyncArrive _ _ _ ⟨_, he⟩).elim
      | bulk _ he _ _ _ => exact (hN.copy _ _ ⟨_, he⟩).elim
      | commit _ he _ _ => exact (hN.commit _ _ ⟨_, he⟩).elim
      | clc _ he _ _ _ => exact (hN.clc _ _ _ ⟨_, he⟩).elim
    obtain ⟨ev, he, hm⟩ := key
    exact hmb he hm
  · exact (hN.commit _ _ hc).elim
  · -- a byte write of a load: its footprint is an access of shared memory
    obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp hsl
    have hfp : X.Intent (.async i (.write (.load x y k)))
        { loc := s.sharedLoc slot, size := 1 } true :=
      ⟨rfl, s, address, hi, by simp [TensorCopy.writeLoc, hslot], rfl⟩
    have := hframe _ _ (.inl ⟨_, hfp⟩) (load_space hX hi)
    rw [← hcta]
    exact this
  · rw [← hcta]
    exact store_own hX hi
  · rcases hfin with ⟨s, l, hcopy, -⟩ | ⟨s, hcopy, -⟩ | ⟨l, noinc, harr, -⟩ | ⟨-, rfl⟩ |
        ⟨s, tg, c', hcl, -⟩ | ⟨a, s, -, rfl⟩ | ⟨a, s, -, rfl⟩ | ⟨s, rank, l, hcm, -⟩
    · exact (hN.copy _ _ hcopy).elim
    · exact (hN.copy _ _ hcopy).elim
    · exact (hN.asyncArrive _ _ _ harr).elim
    · rcases hsu with ⟨d, s, acc, mask, ⟨pc, he⟩, -⟩ | ⟨cp, ⟨pc, he⟩, -⟩
      · exact (hN.tc _ _ _ he).elim
      · exact (hN.tc _ _ _ he).elim
    · exact (hN.clc _ _ _ hcl).elim
    · obtain ⟨address, s, ⟨pc, he⟩, -, hcta⟩ := hsu
      rw [← hcta]
      exact hmb he rfl
    · exact hsu.elim
    · exact (hN.commit _ _ hcm).elim

/-! ## The two data regions -/

/-- **`SafetyFacts.accOrdered`**: every conflict on the bf16 state copy is ordered. `hframe`: a
part of the field `sharedFrame` (no access of shared memory starts below the window). -/
theorem accOrdered (hA : StateAccFacts L X) (hB : BarFacts L X T)
    (hX : Consistent L K A mem0 X) (hb : L.block = 192)
    (hframe : ∀ e a, X.MemTouches e a → a.loc.space = .shared → L.sharedBase ≤ a.loc.addr) :
    ConflictsOrdered L X fun l => l.space = .shared ∧ l.addr < L.sharedBase + 32768 := by
  intro e f a b l hconf ha hb' hl
  obtain ⟨hsp, hlt⟩ := hl
  obtain ⟨-, we, wf, hie, -, -, -⟩ := id hconf
  obtain ⟨h1, -, h3, -⟩ := id ha
  have hlo := hframe e a (.inl ⟨we, hie⟩) (h1.symm.trans hsp)
  exact hA.ordered hB hX hb l.cta e f a b l hconf ha hb'
    (show l.space = .shared ∧ l.cta = l.cta ∧ L.sharedBase + 0 ≤ l.addr ∧
      l.addr < L.sharedBase + 32768 from ⟨hsp, rfl, by omega, hlt⟩)

/-- **`SafetyFacts.bufOrdered`**: every conflict on the buffer region is ordered, from the
order of each CTA's union region (`hun`; `Regions.unionOrdered` gives it from a classification
of the accesses into epochs, see `Union.lean`). `hframe`: a part of the field `sharedFrame` (no
access of shared memory ends behind the data part of the window). -/
theorem bufOrdered (hun : ∀ c, ConflictsOrdered L X (InUnion L c))
    (hframe : ∀ e a, X.MemTouches e a → a.loc.space = .shared →
      a.loc.addr + a.size ≤ L.sharedBase + 98304) :
    ConflictsOrdered L X fun l => l.space = .shared ∧ L.sharedBase + 32768 ≤ l.addr := by
  intro e f a b l hconf ha hb' hl
  obtain ⟨hsp, hlo⟩ := hl
  obtain ⟨-, we, wf, hie, -, -, -⟩ := id hconf
  obtain ⟨h1, -, -, h4⟩ := id ha
  have hhi := hframe e a (.inl ⟨we, hie⟩) (h1.symm.trans hsp)
  exact hun l.cta e f a b l hconf ha hb'
    (show l.space = .shared ∧ l.cta = l.cta ∧ L.sharedBase + 32768 ≤ l.addr ∧
      l.addr < L.sharedBase + 98304 from ⟨hsp, rfl, hlo, by omega⟩)

/-! ## The barrier schedule -/

/-- The positions of `bar.sync 0` that `Top.barSchedule` reads off the code are `bar0Pcs`. -/
theorem wholeBarPcs_eq : Proof.Top.wholeBarPcs = bar0Pcs := by decide +kernel

/-- The one named barrier is at 2913. -/
theorem namedBarPcs_eq : Proof.Top.namedBarPcs = [2913] := by decide +kernel

/-- Every `bar.sync 0` is an aligned instruction. -/
theorem bar0Pcs_aligned : bar0Pcs.all kernel.alignedAt = true := by decide +kernel

/-- The number of `bar.sync 0` among the first `n` barrier events of a thread: all of them for
a thread of the load or store warp; for a compute thread the first six, then none for `T`
events (the named barriers of the tiles), then all again. -/
@[expose]
def bar0Count (compute : Bool) (T n : Nat) : Nat :=
  if compute = true then (if n ≤ 6 then n else if n ≤ 6 + T then 6 else n - T) else n

theorem bar0Count_succ (cb : Bool) (T n : Nat) :
    bar0Count cb T (n + 1) =
      bar0Count cb T n + (if cb = true ∧ 6 ≤ n ∧ n < 6 + T then 0 else 1) := by
  cases cb
  · simp [bar0Count]
  · simp only [bar0Count, true_and, ite_true]
    split_ifs <;> omega

/-- **A thread's `bar.sync 0` count from its barrier count**, by the schedule. -/
theorem BarFacts.bar0_count (hB : BarFacts L X T) {g : Nat} (hg : g < L.threads) (k : Nat) :
    ((X.tr g).take k).countP (Execution.isBarId 0) =
      bar0Count (decide (g % L.block < 128)) (T (g / L.block))
        (((X.tr g).take k).countP Execution.isBar) := by
  induction k with
  | zero => simp [bar0Count]
  | succ k ih =>
    rw [List.take_add_one]
    cases hk : (X.tr g)[k]? with
    | none => simpa using ih
    | some e =>
      obtain ⟨pc, kd⟩ := e
      simp only [Option.toList_some, List.countP_append, List.countP_singleton]
      by_cases hbar : ∃ id cnt mode, kd = .bar id cnt mode
      · obtain ⟨id, cnt, mode, rfl⟩ := hbar
        have hget : X.get (g, k) = some ⟨pc, .bar id cnt mode⟩ := hk
        have hs := hB.sched hg hget
        unfold barSched at hs
        have hisBar : Execution.isBar ⟨pc, .bar id cnt mode⟩ = true := rfl
        rw [hisBar, ite_eq_left rfl, bar0Count_succ, ← ih]
        split_ifs at hs with hc
        · cases hs
          rw [ite_eq_left hc]
          rfl
        · cases hs
          rw [ite_eq_right hc]
          rfl
      · have h1 : Execution.isBar ⟨pc, kd⟩ = false := by
          cases kd <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ hbar
        have h2 : Execution.isBarId 0 ⟨pc, kd⟩ = false := by
          cases kd <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ hbar
        simp [h1, h2, ih]

/-- **`SafetyFacts.barShape`**: every barrier event is at the position and has the id and
count of `Top.barSchedule`. -/
theorem barShape (hB : BarFacts L X (ctaTiles P)) (hX : Consistent L K A mem0 X) :
    ∀ g k pc id cnt mode, X.get (g, k) = some ⟨pc, .bar id cnt mode⟩ →
      (pc, id, cnt) =
        Proof.Top.barSchedule P L g (((X.tr g).take k).countP Execution.isBar) := by
  intro g k pc id cnt mode he
  have hg := V5.Frame.lt_of_get hX he
  have hs := hB.sched hg he
  have hcnt := hB.bar0_count hg k
  unfold barSched at hs
  unfold Proof.Top.barSchedule
  change _ = if g % L.block < 128 then
    (if _ < 6 then _ else if _ < 6 + ctaTiles P (g / L.block) then _ else
      (Proof.Top.wholeBarPcs.getD (_ - ctaTiles P (g / L.block)) 0, 0, none)) else _
  generalize ((X.tr g).take k).countP Execution.isBar = n at hs hcnt ⊢
  split_ifs at hs with hc
  · cases hs
    obtain ⟨hcomp, h6, hlt⟩ := hc
    rw [ite_eq_left (of_decide_eq_true hcomp), ite_eq_right (by omega), ite_eq_left hlt,
      hB.bar8_pc hg he, namedBarPcs_eq]
    rfl
  · cases hs
    have hpc := hB.bar0_pc hg he
    unfold bar0Before at hpc
    simp only at hpc
    rw [hcnt] at hpc
    have hget : ∀ i, bar0Pcs[i]? = some pc → Proof.Top.wholeBarPcs.getD i 0 = pc := by
      intro i hi
      rw [wholeBarPcs_eq, List.getD_eq_getElem?_getD, hi]
      rfl
    by_cases hcomp : g % L.block < 128
    · have hd : decide (g % L.block < 128) = true := decide_eq_true hcomp
      rw [hd] at hpc hc
      simp only [bar0Count, ite_true] at hpc
      rw [ite_eq_left hcomp]
      by_cases h6 : n < 6
      · rw [ite_eq_left h6]
        rw [ite_eq_left (by omega)] at hpc
        rw [hget _ hpc]
      · have hT : ¬ n < 6 + ctaTiles P (g / L.block) := fun h => hc ⟨rfl, by omega, h⟩
        rw [ite_eq_right h6, ite_eq_right hT]
        have : (if n ≤ 6 then n else if n ≤ 6 + ctaTiles P (g / L.block) then 6
            else n - ctaTiles P (g / L.block)) = n - ctaTiles P (g / L.block) := by
          split_ifs <;> omega
        rw [this] at hpc
        rw [hget _ hpc]
    · have hd : decide (g % L.block < 128) = false := decide_eq_false hcomp
      rw [hd] at hpc
      simp only [bar0Count, Bool.false_eq_true, ite_false] at hpc
      rw [ite_eq_right hcomp, hget _ hpc]

/-- On the events of a launched thread, "aligned barrier of the whole CTA" is
"`bar.sync 0`". -/
theorem BarFacts.aligned_eq (hB : BarFacts L X T) {g : Nat} (hg : g < L.threads) {e : Event}
    (he : e ∈ X.tr g) : kernel.isAlignedCtaBar e = Execution.isBarId 0 e := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨pc, kd⟩ := e
  by_cases hbar : ∃ id cnt mode, kd = .bar id cnt mode
  · obtain ⟨id, cnt, mode, rfl⟩ := hbar
    have hget : X.get (g, k) = some ⟨pc, .bar id cnt mode⟩ := hk
    obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩⟩ := hB.shape hg hget
    · have hmem : pc ∈ bar0Pcs := List.mem_of_getElem? (hB.bar0_pc hg hget)
      have hal := List.all_eq_true.mp bar0Pcs_aligned pc hmem
      simp [Kernel.isAlignedCtaBar, Execution.isBarId, hal]
    · simp [Kernel.isAlignedCtaBar, Execution.isBarId]
  · cases kd <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ hbar

/-- **`SafetyFacts.wholeBars`**: a thread arrives at most nine times on the whole-CTA barrier,
and nine times if it exits. -/
theorem wholeBars (hB : BarFacts L X T) (hX : Consistent L K A mem0 X) :
    ∀ g, (X.tr g).countP kernel.isAlignedCtaBar ≤ 9 ∧
      ∀ j pc, X.get (g, j) = some ⟨pc, .exit⟩ → (X.tr g).countP kernel.isAlignedCtaBar = 9 := by
  intro g
  by_cases hg : g < L.threads
  · have heq : (X.tr g).countP kernel.isAlignedCtaBar =
        (X.tr g).countP (Execution.isBarId 0) :=
      List.countP_congr fun e he => by rw [hB.aligned_eq hg he]
    rw [heq]
    exact ⟨hB.bar0_le hg, fun j pc hx => hB.bar0_exit hg hx⟩
  · have hnil : X.tr g = [] := hX.outside g (by omega)
    refine ⟨by simp [hnil], fun j pc hx => ?_⟩
    simp [Execution.get, hnil] at hx

/-! ## Progress: barriers -/

/-- **`Premises.barGroup`**: the participant warps of a barrier event's barrier, for a relation
`G` that holds of warps 0 to 5 for barrier 0 and of warps 0 to 3 for barrier 8. -/
theorem barGroup (hB : BarFacts L X T) (hb : L.block = 192) {G : Nat → Nat → Prop}
    (hG0 : ∀ w < 6, G 0 w) (hG8 : ∀ w < 4, G 8 w) {g i pc id : Nat} {cnt : Option Nat}
    {m : BarMode} (hg : g < L.threads) (he : X.get (g, i) = some ⟨pc, .bar id cnt m⟩) :
    ∃ p : Finset Nat, NamedBar.Shape L cnt p id ∧ NamedBar.Sources L X cnt p id ∧
      ∀ w ∈ p, G id w := by
  obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩⟩ := hB.shape hg he
  · exact ⟨Finset.range 6, shape0 hb, hB.sources0 hb,
      fun w hw => hG0 w (Finset.mem_range.mp hw)⟩
  · exact ⟨Finset.range 4, shape8 hb, hB.sources8, fun w hw => hG8 w (Finset.mem_range.mp hw)⟩

/-- **The first half of `Premises.barLag`**: a participant that has made no more arrivals on a
barrier than thread `g` had made before its arrival at `j` has not exited (an exited thread has
made all nine `bar.sync 0`, and all its named barriers). `hpart`: a participant of the named
barrier is a compute thread. -/
theorem barLag_not_exited (hB : BarFacts L X T) {g y j pc id : Nat} {cnt : Option Nat}
    (hg : g < L.threads) (hy : y < L.threads) (hcta : y / L.block = g / L.block)
    (hpart : id = 8 → y % L.block < 128)
    (he : X.get (g, j) = some ⟨pc, .bar id cnt .sync⟩)
    (hle : (X.tr y).countP (Execution.isBarId id) ≤
      ((X.tr g).take j).countP (Execution.isBarId id)) :
    ∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩ := by
  intro k pc' hx
  have hlt : ((X.tr g).take j).countP (Execution.isBarId id) + 1 ≤
      (X.tr g).countP (Execution.isBarId id) := by
    have h1 := V5.Core.countP_take_succ (p := Execution.isBarId id) he (by simp [Execution.isBarId])
    have h2 := (List.take_sublist (j + 1) (X.tr g)).countP_le (p := Execution.isBarId id)
    omega
  obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl, hcomp⟩⟩ := hB.shape hg he
  · have h1 := hB.bar0_exit hy hx
    have h2 := hB.bar0_le hg
    omega
  · have h1 := hB.bar8_exit hy (hpart rfl) hx
    have h2 := hB.bar8_le hg hcomp
    rw [hcta] at h1
    omega

/-! ## Progress: the state of a polled barrier -/

/-- **A barrier whose history has a record has a state** (the conclusion of
`Premises.pollState`). -/
theorem bar_state (hI : InitFacts L X) (hB : BarFacts L X T) (hN : NoEvents K X)
    (hX : Consistent L K A mem0 X) (hb : L.block = 192) (c : Nat) (b : Bar)
    (hne : X.objects (b.loc L c) ≠ []) :
    ∃ st, stateBefore (X.objects (b.loc L c)) (X.objects (b.loc L c)).length = some st :=
  MbarRing.Unit.final_of_init hX (hI.initFirst hB hX hb c b)
    (objects_noInval hX.tma.2.2.1 (fun e m => hN.inval e m) _) hne

/-- **Once its owner has executed the publishing `bar.sync 0`, a barrier has a record**: the
owner initialized it before that barrier. -/
theorem objects_ne_nil_of_owner (hI : InitFacts L X) (hB : BarFacts L X T)
    (hX : Consistent L K A mem0 X) {c : Nat} (hc : c < L.grid) (b : Bar)
    (hgen : b.gen + 1 ≤ (X.tr (b.owner L c)).countP (Execution.isBarId 0)) :
    X.objects (b.loc L c) ≠ [] := by
  have hgen' : b.gen + 1 ≤ ((X.tr (b.owner L c)).take
      (X.tr (b.owner L c)).length).countP (Execution.isBarId 0) := by rwa [List.take_length]
  obtain ⟨i, pc, -, hbar, hord⟩ := hB.nth_bar0 hX hgen'
  obtain ⟨j, pcj, -, hinit⟩ := hI.init_done b hc hbar hord
  have hact : objectAction X X.async (b.loc L c) (Ref.thread (b.owner L c, j)) =
      some (.init b.count) := by simp [objectAction, hinit]
  obtain ⟨r, hr, -⟩ := (hX.tma.2.2.1 (b.loc L c)).2.2 _ _ hact
  exact List.ne_nil_of_mem hr

/-! ## The fields of `Top.SafetyFacts`, from the contract -/

namespace Facts

variable (F : Facts P L X) (hP : Pre P L mem0)
  (hX : Consistent L kernel Assumptions.all mem0 X)
include F hP hX

/-- `SafetyFacts.mbarInitFirst`. -/
theorem mbarInitFirst : ∀ m, X.objects m ≠ [] → ∃ c, PairTmaRing.InitFirst X m c :=
  Protocol.mbarInitFirst F.init F.bars hX hP.block

/-- `SafetyFacts.mbarPublished`. -/
theorem mbarPublished : ∀ m e c, X.MbInit e m c → ∀ s ∈ X.objects m,
    (∀ n, s.action ≠ .init n) → InitPublished L X e s.id.issuer m :=
  Protocol.mbarPublished F.init F.bars hX hP.block

/-- `SafetyFacts.mbarFaultFree`. -/
theorem mbarFaultFree : ∀ m r, r ∈ X.objects m → (∀ n, r.action ≠ .init n) →
    r.fault = none :=
  fun m r hr _ => Protocol.mbarFaultFree F.init F.bars hX hP.block F.load F.store F.state
    (noEvents hX) m r hr

/-- `SafetyFacts.mbarInitBefore`. -/
theorem mbarInitBefore : ∀ e m, X.UsesMbar e m → (∀ count, ¬ X.MbInit e m count) →
    ∃ i count, X.MbInit i m count ∧ baseCausality L X i e :=
  Protocol.mbarInitBefore F.init F.bars hX hP.block

omit hP in
/-- `SafetyFacts.sharedOwn`, from the field `sharedFrame`. -/
theorem sharedOwn
    (hframe : ∀ e a, X.MemTouches e a → a.loc.space = .shared →
      a.loc.cta = e.issuer.1 / L.block ∧ P.sharedBase ≤ a.loc.addr ∧
        a.loc.addr + a.size ≤ P.sharedBase + 98304) :
    ∀ e c, SharedUse L X e c → c = e.issuer.1 / L.block :=
  Protocol.sharedOwn F.init (noEvents hX) hX fun e a h hs => (hframe e a h hs).1

/-- `SafetyFacts.asyncFinished`, from the field `sharedFrame`. -/
theorem asyncFinished
    (hframe : ∀ e a, X.MemTouches e a → a.loc.space = .shared →
      a.loc.cta = e.issuer.1 / L.block ∧ P.sharedBase ≤ a.loc.addr ∧
        a.loc.addr + a.size ≤ P.sharedBase + 98304) :
    ∀ i p c, SharedUse L X (.async i p) c → CtaExited L X c →
      SharedFinished L kernel Assumptions.all X (.async i p) c :=
  F.life.asyncFinished (noEvents hX) hX (F.sharedOwn hX hframe)
    (F.life.loads_finished F.load F.state F.store F.init F.bars (noEvents hX) hX hP.block)

/-- `SafetyFacts.accOrdered`, from the field `sharedFrame`. -/
theorem accOrdered
    (hframe : ∀ e a, X.MemTouches e a → a.loc.space = .shared →
      a.loc.cta = e.issuer.1 / L.block ∧ P.sharedBase ≤ a.loc.addr ∧
        a.loc.addr + a.size ≤ P.sharedBase + 98304) :
    ConflictsOrdered L X fun l => l.space = .shared ∧ l.addr < P.sharedBase + 32768 := by
  have h := Protocol.accOrdered F.stateAcc F.bars hX hP.block fun e a ht hs => by
    rw [hP.sharedBase]
    exact (hframe e a ht hs).2.1
  rw [hP.sharedBase] at h
  exact h

/-- `SafetyFacts.bufOrdered`, from the field `sharedFrame` and the contract for the union
region (`UnionFacts`, `UnionClass.lean`): `UnionFacts.ordered` gives the order of every conflict
on the union region of each CTA. -/
theorem bufOrdered {O : Owners} (U : UnionFacts L X (ctaTiles P) O)
    (hframe : ∀ e a, X.MemTouches e a → a.loc.space = .shared →
      a.loc.cta = e.issuer.1 / L.block ∧ P.sharedBase ≤ a.loc.addr ∧
        a.loc.addr + a.size ≤ P.sharedBase + 98304) :
    ConflictsOrdered L X fun l => l.space = .shared ∧ P.sharedBase + 32768 ≤ l.addr := by
  have h := Protocol.bufOrdered
    (U.ordered F.life F.load F.store F.state F.init F.bars (noEvents hX) hX hP.block)
    fun e a ht hs => by
      rw [hP.sharedBase]
      exact (hframe e a ht hs).2.2
  rw [hP.sharedBase] at h
  exact h

/-- **`Premises.storeSources`** (for one execution; the field quantifies over the maximal ones,
which are consistent): every tensor store is a valid plain store, and each byte it reads has a
performed visible source write with a defined byte. From the contract for the union region
(`UnionFacts`) and the contract for the stores' source bytes (`StoreCover`,
`StoreCover.lean`), for the same owner functions `O`. -/
theorem storeSources {O : Owners} (U : UnionFacts L X (ctaTiles P) O)
    (C : StoreCover L X O) :
    ∀ i a s, X.TensorStoreIssue i a s → TensorStore.Valid (i.1 / L.block) s ∧ s.reduce = none ∧
      Step.StoreDone.VisibleReadSources L X i s := by
  rintro ⟨g, i⟩ a s ⟨pc, hiss⟩
  obtain ⟨hv, -, hr⟩ := Proof.Top.tensorStore_form hX ⟨pc, hiss⟩
  exact ⟨hv, hr, U.visibleReadSources C F.store F.init F.bars (noEvents hX) hX hP.block
    (fun _ _ _ _ he => write_length hX C he) (fun _ _ _ _ _ => no_rmw hX) hiss⟩

/-- **The conclusion of `Premises.pollState`, from the count of the barrier's owner**: once the
thread that initializes barrier `b` has executed `b.gen + 1` `bar.sync 0`, the barrier has a
state. -/
theorem pollState_of_owner {c : Nat} (hc : c < L.grid) (b : Bar) {l : Loc}
    (hl : l = b.loc L c)
    (hgen : b.gen + 1 ≤ (X.tr (b.owner L c)).countP (Execution.isBarId 0)) :
    ∃ before, MBarrier.stateBefore (X.objects l) (X.objects l).length = some before := by
  subst hl
  exact bar_state F.init F.bars (noEvents hX) hX hP.block c b
    (objects_ne_nil_of_owner F.init F.bars hX hc b hgen)

/-- **The conclusion of `Premises.pollState`, from the count of the polling thread.** Thread
`g` polls barrier `b` of its CTA and has executed `b.gen + 1` `bar.sync 0`. `hpassed`: its
`bar.sync 0` with `b.gen` earlier ones is not its last event, so that barrier has released and
the barrier's owner has arrived at it too, after its initialization of `b`.

Without `hpassed` the statement is not provable from facts about events: at its first visit of
the poll of the state barrier (384) a thread's last event is its third `bar.sync 0` (379), and
only the release of that barrier (`Step.Released`, a hypothesis that `pollBlk` has and
`pollState` has not) says that the load leader has arrived and so has initialized the state
barrier. -/
theorem pollState {g : Nat} (hg : g < L.threads) (b : Bar) {l : Loc}
    (hl : l = b.loc L (g / L.block))
    (hgen : b.gen + 1 ≤ (X.tr g).countP (Execution.isBarId 0))
    (hpassed : ∀ j pc cnt mode, X.get (g, j) = some ⟨pc, .bar 0 cnt mode⟩ →
      bar0Before X (g, j) = b.gen → j + 1 < (X.tr g).length) :
    ∃ before, MBarrier.stateBefore (X.objects l) (X.objects l).length = some before := by
  have hb := hP.block
  have hc := cta_lt hb hg
  have hgen' : b.gen + 1 ≤ ((X.tr g).take (X.tr g).length).countP (Execution.isBarId 0) := by
    rwa [List.take_length]
  obtain ⟨j, pc, -, hbar, hord⟩ := F.bars.nth_bar0 hX hgen'
  have hj := hpassed j pc none .sync hbar hord
  have hsucc := V5.Core.countP_take_succ (p := Execution.isBarId 0) hbar
    (by simp [Execution.isBarId])
  obtain ⟨e, pce, md, he, heq⟩ := F.bars.peer_bar0 hX hb (Bar.owner_lt hb hc b)
    (Bar.owner_div hb b) hj (show b.gen + 1 ≤ bar0Before X (g, j + 1) by
      unfold bar0Before at hord ⊢
      simp only at hord ⊢
      omega)
  refine F.pollState_of_owner hP hX hc b hl ?_
  have h1 := V5.Core.countP_take_succ (p := Execution.isBarId 0) he (by simp [Execution.isBarId])
  have h2 := (List.take_sublist (e + 1) (X.tr (b.owner L (g / L.block)))).countP_le
    (p := Execution.isBarId 0)
  unfold bar0Before at heq
  simp only at heq
  omega

/-- `pollState` for a thread that has executed one more `bar.sync 0` than the barrier needs:
this covers every poll of the ten pipeline barriers (their polls are in the tile loop, after
six `bar.sync 0`, and they need one or two). -/
theorem pollState_of_two {g : Nat} (hg : g < L.threads) (b : Bar) {l : Loc}
    (hl : l = b.loc L (g / L.block))
    (hgen : b.gen + 2 ≤ (X.tr g).countP (Execution.isBarId 0)) :
    ∃ before, MBarrier.stateBefore (X.objects l) (X.objects l).length = some before := by
  refine F.pollState hP hX hg b hl (by omega) fun j pc cnt mode hbar hord => ?_
  by_contra hcon
  have hlen : (X.tr g).length ≤ j + 1 := Nat.le_of_not_gt hcon
  have hsucc := V5.Core.countP_take_succ (p := Execution.isBarId 0) hbar
    (by simp [Execution.isBarId])
  rw [List.take_of_length_le hlen] at hsucc
  unfold bar0Before at hord
  simp only at hord
  omega

omit hP in
/-- `SafetyFacts.barShape`. -/
theorem barShape : ∀ g k pc id cnt mode, X.get (g, k) = some ⟨pc, .bar id cnt mode⟩ →
    (pc, id, cnt) =
      Proof.Top.barSchedule P L g (((X.tr g).take k).countP Execution.isBar) :=
  Protocol.barShape F.bars hX

omit hP in
/-- `SafetyFacts.wholeBars`. -/
theorem wholeBars : ∀ g, (X.tr g).countP kernel.isAlignedCtaBar ≤ 9 ∧
    ∀ j pc, X.get (g, j) = some ⟨pc, .exit⟩ → (X.tr g).countP kernel.isAlignedCtaBar = 9 :=
  Protocol.wholeBars F.bars hX

end Facts

end PTX.Kernels.FlashKdaFwd.Protocol

end
end

section

public section

/-! # Which write a read of the union region returns

The order half of the value layer's memory contract (`Proof/Values/Contract.lean`, `ReadBack`),
per byte, for two classes of reads. The statements say which performed write the read returns;
what that write contains is a hypothesis (the witness has a byte `b`), to be supplied by the
layer that knows the load's box.

* `UnionFacts.input_read_byte`: a compute thread's read of a byte of input buffer `s` in the
  tile loop returns the byte written by the load of the use that the thread polled last
  (`q / 70 + 1` = the thread's successful polls of `loadFull s`, for a load with `q` earlier
  ones on that barrier) whose slot is at the byte.
* `UnionFacts.early_read_byte`: a read of a byte of the union region with at most five
  `bar.sync 0` before it (the conversion loop's `ld.b32`, the carry loads) returns the byte
  written by the initial-state load whose slot is at the byte.

Both are `ConflictsOrdered.read_byte` (`Lemmas/Protocol/RegionOrder.lean`) on the order of the
union region (`UnionFacts.ordered`): the witness write is visible to the read
(`load_before_thread`, `init_before_thread`), and every other performed write of the byte that
is visible to the read is the witness or is visible to it. The other writers are found by the
classification: a load of an earlier use of the stage and an initial-state load are visible to
the witness (`load_before_load`, `init_before_async`); a load of the same use is the witness
(the same piece, so the same load, so the same slot); the read is visible to a load of a later
use, to a tile load (for an early read) and to a thread write of a later phase, so these are
not visible to the read.

**Hypotheses beyond the contracts**: consistency and `SyncGuarded L K X`. The latter is used
once, for "visibility at a byte is asymmetric" (`modelCausality_asymm`,
`Lemmas/Exec/Order/GuardObserver.lean`; `GuardOk` and `DepStepAcyclic` follow from consistency). For
the kernel, `syncGuarded` in `Proof/Progress/Progress.lean` gives it from consistency and safety.

**Definedness.** A read returns a byte of a *performed* write. For a thread write that is
`write_defined`; for a load it is the hypothesis `hbyte` (`TensorCopy.writeByte o x y z = some
b`): the load has written a defined byte at the slot. When the launch byte that a load copies
is undefined the load performs no write of that slot in the sense of the memory model, and the
read returns the byte of an earlier write.

## The list forms

`UnionFacts.stage_read` (A) and `UnionFacts.early_read` (C) state the same for a whole read
event, with the content as a parameter: `bs = (List.range a.size).map fun i => content (o + i)`.
Their one extra hypothesis is the coverage and content of the loads, on issue events and
records: every offset has a slot of a named load (the load with `70 u + p` earlier ones on
`loadFull s`, resp. with `q` earlier ones on the state barrier) whose record holds the defined
content byte. That the issue event and its record exist is derived from the reading thread's
poll (`LoadFacts.full_observes_copy`, `StateFacts.observes_load`, then
`WaitObserves.load_mbar` and `load_notified`).

`stage_read` names the use of the stage by the reading thread's polls (`u + 1` successful polls
of `loadFull s`; the tile is `3 u + s`) and asks that the read does not meet the 64 bytes at
offsets 4160 to 4224 of the stage, which no tile load writes (a read of one of them returns
the initial-state load's byte).

`StateAccFacts.acc_read` (B) is the list form for a 16-byte read of a row of `state_acc` in the
tile loop: the bytes of the lane's own last 16-byte write of the row, or, when it has made
none, `accInit`. (A lane's own 2-byte conversion store can be at the address of a row it reads
in the first tile, so the alternatives speak of 16-byte writes.) Its hypotheses beyond
`StateAccFacts` were tested on the simulator (all 192 threads; 0, 16, 37 tokens): a tile-loop
access of `state_acc` is 16 bytes at a multiple of 16; a conversion write is 2 bytes; a thread
writes a byte at most once in the conversion loop; every byte of `state_acc` has a conversion
write.

## Not written

* **D, the output buffers** (the store leader's generic reads and the tensor stores' source
  reads): the witness is the owner's last write of the byte before its arrival on `storeFull`
  (`StoreCover.out_cover` gives one since the previous arrival; "last" as a hypothesis on the
  witness). Same pattern as `input_read_byte`, with `StoreFacts.publish_output`,
  `output_before_leader` for visibility and `StoreFacts.release_output`,
  `leader_before_output`, `release_of_bar`, `bar_before` for the later writers. -/

namespace PTX.Kernels.FlashKdaFwd.Protocol
open PTX PTX.Frame AsyncCopy MBarrier
open PTX.V5 (arrivals okPolls)

variable {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}
  {T : Nat → Nat} {O : Owners}

/-- **A compute thread's read of a byte of an input buffer returns the byte that the tile's
load wrote there.** The read is event `k` of compute thread `ga`; the witness is a byte write of
a load of the load leader on `loadFull s` whose use (`q / 70`, for `q` earlier loads on the
barrier) is the one the thread polled last (`huse`), with a slot at the byte (`hwl`) and a
performed, defined byte `b` (`ho`, `hbyte`). Every other writer of the byte is that write, is
visible to it, or is not visible to the read. -/
theorem UnionFacts.input_read_byte (U : UnionFacts L X T O) (hF : LifeFacts L X T)
    (hLd : LoadFacts L X) (hSt : StoreFacts L X) (hS : StateFacts L X) (hI : InitFacts L X)
    (hB : BarFacts L X T) (hN : NoEvents K X) (hX : Consistent L K A mem0 X)
    (hb : L.block = 192) (hg : SyncGuarded L K X) {c : Nat} (hc : c < L.grid) {ga : Fin 128}
    {k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (hrd : X.get (computeThread L c ga, k) = some ⟨pc, .rd a bs⟩) {j : Nat} (hj : j < a.size)
    {s : Fin 3} (hl : InInput L c s.val (a.loc.at j)) {i pci al x y z : Nat}
    {sp : TensorCopy.Spec} {o : TensorCopy.Observation} {b : Byte}
    (hiss : X.get (loadLeader L c, i) = some ⟨pci, .tensorIssue al sp⟩)
    (hm : sp.mbar = (Bar.loadFull s).loc L c)
    (huse : ((X.tr (loadLeader L c)).take i).countP (issuesTo ((Bar.loadFull s).loc L c)) / 70
        + 1 = okPolls ((Bar.loadFull s).loc L c) ((X.tr (computeThread L c ga)).take k))
    (hwl : TensorCopy.writeLoc sp x y z = some (a.loc.at j))
    (ho : X.tensor (loadLeader L c, i) = some o)
    (hbyte : TensorCopy.writeByte o x y z = some b) : bs[j]? = some (some b) := by
  have hl' : InUnion L c (a.loc.at j) := hl.union s.isLt
  have hacc : X.Access (computeThread L c ga, k) a false := .inl ⟨bs, ⟨pc, hrd⟩, rfl⟩
  have ha : a.Covers (a.loc.at j) := ⟨rfl, rfl, Nat.le_add_right _ _, by
    simp only [Loc.at]
    omega⟩
  have hcov := load_covers hiss hwl
  have hgk := computeThread_lt hb hc ga
  have hgdiv : computeThread L c ga / L.block = c := computeThread_div hb ga
  have hldiv : loadLeader L c / L.block = c := thr_div hb (by decide)
  have hgl := V5.Frame.lt_of_get hX hiss
  have hk : k < (X.tr (computeThread L c ga)).length := (List.getElem?_eq_some_iff.mp hrd).1
  have hil : i < (X.tr (loadLeader L c)).length := (List.getElem?_eq_some_iff.mp hiss).1
  have asym : ∀ {w' : Ref},
      modelCausality L X (a.loc.at j) w' (.thread (computeThread L c ga, k)) →
      modelCausality L X (a.loc.at j) (.thread (computeThread L c ga, k)) w' → False :=
    fun h h' => modelCausality_asymm hX.effectValidity hX.object
      (DepStepAcyclic.of_dependency hX.dependency) hg hX.guardOk
      (show X.RefPresent (.thread (computeThread L c ga, k)) from ⟨_, hrd⟩) h h'
  -- the load is a tile load of stage `s`
  obtain ⟨hbarL, hpieceL, hpollL⟩ : bar0Before X (loadLeader L c, i) = 6 ∧
      O.piece (a.loc.at j) = ((X.tr (loadLeader L c)).take i).countP
        (issuesTo ((Bar.loadFull s).loc L c)) % 70 ∧
      1 ≤ okPolls (Bar.state.loc L c) ((X.tr (loadLeader L c)).take i) := by
    rcases U.load hiss hwl hl' with ⟨hm', -⟩ | ⟨s', hm', h1, -, h3, h4⟩
    · exact absurd (Bar.loc_inj (hm.symm.trans hm')).1 (by simp)
    · obtain rfl : s = s' := by
        have := (Bar.loc_inj (hm.symm.trans hm')).1
        simpa using this
      exact ⟨h1, h3, h4⟩
  obtain ⟨-, -, hgeL, -⟩ := hLd.full_issue hgl hiss hm
  have hv : modelCausality L X (a.loc.at j) (.async (loadLeader L c, i) (.write (.load x y z)))
      (.thread (computeThread L c ga, k)) :=
    load_before_thread hLd hI hB hN hX hb hc s hiss hm ga hk huse.le hcov
  -- the read is of class `input`
  obtain ⟨hbarR, hgateR⟩ : bar0Before X (computeThread L c ga, k) ≤ 6 ∧
      arrivals ((Bar.loadEmpty s).loc L c) ((X.tr (computeThread L c ga)).take k) + 1 ≤
        okPolls ((Bar.loadFull s).loc L c) ((X.tr (computeThread L c ga)).take k) := by
    obtain ⟨-, -, hcls⟩ := U.thread hacc ha hl'
    rcases hcls with ⟨-, hb2⟩ | ⟨a2, s2, hg2, -, hb2, hl2, hgt2⟩ | ⟨_, _, _, hw2, -⟩ |
      ⟨o2, hg2, -⟩ | ⟨_, _, hw2, -⟩
    · -- an early read is visible to the load, which is visible to the read
      obtain ⟨f, pcf, hif, hfget, hlt⟩ := U.fence_before hB hX hb hacc (.inl rfl) hb2
        (hgdiv.trans hldiv.symm) hil (by omega)
      exact (asym hv (publish_of_bar (hB.handoff0 hX hb) hif hfget
        ⟨hgk, hgl, hgdiv.trans hldiv.symm⟩ hil hlt hl'.1 (hl'.2.1.trans hgdiv.symm) hcov)).elim
    · obtain rfl : s = s2 := Fin.ext (input_stage_unique hl hl2)
      exact ⟨hb2.le, hgt2⟩
    · cases hw2
    · exfalso
      unfold computeThread storeLeader thr at hg2
      have := ga.isLt
      omega
    · cases hw2
  have he : X.MemReads (.thread (computeThread L c ga, k)) a bs := .inl ⟨pc, hrd⟩
  have hspec : o.spec = sp := by
    obtain ⟨a', pc', hio⟩ := (hX.effectValidity.tensor _ o ho).1
    rw [hiss] at hio
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorIssue.injEq] at hio
    exact hio.2.2.symm
  have hw : X.MemWrites (.async (loadLeader L c, i) (.write (.load x y z)))
      { loc := a.loc.at j, size := 1 } [b] :=
    ⟨o, al, b, ho, ⟨pci, hspec ▸ hiss⟩, hspec ▸ hwl, hbyte, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hres := ConflictsOrdered.read_byte hX
    (U.ordered hF hLd hSt hS hI hB hN hX hb c) he hj
    (by
      rintro i' acc old new ⟨h1, pc', h2⟩
      cases h1
      rw [hrd] at h2
      cases h2)
    hl' hw ⟨rfl, rfl, le_rfl, Nat.lt_succ_self _⟩ hv (by
      intro w' dst' bytes hw' hcov' hvis
      rcases intent_cases hN hw'.intent hcov' hl' with ⟨g1, i1, rfl, hacc1⟩ |
        ⟨g1, i1, pc1, al1, sp1, x1, y1, z1, rfl, -, hiss1, hwl1⟩ |
        ⟨_, _, _, _, _, _, _, _, -, hfalse, -⟩
      · -- a thread write: only a final-state write covers the byte, and the read precedes it
        obtain ⟨hgc1, -, hcls1⟩ := U.thread hacc1 hcov' hl'
        obtain ⟨ev1, hev1, -, -⟩ := access_kind hacc1
        have hg1 := V5.Frame.lt_of_get hX hev1
        have hk1 : i1 < (X.tr g1).length := (List.getElem?_eq_some_iff.mp hev1).1
        rcases hcls1 with ⟨hw1, -⟩ | ⟨_, _, _, hw1, -⟩ | ⟨a1, o1, hg1', hw1, hb1, hl1, -⟩ |
          ⟨_, _, hw1, -⟩ | ⟨a1, hg1', hw1, hb1, hown1⟩
        · cases hw1
        · cases hw1
        · exact (input_output_apart s.isLt hl hl1).elim
        · cases hw1
        · exact (asym hvis (bar_before hB hX hb ⟨hgk, hg1, hgdiv.trans hgc1.symm⟩ hk1
            (by rw [bar0UpTo_of_access hacc]; omega))).elim
      · -- a byte write of a load
        have hcov1 := load_covers hiss1 hwl1
        have hg1 := V5.Frame.lt_of_get hX hiss1
        have hk1 : i1 < (X.tr g1).length := (List.getElem?_eq_some_iff.mp hiss1).1
        rcases U.load hiss1 hwl1 hl' with ⟨hm1, -⟩ | ⟨s1, hm1, hbar1, hl1, hpiece1, hpoll1⟩
        · obtain ⟨rfl, -, -⟩ := hS.issue hg1 hiss1 hm1
          obtain ⟨jj, pcw, par, acq, sc, hjk, hwp, -⟩ :=
            MbarRing.UnitHandoff.exists_poll (X := X) (c := 0) hpollL
          exact .inr (init_before_async hS hI hB hN hX hb hc hiss1 hm1 hwp hjk hil hcov1 hcov)
        · obtain rfl : s = s1 := Fin.ext (input_stage_unique hl hl1)
          obtain ⟨rfl, -, hge1, -⟩ := hLd.full_issue hg1 hiss1 hm1
          rcases Nat.lt_trichotomy
              (((X.tr (loadLeader L c)).take i1).countP
                (issuesTo ((Bar.loadFull s).loc L c)) / 70)
              (((X.tr (loadLeader L c)).take i).countP
                (issuesTo ((Bar.loadFull s).loc L c)) / 70) with hlt | heq | hgt
          · exact .inr (load_before_load hLd hI hB hN hX hb hc s hiss1 hm1 hil (by omega)
              hcov1 hcov)
          · -- the same use: the same piece, so the same load, so the same stage
            have hp := hpiece1.symm.trans hpieceL
            obtain rfl : i1 = i := nthEv_unique (p := issuesTo ((Bar.loadFull s).loc L c))
              hiss1 (by simp [issuesTo, hm1]) hiss (by simp [issuesTo, hm]) (by omega)
            rw [hiss] at hiss1
            simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorIssue.injEq] at hiss1
            obtain ⟨-, -, rfl⟩ := hiss1
            exact .inl (same_load hwl1 hwl)
          · -- a later use: the read is visible to the load
            exact (asym hvis (hLd.publish_input hI hB hN hX hb hc s ga hacc ha hl le_rfl hk1
              (by omega) hcov1)).elim
      · cases hfalse)
  rw [hres]
  simp [wbyte]

/-- **A read of a byte of the union region before the sixth `bar.sync 0` returns the byte that
the initial-state load wrote there** (the conversion loop's reads and the carry loads). The
witness is a byte write of a load of the load leader on the state barrier with a slot at the
byte and a performed, defined byte `b`. Every other writer of the byte is that write or is not
visible to the read. -/
theorem UnionFacts.early_read_byte (U : UnionFacts L X T O) (hF : LifeFacts L X T)
    (hLd : LoadFacts L X) (hSt : StoreFacts L X) (hS : StateFacts L X) (hI : InitFacts L X)
    (hB : BarFacts L X T) (hN : NoEvents K X) (hX : Consistent L K A mem0 X)
    (hb : L.block = 192) (hg : SyncGuarded L K X) {c g k pc : Nat} {a : Acc}
    {bs : List (Option Byte)} (hrd : X.get (g, k) = some ⟨pc, .rd a bs⟩)
    (hbar : bar0Before X (g, k) ≤ 5) {j : Nat} (hj : j < a.size)
    (hl : InUnion L c (a.loc.at j)) {i pci al x y z : Nat} {sp : TensorCopy.Spec}
    {o : TensorCopy.Observation} {b : Byte}
    (hiss : X.get (loadLeader L c, i) = some ⟨pci, .tensorIssue al sp⟩)
    (hm : sp.mbar = Bar.state.loc L c)
    (hwl : TensorCopy.writeLoc sp x y z = some (a.loc.at j))
    (ho : X.tensor (loadLeader L c, i) = some o)
    (hbyte : TensorCopy.writeByte o x y z = some b) : bs[j]? = some (some b) := by
  have hacc : X.Access (g, k) a false := .inl ⟨bs, ⟨pc, hrd⟩, rfl⟩
  have ha : a.Covers (a.loc.at j) := ⟨rfl, rfl, Nat.le_add_right _ _, by
    simp only [Loc.at]
    omega⟩
  have hcov := load_covers hiss hwl
  obtain ⟨hgc, hpoll, -⟩ := U.thread hacc ha hl
  have hgk := V5.Frame.lt_of_get hX hrd
  have hc : c < L.grid := hgc ▸ cta_lt hb hgk
  have hldiv : loadLeader L c / L.block = c := thr_div hb (by decide)
  have hgl := V5.Frame.lt_of_get hX hiss
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp hrd).1
  have asym : ∀ {w' : Ref}, modelCausality L X (a.loc.at j) w' (.thread (g, k)) →
      modelCausality L X (a.loc.at j) (.thread (g, k)) w' → False :=
    fun h h' => modelCausality_asymm hX.effectValidity hX.object
      (DepStepAcyclic.of_dependency hX.dependency) hg hX.guardOk
      (show X.RefPresent (.thread (g, k)) from ⟨_, hrd⟩) h h'
  have hblock : O.block (a.loc.at j) =
      ((X.tr (loadLeader L c)).take i).countP (issuesTo (Bar.state.loc L c)) := by
    rcases U.load hiss hwl hl with ⟨-, h1⟩ | ⟨s', hm', -⟩
    · exact h1
    · exact absurd (Bar.loc_inj (hm.symm.trans hm')).1 (by simp)
  obtain ⟨jj, pcw, par, acq, sc, hjk, hwp, -⟩ :=
    MbarRing.UnitHandoff.exists_poll (X := X) (c := 0) hpoll
  have hv : modelCausality L X (a.loc.at j) (.async (loadLeader L c, i) (.write (.load x y z)))
      (.thread (g, k)) := init_before_thread hS hI hB hN hX hb hc hiss hm hwp hjk hk hcov
  have he : X.MemReads (.thread (g, k)) a bs := .inl ⟨pc, hrd⟩
  have hspec : o.spec = sp := by
    obtain ⟨a', pc', hio⟩ := (hX.effectValidity.tensor _ o ho).1
    rw [hiss] at hio
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorIssue.injEq] at hio
    exact hio.2.2.symm
  have hw : X.MemWrites (.async (loadLeader L c, i) (.write (.load x y z)))
      { loc := a.loc.at j, size := 1 } [b] :=
    ⟨o, al, b, ho, ⟨pci, hspec ▸ hiss⟩, hspec ▸ hwl, hbyte, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hres := ConflictsOrdered.read_byte hX
    (U.ordered hF hLd hSt hS hI hB hN hX hb c) he hj
    (by
      rintro i' acc old new ⟨h1, pc', h2⟩
      cases h1
      rw [hrd] at h2
      cases h2)
    hl hw ⟨rfl, rfl, le_rfl, Nat.lt_succ_self _⟩ hv (by
      intro w' dst' bytes hw' hcov' hvis
      rcases intent_cases hN hw'.intent hcov' hl with ⟨g1, i1, rfl, hacc1⟩ |
        ⟨g1, i1, pc1, al1, sp1, x1, y1, z1, rfl, -, hiss1, hwl1⟩ |
        ⟨_, _, _, _, _, _, _, _, -, hfalse, -⟩
      · -- a thread write is in the tile loop or after it: the read precedes it
        obtain ⟨hgc1, -, hcls1⟩ := U.thread hacc1 hcov' hl
        obtain ⟨ev1, hev1, -, -⟩ := access_kind hacc1
        have hg1 := V5.Frame.lt_of_get hX hev1
        have hk1 : i1 < (X.tr g1).length := (List.getElem?_eq_some_iff.mp hev1).1
        have hafter : 6 ≤ bar0Before X (g1, i1) → False := fun h6 =>
          asym hvis (bar_before hB hX hb ⟨hgk, hg1, hgc.trans hgc1.symm⟩ hk1
            (by rw [bar0UpTo_of_access hacc]; omega))
        rcases hcls1 with ⟨hw1, -⟩ | ⟨_, _, _, hw1, -⟩ | ⟨_, _, _, _, hb1, -⟩ |
          ⟨_, _, hw1, -⟩ | ⟨_, _, _, hb1, -⟩
        · cases hw1
        · cases hw1
        · exact (hafter (by omega)).elim
        · cases hw1
        · exact (hafter (by omega)).elim
      · have hcov1 := load_covers hiss1 hwl1
        have hg1 := V5.Frame.lt_of_get hX hiss1
        have hk1 : i1 < (X.tr g1).length := (List.getElem?_eq_some_iff.mp hiss1).1
        rcases U.load hiss1 hwl1 hl with ⟨hm1, hblock1⟩ | ⟨s1, hm1, hbar1, -⟩
        · -- a load of the initial state at the byte: the same block, so the same load
          obtain ⟨rfl, -, -⟩ := hS.issue hg1 hiss1 hm1
          obtain rfl : i1 = i := nthEv_unique (p := issuesTo (Bar.state.loc L c)) hiss1
            (by simp [issuesTo, hm1]) hiss (by simp [issuesTo, hm]) (hblock1.symm.trans hblock)
          rw [hiss] at hiss1
          simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorIssue.injEq] at hiss1
          obtain ⟨-, -, rfl⟩ := hiss1
          exact .inl (same_load hwl1 hwl)
        · -- a tile load: the read is visible to it (the fence 1401, then the CTA barrier)
          obtain ⟨rfl, -, -, -⟩ := hLd.full_issue hg1 hiss1 hm1
          obtain ⟨f, pcf, hif, hfget, hlt⟩ := U.fence_before hB hX hb hacc (.inl rfl) hbar
            (hgc.trans hldiv.symm) hk1 (by omega)
          exact (asym hvis (publish_of_bar (hB.handoff0 hX hb) hif hfget
            ⟨hgk, hg1, hgc.trans hldiv.symm⟩ hk1 hlt hl.1 (hl.2.1.trans hgc.symm) hcov1)).elim
      · cases hfalse)
  rw [hres]
  simp [wbyte]

/-! ## List forms, with the content as a parameter -/

/-- **A. A read of the input stage returns the content of the tile's loads.** Event `k` of
compute thread `ga` of CTA `c` reads `a.size` bytes at offset `o` of input buffer `s`, after
`u + 1` successful polls of `loadFull s` (so in tile `3 u + s`), outside the 64-byte hole.
`sb` is the content of the stage. `hsb` is the coverage and content of the loads: every offset
outside the hole has a position `p < 70` and a slot such that the load leader's load with
`70 u + p` earlier ones on `loadFull s` has that slot at the byte and its record holds the
defined byte `sb o'` there. It speaks of issue events and records only. -/
theorem UnionFacts.stage_read (U : UnionFacts L X T O) (hF : LifeFacts L X T)
    (hLd : LoadFacts L X) (hSt : StoreFacts L X) (hS : StateFacts L X) (hI : InitFacts L X)
    (hB : BarFacts L X T) (hN : NoEvents K X) (hX : Consistent L K A mem0 X)
    (hb : L.block = 192) (hg : SyncGuarded L K X) {c : Nat} (hc : c < L.grid) {ga : Fin 128}
    {k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (hrd : X.get (computeThread L c ga, k) = some ⟨pc, .rd a bs⟩) (s : Fin 3) (u o : Nat)
    (sb : Nat → Option Byte)
    (hpolls : okPolls ((Bar.loadFull s).loc L c) ((X.tr (computeThread L c ga)).take k) =
      u + 1)
    (hloc : a.loc = ⟨.shared, c, L.sharedBase + (32768 + 18048 * s.val + o)⟩)
    (hfree : o + a.size ≤ 4160 ∨ (4224 ≤ o ∧ o + a.size ≤ 18048))
    (hsb : ∀ o', o' < 18048 → (o' < 4160 ∨ 4224 ≤ o') → ∃ p < 70, ∃ x y z,
      ∀ i pci al sp, X.get (loadLeader L c, i) = some ⟨pci, .tensorIssue al sp⟩ →
        sp.mbar = (Bar.loadFull s).loc L c →
        ((X.tr (loadLeader L c)).take i).countP (issuesTo ((Bar.loadFull s).loc L c)) =
          70 * u + p →
        TensorCopy.writeLoc sp x y z =
            some ⟨.shared, c, L.sharedBase + (32768 + 18048 * s.val + o')⟩ ∧
          ∀ rec, X.tensor (loadLeader L c, i) = some rec → rec.effects.notified = true →
            TensorCopy.writeByte rec x y z = sb o' ∧ (sb o').isSome) :
    bs = (List.range a.size).map fun i => sb (o + i) := by
  have he : X.MemReads (.thread (computeThread L c ga, k)) a bs := .inl ⟨pc, hrd⟩
  have hlen : bs.length = a.size := (hX.rf _ a bs he).1
  obtain ⟨j, pcw, par, acq, sc, hjk, hw, hu⟩ := MbarRing.UnitHandoff.exists_poll (X := X)
    (m := (Bar.loadFull s).loc L c) (h := computeThread L c ga) (f := k) (c := u) (by omega)
  apply List.ext_getElem?
  intro i'
  by_cases hi' : i' < a.size
  · obtain ⟨p, hp, x, y, z, hwit⟩ := hsb (o + i') (by omega) (by omega)
    have hobs := hLd.full_observes_copy hI hB hN hX hb hc s ga hw hu ⟨p, hp⟩
    obtain ⟨pci, al, sp, hiss, hm⟩ := hobs.load_mbar hX
    obtain ⟨rec, hrec, hnot⟩ := hobs.load_notified hX
    obtain ⟨-, hcnt⟩ := nthEv_spec_of_get hiss
    obtain ⟨hwl, hcont⟩ := hwit _ pci al sp hiss hm hcnt
    obtain ⟨hbyte, hsome⟩ := hcont rec hrec hnot
    obtain ⟨bb, hbb⟩ := Option.isSome_iff_exists.mp hsome
    have hlocj : a.loc.at i' =
        ⟨.shared, c, L.sharedBase + (32768 + 18048 * s.val + (o + i'))⟩ := by
      rw [hloc]
      simp only [Loc.at, Loc.mk.injEq, true_and]
      omega
    have hin : InInput L c s.val (a.loc.at i') := by
      rw [hlocj]
      simp only [InInput, InShared]
      refine ⟨trivial, trivial, ?_, ?_⟩ <;> omega
    have hres := U.input_read_byte hF hLd hSt hS hI hB hN hX hb hg hc hrd hi' hin hiss hm
      (by rw [hcnt, hpolls]; omega) (hlocj ▸ hwl) hrec (hbyte.trans hbb)
    rw [hres]
    simp [hi', hbb]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-- **C. A read of the buffer region before the sixth `bar.sync 0` returns the content of the
initial-state loads** (the conversion loop's reads, the carry loads). Event `k` of thread `g`
reads `a.size` bytes at offset `o` of the union region of CTA `c`. `ic` is the content. `hic`
is the coverage and content of the 16 loads: every offset has a load number `q < 16` and a slot
such that the load leader's load with `q` earlier ones on the state barrier has that slot at
the byte and its record holds the defined byte `ic o'` there. -/
theorem UnionFacts.early_read (U : UnionFacts L X T O) (hF : LifeFacts L X T)
    (hLd : LoadFacts L X) (hSt : StoreFacts L X) (hS : StateFacts L X) (hI : InitFacts L X)
    (hB : BarFacts L X T) (hN : NoEvents K X) (hX : Consistent L K A mem0 X)
    (hb : L.block = 192) (hg : SyncGuarded L K X) {c g k pc : Nat} {a : Acc}
    {bs : List (Option Byte)} (hrd : X.get (g, k) = some ⟨pc, .rd a bs⟩)
    (hbar : bar0Before X (g, k) ≤ 5) (o : Nat) (ic : Nat → Option Byte)
    (hloc : a.loc = ⟨.shared, c, L.sharedBase + (32768 + o)⟩) (hsz : o + a.size ≤ 65536)
    (hic : ∀ o', o' < 65536 → ∃ q < 16, ∃ x y z,
      ∀ i pci al sp, X.get (loadLeader L c, i) = some ⟨pci, .tensorIssue al sp⟩ →
        sp.mbar = Bar.state.loc L c →
        ((X.tr (loadLeader L c)).take i).countP (issuesTo (Bar.state.loc L c)) = q →
        TensorCopy.writeLoc sp x y z = some ⟨.shared, c, L.sharedBase + (32768 + o')⟩ ∧
          ∀ rec, X.tensor (loadLeader L c, i) = some rec → rec.effects.notified = true →
            TensorCopy.writeByte rec x y z = ic o' ∧ (ic o').isSome) :
    bs = (List.range a.size).map fun i => ic (o + i) := by
  have he : X.MemReads (.thread (g, k)) a bs := .inl ⟨pc, hrd⟩
  have hlen : bs.length = a.size := (hX.rf _ a bs he).1
  have hacc : X.Access (g, k) a false := .inl ⟨bs, ⟨pc, hrd⟩, rfl⟩
  apply List.ext_getElem?
  intro i'
  by_cases hi' : i' < a.size
  · have hlocj : a.loc.at i' = ⟨.shared, c, L.sharedBase + (32768 + (o + i'))⟩ := by
      rw [hloc]
      simp only [Loc.at, Loc.mk.injEq, true_and]
      omega
    have hin : InUnion L c (a.loc.at i') := by
      rw [hlocj]
      simp only [InUnion, InShared]
      refine ⟨trivial, trivial, ?_, ?_⟩ <;> omega
    have hcov : a.Covers (a.loc.at i') := ⟨rfl, rfl, Nat.le_add_right _ _, by
      simp only [Loc.at]
      omega⟩
    obtain ⟨hgc, hpoll, -⟩ := U.thread hacc hcov hin
    have hc : c < L.grid := hgc ▸ cta_lt hb (V5.Frame.lt_of_get hX hrd)
    obtain ⟨j, pcw, par, acq, sc, hjk, hw, -⟩ :=
      MbarRing.UnitHandoff.exists_poll (X := X) (c := 0) hpoll
    obtain ⟨q, hq, x, y, z, hwit⟩ := hic (o + i') (by omega)
    have hobs := hS.observes_load hI hB hN hX hb hc hw ⟨q, hq⟩
    obtain ⟨pci, al, sp, hiss, hm⟩ := hobs.load_mbar hX
    obtain ⟨rec, hrec, hnot⟩ := hobs.load_notified hX
    obtain ⟨-, hcnt⟩ := nthEv_spec_of_get hiss
    obtain ⟨hwl, hcont⟩ := hwit _ pci al sp hiss hm hcnt
    obtain ⟨hbyte, hsome⟩ := hcont rec hrec hnot
    obtain ⟨bb, hbb⟩ := Option.isSome_iff_exists.mp hsome
    have hres := U.early_read_byte hF hLd hSt hS hI hB hN hX hb hg hrd hbar hi' hin hiss hm
      (hlocj ▸ hwl) hrec (hbyte.trans hbb)
    rw [hres]
    simp [hi', hbb]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-! ## B. Rows of `state_acc` -/

/-- The last index below `k` with a property, when there is one. -/
theorem exists_last {P : Nat → Prop} : ∀ {k : Nat}, (∃ k0 < k, P k0) →
    ∃ k' < k, P k' ∧ ∀ k'', k' < k'' → k'' < k → ¬ P k''
  | 0, ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | k + 1, ⟨k0, hk0, hp⟩ => by
    by_cases hk : P k
    · exact ⟨k, Nat.lt_succ_self k, hk, fun k'' h1 h2 => by omega⟩
    · have h0 : k0 < k := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk0) with h | h
        · exact h
        · exact absurd (h ▸ hp) hk
      obtain ⟨k', hk', hp', hlast⟩ := exists_last ⟨k0, h0, hp⟩
      refine ⟨k', by omega, hp', fun k'' h1 h2 => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with h | h
      · exact hlast k'' h1 h
      · exact h ▸ hk

/-- The byte of a write at index `i` of a location-equal footprint. -/
theorem wbyte_at {a' : Acc} {bs' : List Byte} {loc : Loc} {i : Nat} (h : a'.loc = loc) :
    wbyte a' bs' (loc.at i) = bs'[i]? := by
  simp [wbyte, h, Loc.at]

/-- **B. A read of a row of `state_acc` in the tile loop** returns the bytes of the lane's own
last 16-byte write of that row, or, when the lane has made no 16-byte write of the row, the
bytes the conversion loop left (`accInit`). Hypotheses beyond `StateAccFacts`:
`hrow` (an access of `state_acc` with six `bar.sync 0` before it is a 16-byte access at a
multiple of 16), `hconv` (a write with three before it is a 2-byte access), `honce` (a thread
writes a byte at most once in the conversion loop), `hcover` (every byte has a write event with
three `bar.sync 0` before it), `hcontent` (such a write writes `accInit` at the byte), `hlen`
(a write event carries as many bytes as its footprint), `hrmw` (no atomic). -/
theorem StateAccFacts.acc_read (hA : StateAccFacts L X) (hB : BarFacts L X T)
    (hX : Consistent L K A mem0 X) (hb : L.block = 192) (hg : SyncGuarded L K X)
    {c g k pc o : Nat} {a : Acc} {bs : List (Option Byte)} (accInit : Nat → Option Byte)
    (hrd : X.get (g, k) = some ⟨pc, .rd a bs⟩) (hsz : a.size = 16)
    (hloc : a.loc = ⟨.shared, c, L.sharedBase + o⟩) (ho : o + 16 ≤ 32768)
    (hbar : bar0Before X (g, k) = 6)
    (hrow : ∀ {h i : Nat} {a' : Acc} {w : Bool} {l : Loc}, X.Access (h, i) a' w →
      a'.Covers l → InStateAcc L c l → bar0Before X (h, i) = 6 →
        a'.size = 16 ∧ ∃ r, a'.loc.addr = L.sharedBase + 16 * r)
    (hconv : ∀ {h i : Nat} {a' : Acc} {l : Loc}, X.Access (h, i) a' true → a'.Covers l →
      InStateAcc L c l → bar0Before X (h, i) = 3 → a'.size = 2)
    (honce : ∀ {h i i' : Nat} {a1 a2 : Acc} {l : Loc}, X.Access (h, i) a1 true →
      X.Access (h, i') a2 true → a1.Covers l → a2.Covers l → InStateAcc L c l →
      bar0Before X (h, i) = 3 → bar0Before X (h, i') = 3 → i = i')
    (hcover : ∀ l, InStateAcc L c l → ∃ h i pcw aw bw,
      X.get (h, i) = some ⟨pcw, .wr aw bw⟩ ∧ aw.Covers l ∧ bar0Before X (h, i) = 3)
    (hcontent : ∀ {h i pcw : Nat} {aw : Acc} {bw : List Byte} {l : Loc},
      X.get (h, i) = some ⟨pcw, .wr aw bw⟩ → aw.Covers l → InStateAcc L c l →
      bar0Before X (h, i) = 3 → wbyte aw bw l = accInit (l.addr - L.sharedBase))
    (hlen : ∀ e pc a bs, X.get e = some ⟨pc, .wr a bs⟩ → bs.length = a.size)
    (hrmw : ∀ e pc a o n, X.get e ≠ some ⟨pc, .rmw a o n⟩) :
    (∃ k' < k, ∃ pc' a' bs', X.get (g, k') = some ⟨pc', .wr a' bs'⟩ ∧ a'.loc = a.loc ∧
        a'.size = 16 ∧ bs = bs'.map some ∧
        ∀ k'', k' < k'' → k'' < k → ∀ pc'' a'' bs'',
          X.get (g, k'') = some ⟨pc'', .wr a'' bs''⟩ → a''.size = 16 → a''.loc ≠ a.loc) ∨
    ((∀ k' < k, ∀ pc' a' bs', X.get (g, k') = some ⟨pc', .wr a' bs'⟩ → a'.size = 16 →
        a'.loc ≠ a.loc) ∧
      bs = (List.range 16).map fun i => accInit (o + i)) := by
  have he : X.MemReads (.thread (g, k)) a bs := .inl ⟨pc, hrd⟩
  have hbl : bs.length = 16 := ((hX.rf _ a bs he).1).trans hsz
  have hacc : X.Access (g, k) a false := .inl ⟨bs, ⟨pc, hrd⟩, rfl⟩
  have hgk := V5.Frame.lt_of_get hX hrd
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp hrd).1
  have hR := hA.ordered hB hX hb c
  have hnr : ∀ (i : EvId) (acc : Acc) (old : List (Option Byte)) (new : Option (List Byte)),
      ¬ (Ref.thread (g, k) = .thread i ∧ X.Rmw i acc old new) := by
    rintro i' acc old new ⟨h1, pc', h2⟩
    cases h1
    rw [hrd] at h2
    cases h2
  -- the bytes of the row
  have hcovR : ∀ i', i' < 16 → a.Covers (a.loc.at i') := fun i' hi' =>
    ⟨rfl, rfl, Nat.le_add_right _ _, by simp only [Loc.at]; omega⟩
  have hin : ∀ i', i' < 16 → InStateAcc L c (a.loc.at i') := fun i' hi' => by
    rw [hloc]
    simp only [InStateAcc, InShared, Loc.at]
    refine ⟨trivial, trivial, ?_, ?_⟩ <;> omega
  have hgc : c = g / L.block := (hA.phase hacc (hcovR 0 (by omega)) (hin 0 (by omega))).2.1
  have asym : ∀ {l : Loc} {w' : Ref}, modelCausality L X l w' (.thread (g, k)) →
      modelCausality L X l (.thread (g, k)) w' → False :=
    fun h h' => modelCausality_asymm hX.effectValidity hX.object
      (DepStepAcyclic.of_dependency hX.dependency) hg hX.guardOk
      (show X.RefPresent (.thread (g, k)) from ⟨_, hrd⟩) h h'
  -- a tile-loop access that covers a byte of the row is at the row's location
  have hsame : ∀ {h i i' : Nat} {a' : Acc} {w : Bool}, X.Access (h, i) a' w → i' < 16 →
      a'.Covers (a.loc.at i') → bar0Before X (h, i) = 6 → a'.size = 16 ∧ a'.loc = a.loc := by
    intro h i i' a' w hacc' hi' hcov' h6
    obtain ⟨hs16, r, hr⟩ := hrow hacc' hcov' (hin i' hi') h6
    obtain ⟨-, r0, hr0⟩ := hrow hacc (hcovR 0 (by omega)) (hin 0 (by omega)) hbar
    obtain ⟨h1, h2, h3, h4⟩ := hcov'
    refine ⟨hs16, ?_⟩
    rcases hl' : a'.loc with ⟨sp', ct', ad'⟩
    rw [hl'] at h1 h2 h3 h4 hr
    rw [hloc] at h1 h2 h3 h4 hr0 ⊢
    simp only [Loc.at] at h1 h2 h3 h4 hr hr0
    subst h1 h2
    congr 1
    omega
  -- a write that covers a byte of the row and is visible to the read: its thread and phase
  have hwriter : ∀ {i' : Nat} {w' : Ref} {dst' : Acc} {bytes : List Byte}, i' < 16 →
      X.MemWrites w' dst' bytes → dst'.Covers (a.loc.at i') →
      ∃ h1 i1 pc1, w' = .thread (h1, i1) ∧ X.get (h1, i1) = some ⟨pc1, .wr dst' bytes⟩ ∧
        X.Access (h1, i1) dst' true ∧ h1 < L.threads ∧
        c = h1 / L.block ∧ (bar0Before X (h1, i1) = 3 ∨ bar0Before X (h1, i1) = 6) := by
    intro i' w' dst' bytes hi' hw' hcov'
    obtain ⟨⟨h1, i1⟩, rfl⟩ := hA.thread_only hw'.intent hcov' (hin i' hi')
    have hacc1 : X.Access (h1, i1) dst' true := hw'.intent
    obtain ⟨p1, p2, p3⟩ := hA.phase hacc1 hcov' (hin i' hi')
    rcases hw' with ⟨pc1, hg1⟩ | ⟨old, pc1, hg1⟩
    · exact ⟨h1, i1, pc1, rfl, hg1, hacc1, p1, p2, p3⟩
    · exact (hrmw _ _ _ _ _ hg1).elim
  by_cases hex : ∃ k0 < k, ∃ pc' a' bs', X.get (g, k0) = some ⟨pc', .wr a' bs'⟩ ∧
      a'.loc = a.loc ∧ a'.size = 16
  · -- the lane's last 16-byte write of the row
    obtain ⟨k', hk'k, ⟨pc', a', bs', hget', hloc', hsz'⟩, hbetween⟩ := exists_last hex
    have hacc' : X.Access (g, k') a' true := .inr (.inl ⟨bs', ⟨pc', hget'⟩, rfl⟩)
    have hcovW : ∀ i', i' < 16 → a'.Covers (a.loc.at i') := fun i' hi' => by
      have := hcovR i' hi'
      unfold Acc.Covers at this ⊢
      rw [hloc', hsz', ← hsz]
      exact this
    have hb6 : bar0Before X (g, k') = 6 := by
      rcases (hA.phase hacc' (hcovW 0 (by omega)) (hin 0 (by omega))).2.2 with h3 | h6
      · have := hconv hacc' (hcovW 0 (by omega)) (hin 0 (by omega)) h3
        omega
      · exact h6
    have hbl' : bs'.length = 16 := (hlen _ _ _ _ hget').trans hsz'
    refine .inl ⟨k', hk'k, pc', a', bs', hget', hloc', hsz', ?_, fun k'' h1 h2 pc'' a'' bs'' hg''
      hs'' hl'' => hbetween k'' h1 h2 ⟨pc'', a'', bs'', hg'', hl'', hs''⟩⟩
    apply List.ext_getElem?
    intro i'
    by_cases hi' : i' < 16
    · have hres := ConflictsOrdered.read_byte hX hR he (hsz ▸ hi') hnr (hin i' hi')
        (w := .thread (g, k')) (.inl ⟨pc', hget'⟩) (hcovW i' hi')
        (same_thread hacc' hacc hk'k (hcovW i' hi') (hcovR i' hi')) (by
          intro w' dst' bytes hw' hcov' hvis
          obtain ⟨h1, i1, pc1, rfl, hg1, hacc1, hh1, hc1, hph⟩ := hwriter hi' hw' hcov'
          rcases hph with h3 | h6
          · -- a conversion store precedes the tile loop
            have hk' : k' < (X.tr g).length := by omega
            exact .inr (bar_before hB hX hb ⟨hh1, hgk, hc1.symm.trans hgc⟩ hk'
              (by rw [bar0UpTo_of_access hacc1]; omega))
          · obtain rfl : h1 = g := hA.owner hacc1 hacc (.inl rfl) hcov' (hcovR i' hi')
              (hin i' hi') (h6.trans hbar.symm)
            rcases Nat.lt_trichotomy i1 k' with h | h | h
            · exact .inr (same_thread hacc1 hacc' h hcov' (hcovW i' hi'))
            · exact .inl (by rw [h])
            · rcases Nat.lt_trichotomy i1 k with h' | h' | h'
              · -- a 16-byte write of the row between `k'` and `k`: there is none
                obtain ⟨hs1, hl1⟩ := hsame hacc1 hi' hcov' h6
                exact (hbetween i1 h h' ⟨pc1, dst', bytes, hg1, hl1, hs1⟩).elim
              · subst h'
                rw [hrd] at hg1
                cases hg1
              · exact (asym hvis (same_thread hacc hacc1 h' (hcovR i' hi') hcov')).elim)
      rw [hres, wbyte_at hloc', List.getElem?_map]
      obtain ⟨v, hv⟩ : ∃ v, bs'[i']? = some v := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [hv]
      rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  · -- no 16-byte write of the row yet: the conversion loop's stores
    refine .inr ⟨fun k' hk' pc' a' bs' hg' hs' hl' => hex ⟨k', hk', pc', a', bs', hg', hl', hs'⟩,
      ?_⟩
    apply List.ext_getElem?
    intro i'
    by_cases hi' : i' < 16
    · obtain ⟨hw, iw, pcw, aw, bw, hgw, hcw, hw3⟩ := hcover _ (hin i' hi')
      have haccw : X.Access (hw, iw) aw true := .inr (.inl ⟨bw, ⟨pcw, hgw⟩, rfl⟩)
      obtain ⟨hhw, hcw', -⟩ := hA.phase haccw hcw (hin i' hi')
      have hres := ConflictsOrdered.read_byte hX hR he (hsz ▸ hi') hnr (hin i' hi')
        (w := .thread (hw, iw)) (.inl ⟨pcw, hgw⟩) hcw
        (.inl (hB.handoff0 hX hb hw g iw k ⟨hhw, hgk, hcw'.symm.trans hgc⟩ hk
          (by rw [bar0UpTo_of_access haccw]; omega))) (by
          intro w' dst' bytes hw' hcov' hvis
          obtain ⟨h1, i1, pc1, rfl, hg1, hacc1, hh1, hc1, hph⟩ := hwriter hi' hw' hcov'
          rcases hph with h3 | h6
          · -- another conversion store of the byte: the same thread, the same event
            obtain rfl : h1 = hw := hA.owner hacc1 haccw (.inl rfl) hcov' hcw (hin i' hi')
              (h3.trans hw3.symm)
            obtain rfl : i1 = iw := honce hacc1 haccw hcov' hcw (hin i' hi') h3 hw3
            exact .inl rfl
          · -- a tile-loop write of the row: the lane's own, and not before the read
            obtain rfl : h1 = g := hA.owner hacc1 hacc (.inl rfl) hcov' (hcovR i' hi')
              (hin i' hi') (h6.trans hbar.symm)
            obtain ⟨hs1, hl1⟩ := hsame hacc1 hi' hcov' h6
            rcases Nat.lt_trichotomy i1 k with h' | h' | h'
            · exact (hex ⟨i1, h', pc1, dst', bytes, hg1, hl1, hs1⟩).elim
            · subst h'
              rw [hrd] at hg1
              cases hg1
            · exact (asym hvis (same_thread hacc hacc1 h' (hcovR i' hi') hcov')).elim)
      rw [hres, hcontent hgw hcw (hin i' hi') hw3]
      have hoff : (a.loc.at i').addr - L.sharedBase = o + i' := by
        rw [hloc]
        simp only [Loc.at]
        omega
      rw [hoff]
      simp [hi']
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

end PTX.Kernels.FlashKdaFwd.Protocol

end

public section

/-! # Which write a read of an output buffer returns, and what a tensor store writes

The last part of the read-back theorems (`ReadBack.lean` has the input buffers, the early reads
and the bf16 state copy). The bytes of the result leave the block (the "CTA") through its store
leader (thread 160 of the block), in three ways:

1. **a partial last tile**: the store leader reads the live rows of the output buffer with
   ordinary loads (`ld.shared.v4.b32`: four read events of four bytes each) and writes them to
   global memory with `st.global.b16`;
2. **a full tile**: sixteen tensor stores (asynchronous copies from shared to global memory)
   whose source is the output buffer;
3. **the final state**: sixteen tensor stores whose source is the FP32 state buffer, which is
   the whole union region.

In all three the bytes read are the bytes that a compute thread (threads 0 to 127) wrote. This
file says which write: the **last write of the byte by the compute thread that owns it**, in the
tile for (1) and (2), in the epilogue for (3).

## The witness: `LastWrite`

`LastWrite X g l cnt n iw aw bw`: event `iw` of thread `g` is a write event with footprint `aw`
and bytes `bw` that covers byte `l`; a count `cnt iw` over the thread's earlier events is `n`;
and no later write event of the thread that covers `l` has count `n`. Two instances:

* `OutLast L X c o ga u l iw aw bw`: thread = compute thread `ga` of block `c`, count = its
  arrivals on the mbarrier `storeFull o` before the event, `n = u`. Since a compute thread
  arrives on `storeFull o` once per tile that uses output buffer `o`, this is "the thread's last
  write of `l` in tile `2 u + o`".
* `FinalLast L X c ga l iw aw bw`: count = the thread's `bar.sync 0` before the event, `n = 7`:
  "the thread's last write of `l` in the epilogue".

That such a write exists is `StoreCover.out_last` and `StoreCover.final_last` (from the
contract `StoreCover`: a compute thread has written all its bytes when it arrives, resp. when
it reaches its eighth `bar.sync 0`).

## The theorems

* **D.1** `UnionFacts.leader_read_byte`, `UnionFacts.leader_read`: a read event of the store
  leader of bytes of output buffer `o`, after `u + 1` successful polls of `storeFull o`, returns
  at each byte the byte of the owner's `OutLast` write. The list form takes the content as a
  function `oc` of the offset in the buffer: `bs = (List.range a.size).map fun i => oc (off + i)`,
  under the hypothesis `hoc`: the owner's last write of byte `off + i` in the tile carries
  `oc (off + i)` there. `hoc` speaks of write events of compute threads only.
* **D.2, a tile** `UnionFacts.tile_source_byte`, `UnionFacts.tile_store_write`: for a tensor
  store of the store leader issued in the tile loop (six `bar.sync 0` before it) after `u + 1`
  successful polls of `storeFull o`, whose slot `(x, y, z)` reads byte `l` of output buffer
  `o`: the byte that its write stage puts into global memory is the byte of the owner's
  `OutLast` write of `l`.
* **D.2, the final state** `UnionFacts.final_source_byte`, `UnionFacts.final_store_write`: for
  a tensor store of the store leader with eight `bar.sync 0` before it, whose slot reads byte
  `l`: the byte written is the byte of the owner's `FinalLast` write of `l`.

The `_write` forms are about a performed write `X.MemWrites (.async i (.write (.store x y z)))
dst bytes` and a location `gl` that `dst` covers, and conclude `wbyte dst bytes gl = …`: the
shape of the result fields `outputValue` and `stateValue` (`Proof/Top/Safety.lean`).

## How they are proved

A copy store writes at a slot the byte it read there (`TensorStore.writeByte_read`). The byte
read is the library's `ConflictsOrdered.read_byte` on the order of the union region
(`UnionFacts.ordered`): the witness is visible to the read, and every other performed write of
the byte that is visible to the read is the witness or is visible to it.

The three readers are the leader's thread read (D.1), the source read of a tile store and the
source read of a final-state store. By class of the other writer:

* the witness is visible to the reader: `output_before_leader`; `StoreFacts.publish_output`;
  the proxy fence 3774 and the CTA barrier (`publish_of_bar`);
* the owner's earlier writes of the same phase: `same_thread`, for all three;
* the owner's later writes in the tile loop: the reader is visible to them
  (`leader_before_output`; `StoreFacts.release_output`), then asymmetry; for a final-state
  store they come before the witness (`bar_before`);
* the writes of the final state: the reader is visible to them (`bar_before`; the group wait
  and `release_of_bar`), then asymmetry; for a final-state store they are the owner's, and the
  witness is the last of them;
* the load of the initial state: visible to the witness (`init_before_thread`), for all three;
* the loads of the tiles: they write other bytes than an output buffer (`input_output_apart`);
  for a final-state store they are visible to the witness (`load_before_thread`).

"Asymmetry" is `modelCausality_asymm` (visibility at a byte has no cycle) and needs
`SyncGuarded L K X`, as in `ReadBack.lean`; the final-state theorems do not need it. The first
two readers share `UnionFacts.out_others`. For the kernel, `Facts.syncGuarded`
(`ResultGuard.lean`) proves `SyncGuarded` from the protocol contract and consistency.

A read of the store leader with at most five `bar.sync 0` before it (its share of the
conversion loop reads the same addresses) cannot have `u + 1 ≥ 1` successful polls of
`storeFull o` in the kernel; the theorem does not ask for the count of `bar.sync 0` and
excludes that case by asymmetry (such a read would be visible to the witness write through the
CTA barrier).

## Hypotheses beyond the contracts

Consistency; `SyncGuarded L K X` (D.1 and the tile store); `hrmw` (the kernel has no atomic
instruction: `Export.no_rmw`); for the stores `sp.reduce = none` (`Top.tensorStore_form`). -/

namespace PTX.Kernels.FlashKdaFwd.Protocol
open PTX PTX.Frame AsyncCopy MBarrier
open PTX.V5 (arrivals arrivesOn okPolls)

variable {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}
  {T : Nat → Nat} {O : Owners}

/-! ## The last write of a byte by a thread, among the events with a given count -/

/-- Event `iw` of thread `g` is a write event (footprint `aw`, bytes `bw`) that covers byte `l`
and has count `n` (`cnt i` is a count over the thread's events before event `i`), and no later
write event of the thread that covers `l` has count `n`. -/
structure LastWrite (X : Execution) (g : Nat) (l : Loc) (cnt : Nat → Nat) (n iw : Nat)
    (aw : Acc) (bw : List Byte) : Prop where
  /-- The event is a write event. -/
  get : ∃ pcw, X.get (g, iw) = some ⟨pcw, .wr aw bw⟩
  /-- It covers the byte. -/
  covers : aw.Covers l
  /-- Its count is `n`. -/
  count : cnt iw = n
  /-- No later write event of the thread that covers the byte has count `n`. -/
  last : ∀ i' pc' a' b', iw < i' → X.get (g, i') = some ⟨pc', .wr a' b'⟩ → a'.Covers l →
    cnt i' ≠ n

/-- **The last write exists** when the thread has a write of the byte with count `n` before
position `e`, and every write event with count `n` comes before `e`. -/
theorem LastWrite.exists_of {g : Nat} {l : Loc} {cnt : Nat → Nat} {n e : Nat}
    (h : ∃ i < e, ∃ pcw aw bw, X.get (g, i) = some ⟨pcw, .wr aw bw⟩ ∧ aw.Covers l ∧ cnt i = n)
    (hbound : ∀ i pc a b, X.get (g, i) = some ⟨pc, .wr a b⟩ → cnt i = n → i < e) :
    ∃ iw aw bw, LastWrite X g l cnt n iw aw bw := by
  obtain ⟨iw, -, ⟨pcw, aw, bw, hget, hcov, hcnt⟩, hlast⟩ :=
    exists_last (P := fun i => ∃ pcw aw bw, X.get (g, i) = some ⟨pcw, .wr aw bw⟩ ∧
      aw.Covers l ∧ cnt i = n) h
  exact ⟨iw, aw, bw, ⟨pcw, hget⟩, hcov, hcnt, fun i' pc' a' b' hi' hg' hc' hn' =>
    hlast i' hi' (hbound i' pc' a' b' hg' hn') ⟨pc', a', b', hg', hc', hn'⟩⟩

/-- **The last write of byte `l` by compute thread `ga` of block `c` in the tile that is use
`u` of output buffer `o`**: a write event that covers `l`, with `u` arrivals of the thread on
`storeFull o` before it, and no later write event of the thread that covers `l` has `u` arrivals
before it. -/
@[expose]
def OutLast (L : Launch) (X : Execution) (c : Nat) (o : Fin 2) (ga : Fin 128) (u : Nat)
    (l : Loc) (iw : Nat) (aw : Acc) (bw : List Byte) : Prop :=
  LastWrite X (computeThread L c ga) l
    (fun i => arrivals ((Bar.storeFull o).loc L c) ((X.tr (computeThread L c ga)).take i)) u iw
    aw bw

/-- **The last write of byte `l` by compute thread `ga` of block `c` in the epilogue**: a write
event that covers `l`, with seven `bar.sync 0` of the thread before it, and no later write event
of the thread that covers `l` has seven before it. -/
@[expose]
def FinalLast (L : Launch) (X : Execution) (c : Nat) (ga : Fin 128) (l : Loc) (iw : Nat)
    (aw : Acc) (bw : List Byte) : Prop :=
  LastWrite X (computeThread L c ga) l (fun i => bar0Before X (computeThread L c ga, i)) 7 iw
    aw bw

/-- Byte `off` of the output buffer of store stage `o` of block `c`. -/
@[expose]
def outByte (L : Launch) (c o off : Nat) : Loc :=
  ⟨.shared, c, L.sharedBase + (86912 + 4096 * o + off)⟩

theorem outByte_in {c o off : Nat} (h : off < 4096) : InOutput L c o (outByte L c o off) := by
  simp only [InOutput, InShared, outByte]
  refine ⟨trivial, trivial, ?_, ?_⟩ <;> omega

/-- The store leader is a launched thread of its block, and no compute thread. -/
theorem storeLeader_lt (hb : L.block = 192) {c : Nat} (hc : c < L.grid) :
    storeLeader L c < L.threads := thr_lt hb hc (by decide)

theorem storeLeader_div (hb : L.block = 192) {c : Nat} : storeLeader L c / L.block = c :=
  thr_div hb (by decide)

theorem storeLeader_ne_compute {c : Nat} (a : Fin 128) :
    storeLeader L c ≠ computeThread L c a := by
  unfold computeThread storeLeader thr
  have := a.isLt
  omega

/-! ## The witnesses exist -/

section witness
variable (C : StoreCover L X O) (hSt : StoreFacts L X) (hI : InitFacts L X)
  (hB : BarFacts L X T) (hN : NoEvents K X) (hX : Consistent L K A mem0 X) (hb : L.block = 192)
include C hB hX hb

include hSt hI hN in
/-- **The owner's last write of a byte of output buffer `o` in the tile exists** once the store
leader has `u + 1` successful polls of `storeFull o`: the poll observed the owner's arrival
with `u` earlier ones (`StoreFacts.full_handoff`), before which the owner wrote the byte
(`StoreCover.out_cover`). -/
theorem StoreCover.out_last {c : Nat} (hc : c < L.grid) (o : Fin 2) {k u : Nat}
    (hpolls : u + 1 ≤ okPolls ((Bar.storeFull o).loc L c) ((X.tr (storeLeader L c)).take k))
    {l : Loc} (hlo : InOutput L c o.val l) :
    ∃ (ga : Fin 128) (iw : Nat) (aw : Acc) (bw : List Byte),
      O.out l = ga.val ∧ OutLast L X c o ga u l iw aw bw := by
  obtain ⟨j, pcj, par, acq, sc, -, hw, hq⟩ := MbarRing.UnitHandoff.exists_poll hpolls
  obtain ⟨xa, hxa, hs⟩ := hSt.full_handoff hI hB hN hX hb hc o (storeLeader L c) j pcj par
    acq sc u ⟨0, rfl⟩ hw (by rw [Nat.add_zero]; exact hq)
    (computeThread L c ⟨O.out l, C.out_lt o.isLt hlo⟩) ⟨_, rfl⟩
  obtain ⟨rs, ⟨tx, cnt, pcx, hxget⟩, -⟩ := id hs
  obtain ⟨i0, pcw, aw0, bs0, hi0, hwget, hwcov, harr⟩ :=
    C.out_cover ⟨O.out l, C.out_lt o.isLt hlo⟩ o hxget hlo rfl
  obtain ⟨iw, aw, bw, hlast⟩ := LastWrite.exists_of (X := X)
    (g := computeThread L c ⟨O.out l, C.out_lt o.isLt hlo⟩) (l := l)
    (cnt := fun i => arrivals ((Bar.storeFull o).loc L c)
      ((X.tr (computeThread L c ⟨O.out l, C.out_lt o.isLt hlo⟩)).take i)) (n := u) (e := xa)
    ⟨i0, hi0, pcw, aw0, bs0, hwget, hwcov, harr.trans hxa⟩ (by
      intro i pc a b hget hcnt
      have hle : i ≤ xa := MbarRing.arrival_index_ge hxget
        (by simp [arrivesOn, sourceArrive]) hxa hcnt.le
      rcases Nat.lt_or_eq_of_le hle with h | h
      · exact h
      · subst h
        rw [hget] at hxget
        cases hxget)
  exact ⟨⟨O.out l, C.out_lt o.isLt hlo⟩, iw, aw, bw, rfl, hlast⟩

/-- **The owner's last write of a byte of the union region in the epilogue exists** once the
store leader has passed its eighth `bar.sync 0`: the owner has made its eighth
(`BarFacts.peer_bar0`), before which it wrote the byte (`StoreCover.final_cover`). -/
theorem StoreCover.final_last {c : Nat} (hc : c < L.grid) {k : Nat}
    (hk : k < (X.tr (storeLeader L c)).length)
    (h8 : 8 ≤ bar0Before X (storeLeader L c, k)) {l : Loc} (hl : InUnion L c l) :
    ∃ (ga : Fin 128) (iw : Nat) (aw : Acc) (bw : List Byte),
      O.final l = ga.val ∧ FinalLast L X c ga l iw aw bw := by
  have hlt := computeThread_lt hb hc ⟨O.final l, C.final_lt hl⟩
  have hdiv : computeThread L c ⟨O.final l, C.final_lt hl⟩ / L.block = c :=
    computeThread_div hb _
  obtain ⟨e, pce, md, he, heq⟩ := hB.peer_bar0 hX hb hlt
    (hdiv.trans (storeLeader_div hb).symm) hk (show 7 + 1 ≤ _ from h8)
  obtain ⟨i0, pcw, aw0, bs0, hi0, hwget, hwcov, hb7⟩ :=
    C.final_cover ⟨O.final l, C.final_lt hl⟩ he heq hl rfl
  obtain ⟨iw, aw, bw, hlast⟩ := LastWrite.exists_of (X := X)
    (g := computeThread L c ⟨O.final l, C.final_lt hl⟩) (l := l)
    (cnt := fun i => bar0Before X (computeThread L c ⟨O.final l, C.final_lt hl⟩, i)) (n := 7)
    (e := e) ⟨i0, hi0, pcw, aw0, bs0, hwget, hwcov, hb7⟩ (by
      intro i pc a b hget hcnt
      exact before_bar he hget rfl (by rw [hcnt, heq]))
  exact ⟨⟨O.final l, C.final_lt hl⟩, iw, aw, bw, rfl, hlast⟩

end witness

/-! ## The other writers of a byte of an output buffer -/

/-- **Every performed write of a byte of output buffer `o` that is visible to a reader `e` is
the owner's last write of the tile or is visible to it**, for a reader `e` (the store leader's
read event or the source read of its tensor store) that is visible to the owner's writes of the
later tiles (`hlater`) and to the writes of the final state (`hfinal`). The writers of the byte
are the owner in the tile loop, the compute threads in the epilogue, and one load of the
initial state. -/
theorem UnionFacts.out_others (U : UnionFacts L X T O) (hS : StateFacts L X)
    (hI : InitFacts L X) (hB : BarFacts L X T) (hN : NoEvents K X)
    (hX : Consistent L K A mem0 X) (hb : L.block = 192) (hg : SyncGuarded L K X)
    (hrmw : ∀ e pc a o n, X.get e ≠ some ⟨pc, .rmw a o n⟩) {c : Nat} (hc : c < L.grid)
    {o : Fin 2} {l : Loc} (hlo : InOutput L c o.val l) {ga : Fin 128} {u iw : Nat} {aw : Acc}
    {bw : List Byte} (hown : O.out l = ga.val) (hlast : OutLast L X c o ga u l iw aw bw)
    {e : Ref}
    (hlater : ∀ i1, i1 < (X.tr (computeThread L c ga)).length →
      u + 1 + 1 ≤ okPolls ((Bar.storeEmpty o).loc L c) ((X.tr (computeThread L c ga)).take i1) →
      modelCausality L X l e (.thread (computeThread L c ga, i1)))
    (hfinal : ∀ g1 i1, g1 < L.threads → g1 / L.block = c → i1 < (X.tr g1).length →
      bar0Before X (g1, i1) = 7 → modelCausality L X l e (.thread (g1, i1)))
    {w' : Ref} {dst' : Acc} {bytes : List Byte} (hw' : X.MemWrites w' dst' bytes)
    (hcov' : dst'.Covers l) (hvis : modelCausality L X l w' e) :
    w' = .thread (computeThread L c ga, iw) ∨
      modelCausality L X l w' (.thread (computeThread L c ga, iw)) := by
  have hl' : InUnion L c l := hlo.union o.isLt
  obtain ⟨⟨pcw, hwget⟩, hcov, harr, hno⟩ := hlast
  have haccw : X.Access (computeThread L c ga, iw) aw true :=
    .inr (.inl ⟨bw, ⟨pcw, hwget⟩, rfl⟩)
  have hkw : iw < (X.tr (computeThread L c ga)).length := (List.getElem?_eq_some_iff.mp hwget).1
  obtain ⟨-, hpollw, -⟩ := U.thread haccw hcov hl'
  rcases intent_cases hN hw'.intent hcov' hl' with ⟨g1, i1, rfl, hacc1⟩ |
    ⟨g1, i1, pc1, al1, sp1, x1, y1, z1, rfl, -, hiss1, hwl1⟩ |
    ⟨_, _, _, _, _, _, _, _, -, hfalse, -⟩
  · -- a thread write
    obtain ⟨hgc1, -, hcls1⟩ := U.thread hacc1 hcov' hl'
    obtain ⟨ev1, hev1, -, -⟩ := access_kind hacc1
    have hg1 := V5.Frame.lt_of_get hX hev1
    have hk1 : i1 < (X.tr g1).length := (List.getElem?_eq_some_iff.mp hev1).1
    have asym : modelCausality L X l e (.thread (g1, i1)) → False := fun h =>
      modelCausality_asymm hX.effectValidity hX.object
        (DepStepAcyclic.of_dependency hX.dependency) hg hX.guardOk
        (show X.RefPresent (.thread (g1, i1)) from ⟨_, hev1⟩) h hvis
    rcases hcls1 with ⟨hw1, -⟩ | ⟨_, _, _, hw1, -⟩ | ⟨a1, o1, hg1', hw1, hb1, hl1, hgt1, hown1⟩ |
      ⟨_, _, hw1, -⟩ | ⟨a1, hg1', hw1, hb1, hown1⟩
    · cases hw1
    · cases hw1
    · -- a write of the tile loop: the owner's
      obtain rfl : o = o1 := Fin.ext (output_stage_unique hlo hl1)
      obtain rfl : a1 = ga := Fin.ext (hown1.symm.trans hown)
      subst hg1'
      obtain ⟨pc1, hwr1⟩ :
          ∃ pc1, X.get (computeThread L c a1, i1) = some ⟨pc1, .wr dst' bytes⟩ := by
        rcases hw' with h | ⟨old, pc1, h⟩
        · exact h
        · exact (hrmw _ _ _ _ _ h).elim
      rcases Nat.lt_trichotomy i1 iw with h | h | h
      · exact .inr (same_thread hacc1 haccw h hcov' hcov)
      · exact .inl (by rw [h])
      · -- a later write of the owner is in a later tile: the reader is visible to it
        have hmono := countP_take_mono (arrivesOn ((Bar.storeFull o).loc L c))
          (X.tr (computeThread L c a1)) h.le
        have hne := hno i1 pc1 dst' bytes h hwr1 hcov'
        refine (asym (hlater i1 hk1 ?_)).elim
        have hne' : arrivals ((Bar.storeFull o).loc L c)
            ((X.tr (computeThread L c a1)).take i1) ≠ u := hne
        unfold arrivals at harr hne' hgt1
        omega
    · cases hw1
    · exact (asym (hfinal g1 i1 hg1 hgc1 hk1 hb1)).elim
  · -- a byte write of a load: of the initial state, which the owner's poll observed
    have hcov1 := load_covers hiss1 hwl1
    have hg1 := V5.Frame.lt_of_get hX hiss1
    rcases U.load hiss1 hwl1 hl' with ⟨hm1, -⟩ | ⟨s1, hm1, hbar1, hl1, -⟩
    · obtain ⟨rfl, -, -⟩ := hS.issue hg1 hiss1 hm1
      obtain ⟨jj, pcp, par, acq, sc, hjk, hwp, -⟩ :=
        MbarRing.UnitHandoff.exists_poll (X := X) (c := 0) hpollw
      exact .inr (init_before_thread hS hI hB hN hX hb hc hiss1 hm1 hwp hjk hkw hcov1)
    · exact (input_output_apart s1.isLt hl1 hlo).elim
  · cases hfalse

/-! ## D.1: the store leader's reads of an output buffer -/

/-- **A read of the store leader of a byte of an output buffer returns the byte of the owner's
last write of the tile.** The read is event `k` of the store leader of block `c`, with `u + 1`
successful polls of `storeFull o` before it; the witness is the `OutLast` write of the byte by
its owner `ga`. -/
theorem UnionFacts.leader_read_byte (U : UnionFacts L X T O) (hF : LifeFacts L X T)
    (hLd : LoadFacts L X) (hSt : StoreFacts L X) (hS : StateFacts L X) (hI : InitFacts L X)
    (hB : BarFacts L X T) (hN : NoEvents K X) (hX : Consistent L K A mem0 X)
    (hb : L.block = 192) (hg : SyncGuarded L K X)
    (hrmw : ∀ e pc a o n, X.get e ≠ some ⟨pc, .rmw a o n⟩) {c : Nat} (hc : c < L.grid)
    {k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (hrd : X.get (storeLeader L c, k) = some ⟨pc, .rd a bs⟩) {j : Nat} (hj : j < a.size)
    {o : Fin 2} (hl : InOutput L c o.val (a.loc.at j)) {ga : Fin 128} {u iw : Nat} {aw : Acc}
    {bw : List Byte} (hown : O.out (a.loc.at j) = ga.val)
    (hlast : OutLast L X c o ga u (a.loc.at j) iw aw bw)
    (hpolls : okPolls ((Bar.storeFull o).loc L c) ((X.tr (storeLeader L c)).take k) = u + 1) :
    bs[j]? = some (wbyte aw bw (a.loc.at j)) := by
  have hl' : InUnion L c (a.loc.at j) := hl.union o.isLt
  have hacc : X.Access (storeLeader L c, k) a false := .inl ⟨bs, ⟨pc, hrd⟩, rfl⟩
  have ha : a.Covers (a.loc.at j) := ⟨rfl, rfl, Nat.le_add_right _ _, by
    simp only [Loc.at]
    omega⟩
  have hk : k < (X.tr (storeLeader L c)).length := (List.getElem?_eq_some_iff.mp hrd).1
  have hsl := storeLeader_lt hb hc
  have hsdiv : storeLeader L c / L.block = c := storeLeader_div hb
  have hgl := computeThread_lt hb hc ga
  have hgdiv : computeThread L c ga / L.block = c := computeThread_div hb ga
  obtain ⟨⟨pcw, hwget⟩, hcov, harr, -⟩ := id hlast
  have haccw : X.Access (computeThread L c ga, iw) aw true :=
    .inr (.inl ⟨bw, ⟨pcw, hwget⟩, rfl⟩)
  have hkw : iw < (X.tr (computeThread L c ga)).length := (List.getElem?_eq_some_iff.mp hwget).1
  have hv : modelCausality L X (a.loc.at j) (.thread (computeThread L c ga, iw))
      (.thread (storeLeader L c, k)) :=
    output_before_leader hSt hI hB hN hX hb hc o ga (Nat.le_of_eq harr) hk (by omega)
  -- the read is of the class `leader`
  obtain ⟨hbarR, hgateR⟩ : bar0Before X (storeLeader L c, k) = 6 ∧
      arrivals ((Bar.storeEmpty o).loc L c) ((X.tr (storeLeader L c)).take k) + 1 ≤
        okPolls ((Bar.storeFull o).loc L c) ((X.tr (storeLeader L c)).take k) := by
    obtain ⟨-, -, hcls⟩ := U.thread hacc ha hl'
    rcases hcls with ⟨-, hb2⟩ | ⟨a2, s2, hg2, -⟩ | ⟨_, _, _, hw2, -⟩ |
      ⟨o2, -, -, hb2, hl2, hgt2⟩ | ⟨_, _, hw2, -⟩
    · -- an early read would be visible to the witness write, which is visible to the read
      have hbw : 6 ≤ bar0Before X (computeThread L c ga, iw) := by
        obtain ⟨-, -, hclsw⟩ := U.thread haccw hcov hl'
        rcases hclsw with ⟨hw3, -⟩ | ⟨_, _, _, hw3, -⟩ | ⟨_, _, _, _, hb3, -⟩ |
          ⟨_, _, hw3, -⟩ | ⟨_, _, _, hb3, -⟩
        · cases hw3
        · cases hw3
        · omega
        · cases hw3
        · omega
      exact (modelCausality_asymm hX.effectValidity hX.object
        (DepStepAcyclic.of_dependency hX.dependency) hg hX.guardOk
        (show X.RefPresent (.thread (storeLeader L c, k)) from ⟨_, hrd⟩) hv
        (bar_before hB hX hb ⟨hsl, hgl, hsdiv.trans hgdiv.symm⟩ hkw
          (by rw [bar0UpTo_of_access hacc]; omega))).elim
    · exact (storeLeader_ne_compute a2 hg2).elim
    · cases hw2
    · obtain rfl : o = o2 := Fin.ext (output_stage_unique hl hl2)
      exact ⟨hb2, hgt2⟩
    · cases hw2
  have he : X.MemReads (.thread (storeLeader L c, k)) a bs := .inl ⟨pc, hrd⟩
  exact ConflictsOrdered.read_byte hX (U.ordered hF hLd hSt hS hI hB hN hX hb c) he hj
    (by
      rintro i' acc old new ⟨h1, pc', h2⟩
      cases h1
      rw [hrd] at h2
      cases h2)
    hl' (w := .thread (computeThread L c ga, iw)) (.inl ⟨pcw, hwget⟩) hcov hv
    (fun w' dst' bytes hw' hcov' hvis =>
      U.out_others hS hI hB hN hX hb hg hrmw hc hl hown hlast
        (fun i1 hi1 hp => leader_before_output hSt hI hB hN hX hb hc o ga (j := u)
          (by omega) hi1 hp)
        (fun g1 i1 hg1 hgc1 hk1 hb1 => bar_before hB hX hb ⟨hsl, hg1, hsdiv.trans hgc1.symm⟩
          hk1 (by rw [bar0UpTo_of_access hacc]; omega))
        hw' hcov' hvis)

/-- **D.1. A read of the store leader of an output buffer returns the content of the tile.**
Event `k` of the store leader of block `c` reads `a.size` bytes at offset `off` of output
buffer `o`, after `u + 1` successful polls of `storeFull o` (so in tile `2 u + o`). `oc` is the
content of the buffer in that tile. `hoc` is the content of the compute threads' writes, for
the bytes of the read: the owner's last write of the byte in the tile (`OutLast`) carries
`oc` of the byte's offset there. That such a write exists is derived (`StoreCover.out_last`). -/
theorem UnionFacts.leader_read (U : UnionFacts L X T O) (C : StoreCover L X O)
    (hF : LifeFacts L X T) (hLd : LoadFacts L X) (hSt : StoreFacts L X) (hS : StateFacts L X)
    (hI : InitFacts L X) (hB : BarFacts L X T) (hN : NoEvents K X)
    (hX : Consistent L K A mem0 X) (hb : L.block = 192) (hg : SyncGuarded L K X)
    (hrmw : ∀ e pc a o n, X.get e ≠ some ⟨pc, .rmw a o n⟩) {c : Nat} (hc : c < L.grid)
    {k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (hrd : X.get (storeLeader L c, k) = some ⟨pc, .rd a bs⟩) (o : Fin 2) (u off : Nat)
    (oc : Nat → Option Byte)
    (hpolls : okPolls ((Bar.storeFull o).loc L c) ((X.tr (storeLeader L c)).take k) = u + 1)
    (hloc : a.loc = outByte L c o.val off) (hsz : off + a.size ≤ 4096)
    (hoc : ∀ i < a.size, ∀ (ga : Fin 128) (iw : Nat) (aw : Acc) (bw : List Byte),
      O.out (outByte L c o.val (off + i)) = ga.val →
      OutLast L X c o ga u (outByte L c o.val (off + i)) iw aw bw →
        wbyte aw bw (outByte L c o.val (off + i)) = oc (off + i)) :
    bs = (List.range a.size).map fun i => oc (off + i) := by
  have he : X.MemReads (.thread (storeLeader L c, k)) a bs := .inl ⟨pc, hrd⟩
  have hlen : bs.length = a.size := (hX.rf _ a bs he).1
  apply List.ext_getElem?
  intro i'
  by_cases hi' : i' < a.size
  · have hlocj : a.loc.at i' = outByte L c o.val (off + i') := by
      rw [hloc]
      simp only [outByte, Loc.at, Loc.mk.injEq, true_and]
      omega
    have hin : InOutput L c o.val (a.loc.at i') := by
      rw [hlocj]
      exact outByte_in (by omega)
    obtain ⟨ga, iw, aw, bw, hown, hlast⟩ :=
      C.out_last hSt hI hB hN hX hb hc o (Nat.le_of_eq hpolls.symm) hin
    rw [U.leader_read_byte hF hLd hSt hS hI hB hN hX hb hg hrmw hc hrd hi' hin hown hlast hpolls,
      hlocj, hoc i' hi' ga iw aw bw (hlocj ▸ hown) (hlocj ▸ hlast)]
    simp [hi']
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-! ## D.2: the byte a tensor store writes to global memory -/

/-- The record of an issued tensor store has the specification of the issue event. -/
theorem store_spec (hX : Consistent L K A mem0 X) {i : EvId} {pc al : Nat}
    {sp : TensorStore.Spec} (hiss : X.get i = some ⟨pc, .tensorStore al sp⟩)
    {rec : TensorStore.Observation} (hrec : X.tensorStores i = some rec) : rec.spec = sp := by
  obtain ⟨⟨a', pc', hio⟩, -⟩ := hX.store i rec hrec
  rw [hiss] at hio
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorStore.injEq] at hio
  exact hio.2.2.symm

/-- **The byte of a performed write of a tensor store is the byte its source read returned**:
a write stage of a copy store (no reduction) that covers `gl` wrote at `gl` the byte that the
store's record holds as read for the same slot. -/
theorem store_write_read (hX : Consistent L K A mem0 X) {i : EvId} {pc al x y z : Nat}
    {sp : TensorStore.Spec} (hiss : X.get i = some ⟨pc, .tensorStore al sp⟩)
    (hred : sp.reduce = none) {dst : Acc} {bytes : List Byte}
    (hw : X.MemWrites (.async i (.write (.store x y z))) dst bytes) {gl : Loc}
    (hgl : dst.Covers gl) :
    ∃ rec b, X.tensorStores i = some rec ∧ TensorStore.readByte rec x y z = some b ∧
      TensorStore.writeLoc sp x y z = some gl ∧ wbyte dst bytes gl = some b := by
  obtain ⟨rec, addr, b, hrec, -, hwl, hwb, hsz, rfl, -⟩ := hw
  have hspec := store_spec hX hiss hrec
  obtain ⟨-, -, hok⟩ := hX.store i rec hrec
  obtain ⟨hrb, -⟩ := TensorStore.writeByte_read hok (hspec ▸ hred) hwb
  have hloc : dst.loc = gl := covers_one hsz hgl
  refine ⟨rec, b, hrec, hrb, ?_, ?_⟩
  · rw [← hspec, hwl, hloc]
  · simp [wbyte, hloc]

section stores
variable (U : UnionFacts L X T O) (hF : LifeFacts L X T) (hLd : LoadFacts L X)
  (hSt : StoreFacts L X) (hS : StateFacts L X) (hI : InitFacts L X) (hB : BarFacts L X T)
  (hN : NoEvents K X) (hX : Consistent L K A mem0 X) (hb : L.block = 192)
  (hrmw : ∀ e pc a o n, X.get e ≠ some ⟨pc, .rmw a o n⟩)
include U hF hLd hSt hS hI hB hN hX hb hrmw

/-- **The source read of a tensor store of a tile returns the byte of the owner's last write of
the tile.** The store is event `i` of the store leader of block `c`, issued in the tile loop
(six `bar.sync 0` before it) after `u + 1` successful polls of `storeFull o`; its slot
`(x, y, z)` reads byte `l` of output buffer `o`; `b` is the byte its record holds as read. -/
theorem UnionFacts.tile_source_byte (hg : SyncGuarded L K X) {c : Nat} (hc : c < L.grid)
    {i pc al x y z : Nat} {sp : TensorStore.Spec}
    (hiss : X.get (storeLeader L c, i) = some ⟨pc, .tensorStore al sp⟩)
    (hbar : bar0Before X (storeLeader L c, i) = 6) {l : Loc}
    (hrl : TensorStore.readLoc sp x y z = some l) {o : Fin 2} (hlo : InOutput L c o.val l)
    {ga : Fin 128} {u iw : Nat} {aw : Acc} {bw : List Byte} (hown : O.out l = ga.val)
    (hlast : OutLast L X c o ga u l iw aw bw)
    (hpolls : okPolls ((Bar.storeFull o).loc L c) ((X.tr (storeLeader L c)).take i) = u + 1)
    {rec : TensorStore.Observation} (hrec : X.tensorStores (storeLeader L c, i) = some rec)
    {b : Byte} (hrb : TensorStore.readByte rec x y z = some b) : some b = wbyte aw bw l := by
  have hl' : InUnion L c l := hlo.union o.isLt
  have hcovS := store_covers hiss hrl
  have his : i < (X.tr (storeLeader L c)).length := (List.getElem?_eq_some_iff.mp hiss).1
  have hsl := storeLeader_lt hb hc
  have hsdiv : storeLeader L c / L.block = c := storeLeader_div hb
  obtain ⟨⟨pcw, hwget⟩, hcov, harr, -⟩ := id hlast
  have haccw : X.Access (computeThread L c ga, iw) aw true :=
    .inr (.inl ⟨bw, ⟨pcw, hwget⟩, rfl⟩)
  -- the store is of the class `tile`
  have hgate : arrivals ((Bar.storeEmpty o).loc L c) ((X.tr (storeLeader L c)).take i) + 1 ≤
      okPolls ((Bar.storeFull o).loc L c) ((X.tr (storeLeader L c)).take i) := by
    obtain ⟨-, -, hcs⟩ := U.store hiss hrl hl'
    rcases hcs with ⟨o2, -, hlo2, hgate⟩ | hbar8
    · obtain rfl : o = o2 := Fin.ext (output_stage_unique hlo hlo2)
      exact hgate
    · omega
  have hv : modelCausality L X l (.thread (computeThread L c ga, iw))
      (.async (storeLeader L c, i) (.read (.store x y z))) :=
    hSt.publish_output hI hB hN hX hb hc o ga haccw hcov hlo (Nat.le_of_eq harr) his
      (by omega) hcovS
  have hspec := store_spec hX hiss hrec
  obtain ⟨⟨addr, hissue⟩, -⟩ := hX.store _ rec hrec
  have hm : X.MemReads (.async (storeLeader L c, i) (.read (.store x y z)))
      ⟨l, 1, false, false, .cta, 0, false⟩ [some b] :=
    ⟨rec, addr, b, hrec, hissue, hspec ▸ hrl, hrb, rfl, rfl⟩
  have hl0 : (⟨l, 1, false, false, .cta, 0, false⟩ : Acc).loc.at 0 = l := by simp [Loc.at]
  have hres := ConflictsOrdered.read_byte hX (U.ordered hF hLd hSt hS hI hB hN hX hb c) hm
    Nat.one_pos
    (by
      rintro i' acc old new ⟨h1, -⟩
      cases h1)
    (by rw [hl0]; exact hl') (w := .thread (computeThread L c ga, iw)) (.inl ⟨pcw, hwget⟩)
    (by rw [hl0]; exact hcov)
    (by rw [hl0]; exact hv)
    (by
      rw [hl0]
      intro w' dst' bytes hw' hcov' hvis
      refine U.out_others hS hI hB hN hX hb hg hrmw hc hlo hown hlast
        (fun i1 hi1 hp => hSt.release_output hI hB hN hX hb hc o ga hiss hrl hlo (j := u)
          (by omega) hi1 hp hcovS)
        (fun g1 i1 hg1 hgc1 hk1 hb1 => ?_) hw' hcov' hvis
      -- a write of the final state: the leader's group wait before its seventh `bar.sync 0`
      obtain ⟨e, pce, md, he, heq⟩ := hB.peer_bar0 hX hb hsl (hsdiv.trans hgc1.symm) hk1
        (show 6 + 1 ≤ bar0Before X (g1, i1) by omega)
      have hise : i < e := before_bar he hiss rfl (by omega)
      obtain ⟨w, hkw, hwe, hwait⟩ := U.store_bar_wait hiss hise he
      have hel : e < (X.tr (storeLeader L c)).length := (List.getElem?_eq_some_iff.mp he).1
      refine release_of_bar hX (hB.handoff0 hX hb) hwait (by omega)
        ⟨hsl, hg1, hsdiv.trans hgc1.symm⟩ hk1 ?_ hcovS
      have hmn := countP_take_mono (Execution.isBarId 0) (X.tr (storeLeader L c))
        (show w + 1 ≤ e from hwe)
      unfold bar0UpTo
      unfold bar0Before at heq hb1 ⊢
      simp only at heq hb1 ⊢
      omega)
  rw [hl0] at hres
  simpa using hres

omit hrmw in
/-- **The source read of a tensor store of the final state returns the byte of the owner's last
write of the epilogue.** The store is event `i` of the store leader of block `c`, with eight
`bar.sync 0` before it; its slot `(x, y, z)` reads byte `l` of the union region. -/
theorem UnionFacts.final_source_byte (hrmw : ∀ e pc a o n, X.get e ≠ some ⟨pc, .rmw a o n⟩)
    {c : Nat} (hc : c < L.grid)
    {i pc al x y z : Nat} {sp : TensorStore.Spec}
    (hiss : X.get (storeLeader L c, i) = some ⟨pc, .tensorStore al sp⟩)
    (hbar : bar0Before X (storeLeader L c, i) = 8) {l : Loc}
    (hrl : TensorStore.readLoc sp x y z = some l) (hl : InUnion L c l)
    {ga : Fin 128} {iw : Nat} {aw : Acc} {bw : List Byte} (hown : O.final l = ga.val)
    (hlast : FinalLast L X c ga l iw aw bw)
    {rec : TensorStore.Observation} (hrec : X.tensorStores (storeLeader L c, i) = some rec)
    {b : Byte} (hrb : TensorStore.readByte rec x y z = some b) : some b = wbyte aw bw l := by
  have hcovS := store_covers hiss hrl
  have his : i < (X.tr (storeLeader L c)).length := (List.getElem?_eq_some_iff.mp hiss).1
  have hsl := storeLeader_lt hb hc
  have hsdiv : storeLeader L c / L.block = c := storeLeader_div hb
  have hgl := computeThread_lt hb hc ga
  have hgdiv : computeThread L c ga / L.block = c := computeThread_div hb ga
  obtain ⟨⟨pcw, hwget⟩, hcov, hb7, hno⟩ := id hlast
  have hb7' : bar0Before X (computeThread L c ga, iw) = 7 := hb7
  have haccw : X.Access (computeThread L c ga, iw) aw true :=
    .inr (.inl ⟨bw, ⟨pcw, hwget⟩, rfl⟩)
  have hkw : iw < (X.tr (computeThread L c ga)).length := (List.getElem?_eq_some_iff.mp hwget).1
  obtain ⟨-, hpollw, -⟩ := U.thread haccw hcov hl
  -- the witness is published by its thread's fence 3774 and the CTA barrier
  have hv : modelCausality L X l (.thread (computeThread L c ga, iw))
      (.async (storeLeader L c, i) (.read (.store x y z))) := by
    obtain ⟨f, pcf, hif, hfget, hlt'⟩ := U.fence_before hB hX hb haccw (.inr rfl) hb7'.le
      (hgdiv.trans hsdiv.symm) his (by omega)
    exact publish_of_bar (hB.handoff0 hX hb) hif hfget ⟨hgl, hsl, hgdiv.trans hsdiv.symm⟩ his
      hlt' hl.1 (hl.2.1.trans hgdiv.symm) hcovS
  have hspec := store_spec hX hiss hrec
  obtain ⟨⟨addr, hissue⟩, -⟩ := hX.store _ rec hrec
  have hm : X.MemReads (.async (storeLeader L c, i) (.read (.store x y z)))
      ⟨l, 1, false, false, .cta, 0, false⟩ [some b] :=
    ⟨rec, addr, b, hrec, hissue, hspec ▸ hrl, hrb, rfl, rfl⟩
  have hl0 : (⟨l, 1, false, false, .cta, 0, false⟩ : Acc).loc.at 0 = l := by simp [Loc.at]
  have hres := ConflictsOrdered.read_byte hX (U.ordered hF hLd hSt hS hI hB hN hX hb c) hm
    Nat.one_pos
    (by
      rintro i' acc old new ⟨h1, -⟩
      cases h1)
    (by rw [hl0]; exact hl) (w := .thread (computeThread L c ga, iw)) (.inl ⟨pcw, hwget⟩)
    (by rw [hl0]; exact hcov)
    (by rw [hl0]; exact hv)
    (by
      rw [hl0]
      intro w' dst' bytes hw' hcov' _
      rcases intent_cases hN hw'.intent hcov' hl with ⟨g1, i1, rfl, hacc1⟩ |
        ⟨g1, i1, pc1, al1, sp1, x1, y1, z1, rfl, -, hiss1, hwl1⟩ |
        ⟨_, _, _, _, _, _, _, _, -, hfalse, -⟩
      · -- a thread write: of a tile (before the epilogue) or the owner's in the epilogue
        obtain ⟨hgc1, -, hcls1⟩ := U.thread hacc1 hcov' hl
        obtain ⟨ev1, hev1, -, -⟩ := access_kind hacc1
        have hg1 := V5.Frame.lt_of_get hX hev1
        rcases hcls1 with ⟨hw1, -⟩ | ⟨_, _, _, hw1, -⟩ | ⟨_, _, _, _, hb1, -⟩ |
          ⟨_, _, hw1, -⟩ | ⟨a1, hg1', hw1, hb1, hown1⟩
        · cases hw1
        · cases hw1
        · exact .inr (bar_before hB hX hb ⟨hg1, hgl, hgc1.trans hgdiv.symm⟩ hkw
            (by rw [bar0UpTo_of_access hacc1]; omega))
        · cases hw1
        · obtain rfl : a1 = ga := Fin.ext (hown1.symm.trans hown)
          subst hg1'
          obtain ⟨pc1, hwr1⟩ :
              ∃ pc1, X.get (computeThread L c a1, i1) = some ⟨pc1, .wr dst' bytes⟩ := by
            rcases hw' with h | ⟨old, pc1, h⟩
            · exact h
            · exact (hrmw _ _ _ _ _ h).elim
          rcases Nat.lt_trichotomy i1 iw with h | h | h
          · exact .inr (same_thread hacc1 haccw h hcov' hcov)
          · exact .inl (by rw [h])
          · exact (hno i1 pc1 dst' bytes h hwr1 hcov' hb1).elim
      · -- a byte write of a load: the owner polled for it before the epilogue
        have hcov1 := load_covers hiss1 hwl1
        have hg1 := V5.Frame.lt_of_get hX hiss1
        rcases U.load hiss1 hwl1 hl with ⟨hm1, -⟩ | ⟨s1, hm1, hbar1, hl1, -⟩
        · obtain ⟨rfl, -, -⟩ := hS.issue hg1 hiss1 hm1
          obtain ⟨jj, pcp, par, acq, sc, hjk, hwp, -⟩ :=
            MbarRing.UnitHandoff.exists_poll (X := X) (c := 0) hpollw
          exact .inr (init_before_thread hS hI hB hN hX hb hc hiss1 hm1 hwp hjk hkw hcov1)
        · obtain ⟨rfl, -, -, -⟩ := hLd.full_issue hg1 hiss1 hm1
          have hp := U.polled s1 ga hc hwget (by omega)
          have h1 := hF.full_issues s1 hc
          have h2 := issues_lt hiss1 hm1
          exact .inr (load_before_thread hLd hI hB hN hX hb hc s1 hiss1 hm1 ga hkw (by omega)
            hcov1)
      · cases hfalse)
  rw [hl0] at hres
  simpa using hres

end stores

/-- **D.2, a tile. The byte a tensor store of a tile writes to global memory.** The store is
event `i` of the store leader of block `c`, a copy store (`hred`) issued in the tile loop
(`hbar`) after `u + 1` successful polls of `storeFull o` (so in tile `2 u + o`); its slot
`(x, y, z)` reads byte `off` of output buffer `o` (`hrl`). `oc` is the content of that byte in
the tile; `hoc`: the owner's last write of the byte in the tile carries `oc`. Then a performed
write of the slot that covers `gl` wrote `oc` there, and `gl` is the slot's global location. -/
theorem UnionFacts.tile_store_write (U : UnionFacts L X T O) (C : StoreCover L X O)
    (hF : LifeFacts L X T) (hLd : LoadFacts L X) (hSt : StoreFacts L X) (hS : StateFacts L X)
    (hI : InitFacts L X) (hB : BarFacts L X T) (hN : NoEvents K X)
    (hX : Consistent L K A mem0 X) (hb : L.block = 192) (hg : SyncGuarded L K X)
    (hrmw : ∀ e pc a o n, X.get e ≠ some ⟨pc, .rmw a o n⟩) {c : Nat} (hc : c < L.grid)
    {i pc al x y z : Nat} {sp : TensorStore.Spec}
    (hiss : X.get (storeLeader L c, i) = some ⟨pc, .tensorStore al sp⟩)
    (hred : sp.reduce = none) (hbar : bar0Before X (storeLeader L c, i) = 6) (o : Fin 2)
    (u off : Nat) (hoff : off < 4096)
    (hrl : TensorStore.readLoc sp x y z = some (outByte L c o.val off))
    (hpolls : okPolls ((Bar.storeFull o).loc L c) ((X.tr (storeLeader L c)).take i) = u + 1)
    (oc : Option Byte)
    (hoc : ∀ (ga : Fin 128) (iw : Nat) (aw : Acc) (bw : List Byte),
      O.out (outByte L c o.val off) = ga.val →
      OutLast L X c o ga u (outByte L c o.val off) iw aw bw →
        wbyte aw bw (outByte L c o.val off) = oc)
    {dst : Acc} {bytes : List Byte}
    (hw : X.MemWrites (.async (storeLeader L c, i) (.write (.store x y z))) dst bytes)
    {gl : Loc} (hgl : dst.Covers gl) :
    wbyte dst bytes gl = oc ∧ TensorStore.writeLoc sp x y z = some gl := by
  obtain ⟨rec, b, hrec, hrb, hwl, hwb⟩ := store_write_read hX hiss hred hw hgl
  have hlo : InOutput L c o.val (outByte L c o.val off) := outByte_in hoff
  obtain ⟨ga, iw, aw, bw, hown, hlast⟩ :=
    C.out_last hSt hI hB hN hX hb hc o (Nat.le_of_eq hpolls.symm) hlo
  have h := U.tile_source_byte hF hLd hSt hS hI hB hN hX hb hrmw hg hc hiss hbar hrl hlo hown
    hlast hpolls hrec hrb
  exact ⟨by rw [hwb, h, hoc ga iw aw bw hown hlast], hwl⟩

/-- **D.2, the final state. The byte a tensor store of the final state writes to global
memory.** The store is event `i` of the store leader of block `c`, a copy store with eight
`bar.sync 0` before it; its slot `(x, y, z)` reads byte `l`. `fc` is the content of that byte
of the FP32 state buffer after the epilogue; `hfc`: the owner's last write of `l` in the
epilogue carries `fc`. Then a performed write of the slot that covers `gl` wrote `fc` there. -/
theorem UnionFacts.final_store_write (U : UnionFacts L X T O) (C : StoreCover L X O)
    (hF : LifeFacts L X T) (hLd : LoadFacts L X) (hSt : StoreFacts L X) (hS : StateFacts L X)
    (hI : InitFacts L X) (hB : BarFacts L X T) (hN : NoEvents K X)
    (hX : Consistent L K A mem0 X) (hb : L.block = 192)
    (hrmw : ∀ e pc a o n, X.get e ≠ some ⟨pc, .rmw a o n⟩) {c : Nat} (hc : c < L.grid)
    {i pc al x y z : Nat} {sp : TensorStore.Spec}
    (hiss : X.get (storeLeader L c, i) = some ⟨pc, .tensorStore al sp⟩)
    (hred : sp.reduce = none) (hbar : bar0Before X (storeLeader L c, i) = 8) {l : Loc}
    (hrl : TensorStore.readLoc sp x y z = some l) (fc : Option Byte)
    (hfc : ∀ (ga : Fin 128) (iw : Nat) (aw : Acc) (bw : List Byte), O.final l = ga.val →
      FinalLast L X c ga l iw aw bw → wbyte aw bw l = fc)
    {dst : Acc} {bytes : List Byte}
    (hw : X.MemWrites (.async (storeLeader L c, i) (.write (.store x y z))) dst bytes)
    {gl : Loc} (hgl : dst.Covers gl) :
    wbyte dst bytes gl = fc ∧ TensorStore.writeLoc sp x y z = some gl := by
  obtain ⟨rec, b, hrec, hrb, hwl, hwb⟩ := store_write_read hX hiss hred hw hgl
  have hl : InUnion L c l := by
    have := C.store_in hiss hrl
    rwa [storeLeader_div hb] at this
  have his : i < (X.tr (storeLeader L c)).length := (List.getElem?_eq_some_iff.mp hiss).1
  obtain ⟨ga, iw, aw, bw, hown, hlast⟩ := C.final_last hB hX hb hc his (by omega) hl
  have h := U.final_source_byte hF hLd hSt hS hI hB hN hX hb hrmw hc hiss hbar hrl hl hown
    hlast hrec hrb
  exact ⟨by rw [hwb, h, hfc ga iw aw bw hown hlast], hwl⟩

end PTX.Kernels.FlashKdaFwd.Protocol

end

end

section

public section

/-! # The result facts, from facts about single threads

`Proof/Top/Safety.lean` derives the postcondition from four facts about one consistent
execution (`ResultFacts`): every output byte and every final-state byte has a performed write
in a complete execution (`outputWritten`, `stateWritten`), and a performed write of such a byte
writes the byte of the specified number (`outputValue`, `stateValue`). This file proves the
four fields, in their exact types, from

1. the contracts of the protocol layer (`Facts`, `UnionFacts`, `StoreCover`), consistency and
   `SyncGuarded L kernel X` (the read-back theorems of `ReadBackOut.lean` need it);
2. `StoresIssued P L X`: what the events that write global memory are, and that the store
   leader has issued them all when it exits. The reference layer owes it;
3. `OutContent P L X O`: what the compute threads wrote into the buffers that the store leader
   copies out. The value layer owes it.

Words: a *block* is a thread block (a "CTA", 192 threads); `blockOf P s h` is the block that
works on sequence `s` and head `h`; its *store leader* is its thread 160 (`storeLeader`), its
*compute threads* are its threads 0 to 127. A *tile* is 16 consecutive tokens of a sequence;
token `t` is row `t % 16` of tile `t / 16`. Tile `b` uses *output buffer* `b % 2` of the block's
shared memory (`stageOf b`; 4096 bytes at offset `86912 + 4096 * (b % 2)`), for the `b / 2`-th
time. `outOff row v k` is the offset in an output buffer of byte `k` of the bfloat16 element of
row `row` and value channel `v`; `outStage P s h b off` is the byte that the specification puts
at offset `off` of the buffer in tile `b`.

## How an output byte leaves the block

* **Full tile.** A tensor store of the store leader copies the byte from the output buffer
  (`StoresIssued.tile` says which byte and in which tile). The store writes what it read
  (`UnionFacts.tile_store_write`), which is the last write of the byte by the compute thread
  that owns it, in that tile; `OutContent.stage` says that this write carries the specified
  byte.
* **Partial last tile.** The store leader reads the live rows of the buffer with ordinary loads
  and writes them with `st.global.b16` (a thread write event; `StoresIssued.elem` says it is the
  leader's). The value passes through the leader's registers: `OutContent.elem` is the
  statement about the leader's write event *given what its read events returned*, and
  `UnionFacts.leader_read` with `OutContent.stage` supplies what they returned.
* **Final state.** A tensor store of the store leader with eight `bar.sync 0` before it
  (`StoresIssued.final`) copies the byte from the FP32 state buffer; it writes the owner's last
  write of the epilogue (`UnionFacts.final_store_write`), which `OutContent.final` says carries
  the specified byte.

For the two "written" fields: in a complete execution the store leader has exited
(`Complete.exit_last`), so it has issued a store event for every byte (`StoresIssued.outIssued`,
`stateIssued`), and an issued tensor store has performed all its writes
(`Complete.store_write`).

## What the value layer has to prove (`OutContent`)

All three fields are about thread events only.

* `stage`: for a byte of a live row of tile `b` (offset `off` of the output buffer, row
  `off % 256 / 16`, with `16 * b + row < P.length s`): the last write event of the owning
  compute thread that covers the byte and has `b / 2` arrivals on `storeFull (b % 2)` before it
  (`OutLast`) has the byte `outStage P s h b off` there.
* `elem`: for a write event of the store leader that covers an output byte of token `t`: *if*
  every earlier read event of the leader that reads bytes of live rows of an output buffer,
  after `b / 2 + 1` successful polls of `storeFull (b % 2)`, returned `outStage P s h b` at
  those bytes, *then* the write event has the specified byte at the output byte. This is the
  data flow through the leader's registers: `ld.shared.v4.b32` (four read events), then eight
  `st.global.b16`.
* `final`: for a tensor store of the store leader whose slot `(x, y, z)` writes byte `b` of
  the final-state entry `(v, k)` and reads the shared byte `l`: the last write event of the
  owning compute thread that covers `l` and has seven `bar.sync 0` before it (`FinalLast`) has
  the byte of the binary32 payload of the final state there. It is stated through the store's
  own slot, so it does not name the swizzled layout of the FP32 state buffer.

## Simulator checks

The fields of `StoresIssued` and the event structure behind `OutContent.elem` were tested on
the control-flow simulator (`Gen/simulate.py`). The
simulator carries no data values and no byte layout inside a tensor store's box, so the three
content statements themselves, and the slot-by-slot form of `tile`, are not testable there. -/

namespace PTX.Kernels.FlashKdaFwd.Protocol
open PTX PTX.Frame AsyncCopy MBarrier Recurrence
open PTX.V5 (arrivals okPolls)

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {O : Owners}

/-! ## Names -/

/-- The block that works on sequence `s` and head `h` (`Spec.gridPlace`: block `c` has
sequence `c % N` and head `c / N`). -/
@[expose]
def blockOf (P : Params) (s h : Nat) : Nat := h * P.sequences + s

/-- The store stage (output buffer) that tile `b` uses. It is the tile's use `b / 2` of that
stage. -/
@[expose]
def stageOf (b : Nat) : Fin 2 := ⟨b % 2, Nat.mod_lt _ (by decide)⟩

/-- The offset, in an output buffer, of byte `k` of the bfloat16 element of row `row` (a token
of the tile) and value channel `v`: the buffer is 16 blocks of 8 channels, each block 16 rows of
16 bytes. -/
@[expose]
def outOff (row : Nat) (v : Fin 128) (k : Nat) : Nat :=
  256 * (v.val / 8) + 16 * row + 2 * (v.val % 8) + k

/-- **The specified content of byte `off` of the output buffer in tile `b`** of sequence `s`
and head `h`: the byte `off % 2` of the bfloat16 payload of the output of token
`16 * b + off % 256 / 16`, value channel `8 * (off / 256) + off % 16 / 2`. -/
@[expose]
noncomputable def outStage (P : Params) (s h b off : Nat) : Option Byte :=
  some ((Value.float .bf16 (P.output s h (16 * b + off % 256 / 16)
    ⟨(8 * (off / 256) + off % 16 / 2) % 128, Nat.mod_lt _ (by decide)⟩)).byteAt (off % 2))

theorem outOff_lt {row k : Nat} (v : Fin 128) (hrow : row < 16) (hk : k < 2) :
    outOff row v k < 4096 := by
  unfold outOff
  have := v.isLt
  omega

/-- The row of `outOff row v k`. -/
theorem outOff_row {row k : Nat} (v : Fin 128) (hrow : row < 16) (hk : k < 2) :
    outOff row v k % 256 / 16 = row := by
  unfold outOff
  have := v.isLt
  omega

/-- The specified content at the offset of an element's byte is that byte of the element. -/
theorem outStage_outOff (P : Params) (s h b : Nat) {row k : Nat} (v : Fin 128)
    (hrow : row < 16) (hk : k < 2) :
    outStage P s h b (outOff row v k) =
      some ((Value.float .bf16 (P.output s h (16 * b + row) v)).byteAt k) := by
  have h1 := outOff_row v hrow hk
  have h2 : (8 * (outOff row v k / 256) + outOff row v k % 16 / 2) % 128 = v.val := by
    unfold outOff
    have := v.isLt
    omega
  have h3 : outOff row v k % 2 = k := by
    unfold outOff
    omega
  simp only [outStage, h1, h2, h3]

theorem blockOf_lt (hP : Pre P L mem0) {s h : Nat} (hs : s < P.sequences) (hh : h < P.heads) :
    blockOf P s h < L.grid := by
  rw [hP.grid]
  unfold blockOf
  have : (h + 1) * P.sequences ≤ P.heads * P.sequences := Nat.mul_le_mul_right _ hh
  rw [Nat.mul_comm P.sequences]
  rw [Nat.add_mul] at this
  omega

/-! ## For the reference layer: blocks and result locations are told apart by their numbers

The fields `tile`, `elem`, `final` of `StoresIssued` start from "this event writes the byte
`(P.outLoc s h t v).at k`". The reference layer knows an event's footprint in closed form, in
terms of the sequence `c % N` and the head `c / N` of the event's block `c`; the lemmas here
turn an equality of such locations into equalities of the indices. -/

theorem blockOf_mod {s h : Nat} (hs : s < P.sequences) : blockOf P s h % P.sequences = s := by
  unfold blockOf
  rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt hs

theorem blockOf_div {s h : Nat} (hs : s < P.sequences) : blockOf P s h / P.sequences = h := by
  unfold blockOf
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hs, Nat.zero_add]

/-- A block is the block of its sequence and its head. -/
theorem blockOf_eq (c : Nat) : blockOf P (c % P.sequences) (c / P.sequences) = c := by
  unfold blockOf
  rw [Nat.mul_comm]
  exact Nat.div_add_mod c P.sequences

/-- `a * n + r` determines `a` and `r < n`. -/
theorem mul_add_inj {n a a' r r' : Nat} (hr : r < n) (hr' : r' < n)
    (h : a * n + r = a' * n + r') : a = a' ∧ r = r' := by
  have h1 : (r + a * n) % n = (r' + a' * n) % n := by rw [Nat.add_comm r, Nat.add_comm r', h]
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr,
    Nat.mod_eq_of_lt hr'] at h1
  subst h1
  exact ⟨Nat.eq_of_mul_eq_mul_right (m := n) (by omega) (by omega), rfl⟩

/-- A token of a sequence of the batch is one global token: `firstToken s + t` determines the
sequence `s` and the token `t < length s`. -/
theorem token_inj {length : Nat → Nat} {s s' t t' : Nat} (ht : t < length s)
    (ht' : t' < length s') (h : firstToken length s + t = firstToken length s' + t') :
    s = s' ∧ t = t' := by
  rcases Nat.lt_trichotomy s s' with hlt | rfl | hgt
  · have := Proof.Top.firstToken_add_lt hlt ht
    omega
  · exact ⟨rfl, by omega⟩
  · have := Proof.Top.firstToken_add_lt hgt ht'
    omega

/-- **An output byte determines its sequence, head, token, value channel and byte.** -/
theorem outLoc_at_inj {s s' h h' t t' k k' : Nat} {v v' : Fin 128} (hh : h < P.heads)
    (hh' : h' < P.heads) (ht : t < P.length s) (ht' : t' < P.length s') (hk : k < 2)
    (hk' : k' < 2) (heq : (P.outLoc s h t v).at k = (P.outLoc s' h' t' v').at k') :
    s = s' ∧ h = h' ∧ t = t' ∧ v = v' ∧ k = k' := by
  simp only [Params.outLoc, Loc.at, Loc.mk.injEq, true_and] at heq
  have hv := v.isLt
  have hv' := v'.isLt
  obtain ⟨h1, h2⟩ := mul_add_inj (n := P.heads) hh hh'
    (show (firstToken P.length s + t) * P.heads + h =
      (firstToken P.length s' + t') * P.heads + h' by omega)
  obtain ⟨rfl, rfl⟩ := token_inj ht ht' h1
  exact ⟨rfl, h2, rfl, Fin.ext (by omega), by omega⟩

/-- **A final-state byte determines its sequence, head, entry and byte.** -/
theorem stateLoc_at_inj {s s' h h' b b' : Nat} {v v' k k' : Fin 128} (hh : h < P.heads)
    (hh' : h' < P.heads) (hb : b < 4) (hb' : b' < 4)
    (heq : (P.stateLoc s h v k).at b = (P.stateLoc s' h' v' k').at b') :
    s = s' ∧ h = h' ∧ v = v' ∧ k = k' ∧ b = b' := by
  simp only [Params.stateLoc, Loc.at, Loc.mk.injEq, true_and] at heq
  have hv := v.isLt
  have hv' := v'.isLt
  have hk := k.isLt
  have hk' := k'.isLt
  obtain ⟨h1, h2⟩ := mul_add_inj (n := P.heads) hh hh'
    (show s * P.heads + h = s' * P.heads + h' by omega)
  exact ⟨h1, h2, Fin.ext (by omega), Fin.ext (by omega), by omega⟩

/-! ## The two contracts -/

/-- **The events that write global memory** (proved in `Proof/Ref/Assembly/Buffers.lean`). The
first four
fields say what an event is that writes a byte of the result: they are about one thread's
event and counts over the events of that thread before it. The last two say that the store
leader of a block has issued an event for every byte of its result when it exits. -/
structure StoresIssued (P : Params) (L : Launch) (X : Execution) : Prop where
  /-- A tensor store whose slot `(x, y, z)` writes byte `k` of the output of token `t` and
  value channel `v` of `(s, h)` is a store of the store leader of the block of `(s, h)`, issued
  in the tile loop (six `bar.sync 0` before it) after `t / 16 / 2 + 1` successful polls of the
  mbarrier `storeFull` of the stage of tile `t / 16`, and the slot reads the byte at offset
  `outOff (t % 16) v k` of that stage's output buffer. -/
  tile : ∀ {g i pc al x y z s h t k : Nat} {sp : TensorStore.Spec} {v : Fin 128},
    s < P.sequences → h < P.heads → t < P.length s → k < 2 →
    X.get (g, i) = some ⟨pc, .tensorStore al sp⟩ →
    TensorStore.writeLoc sp x y z = some ((P.outLoc s h t v).at k) →
      g = storeLeader L (blockOf P s h) ∧ bar0Before X (g, i) = 6 ∧
      okPolls ((Bar.storeFull (stageOf (t / 16))).loc L (blockOf P s h)) ((X.tr g).take i) =
        t / 16 / 2 + 1 ∧
      TensorStore.readLoc sp x y z =
        some (outByte L (blockOf P s h) (stageOf (t / 16)).val (outOff (t % 16) v k))
  /-- A write event of a thread that covers a byte of the output of a token of `(s, h)` is an
  event of the store leader of the block of `(s, h)` (a `st.global.b16` of the partial last
  tile). -/
  elem : ∀ {g i pc s h t k : Nat} {a : Acc} {bs : List Byte} {v : Fin 128},
    s < P.sequences → h < P.heads → t < P.length s → k < 2 →
    X.get (g, i) = some ⟨pc, .wr a bs⟩ → a.Covers ((P.outLoc s h t v).at k) →
      g = storeLeader L (blockOf P s h)
  /-- A tensor store whose slot writes a byte of the final state of `(s, h)` is a store of the
  store leader of the block of `(s, h)` with eight `bar.sync 0` before it. -/
  final : ∀ {g i pc al x y z s h b : Nat} {sp : TensorStore.Spec} {v k : Fin 128},
    s < P.sequences → h < P.heads → b < 4 →
    X.get (g, i) = some ⟨pc, .tensorStore al sp⟩ →
    TensorStore.writeLoc sp x y z = some ((P.stateLoc s h v k).at b) →
      g = storeLeader L (blockOf P s h) ∧ bar0Before X (g, i) = 8
  /-- No write event of a thread covers a byte of the final state. -/
  finalAsync : ∀ {g i pc s h b : Nat} {a : Acc} {bs : List Byte} {v k : Fin 128},
    s < P.sequences → h < P.heads → b < 4 →
    X.get (g, i) = some ⟨pc, .wr a bs⟩ → ¬ a.Covers ((P.stateLoc s h v k).at b)
  /-- When the store leader of the block of `(s, h)` has exited, it has an event for every byte
  of the output of every token of the sequence: a tensor store with a slot that writes the byte
  (a full tile) or a write event that covers it (the partial last tile). -/
  outIssued : ∀ {s h e pce : Nat}, s < P.sequences → h < P.heads →
    X.get (storeLeader L (blockOf P s h), e) = some ⟨pce, .exit⟩ →
    ∀ t < P.length s, ∀ v : Fin 128, ∀ k < 2,
      (∃ i pc al sp x y z,
        X.get (storeLeader L (blockOf P s h), i) = some ⟨pc, .tensorStore al sp⟩ ∧
        TensorStore.writeLoc sp x y z = some ((P.outLoc s h t v).at k)) ∨
      (∃ i pc a bs, X.get (storeLeader L (blockOf P s h), i) = some ⟨pc, .wr a bs⟩ ∧
        a.Covers ((P.outLoc s h t v).at k))
  /-- When the store leader of the block of `(s, h)` has exited, it has issued a tensor store
  with a slot that writes each byte of the final state of `(s, h)`. -/
  stateIssued : ∀ {s h e pce : Nat}, s < P.sequences → h < P.heads →
    X.get (storeLeader L (blockOf P s h), e) = some ⟨pce, .exit⟩ →
    ∀ v k : Fin 128, ∀ b < 4, ∃ i pc al sp x y z,
      X.get (storeLeader L (blockOf P s h), i) = some ⟨pc, .tensorStore al sp⟩ ∧
      TensorStore.writeLoc sp x y z = some ((P.stateLoc s h v k).at b)

/-- **The content of the writes that the store leader copies out** (proved in
`Proof/Ref/Assembly/Values.lean`; see the module comment). Every field is about write and read
events of threads. -/
structure OutContent (P : Params) (L : Launch) (X : Execution) (O : Owners) : Prop where
  /-- The owning compute thread's last write of a byte of a live row of the output buffer in
  tile `b` carries the specified byte. -/
  stage : ∀ {s h : Nat}, s < P.sequences → h < P.heads → ∀ b off : Nat, off < 4096 →
    16 * b + off % 256 / 16 < P.length s →
    ∀ (ga : Fin 128) (iw : Nat) (aw : Acc) (bw : List Byte),
      O.out (outByte L (blockOf P s h) (stageOf b).val off) = ga.val →
      OutLast L X (blockOf P s h) (stageOf b) ga (b / 2)
        (outByte L (blockOf P s h) (stageOf b).val off) iw aw bw →
        wbyte aw bw (outByte L (blockOf P s h) (stageOf b).val off) = outStage P s h b off
  /-- A write event of the store leader that covers an output byte carries the specified byte
  there, given that its earlier reads of live rows of the output buffers returned the specified
  content of their tiles. -/
  elem : ∀ {s h t k i pc : Nat} {a : Acc} {bs : List Byte} {v : Fin 128},
    s < P.sequences → h < P.heads → t < P.length s → k < 2 →
    X.get (storeLeader L (blockOf P s h), i) = some ⟨pc, .wr a bs⟩ →
    a.Covers ((P.outLoc s h t v).at k) →
    (∀ j < i, ∀ (pcr : Nat) (ar : Acc) (br : List (Option Byte)) (b off : Nat),
      X.get (storeLeader L (blockOf P s h), j) = some ⟨pcr, .rd ar br⟩ →
      ar.loc = outByte L (blockOf P s h) (stageOf b).val off → off + ar.size ≤ 4096 →
      okPolls ((Bar.storeFull (stageOf b)).loc L (blockOf P s h))
        ((X.tr (storeLeader L (blockOf P s h))).take j) = b / 2 + 1 →
      (∀ n < ar.size, 16 * b + (off + n) % 256 / 16 < P.length s) →
        br = (List.range ar.size).map fun n => outStage P s h b (off + n)) →
      wbyte a bs ((P.outLoc s h t v).at k) =
        some ((Value.float .bf16 (P.output s h t v)).byteAt k)
  /-- The owning compute thread's last write in the epilogue of the shared byte that a
  final-state store copies to byte `b` of entry `(v, k)` carries the byte of the final state. -/
  final : ∀ {s h b i pc al x y z : Nat} {sp : TensorStore.Spec} {l : Loc} {v k : Fin 128},
    s < P.sequences → h < P.heads → b < 4 →
    X.get (storeLeader L (blockOf P s h), i) = some ⟨pc, .tensorStore al sp⟩ →
    TensorStore.writeLoc sp x y z = some ((P.stateLoc s h v k).at b) →
    TensorStore.readLoc sp x y z = some l →
    ∀ (ga : Fin 128) (iw : Nat) (aw : Acc) (bw : List Byte), O.final l = ga.val →
      FinalLast L X (blockOf P s h) ga l iw aw bw →
        wbyte aw bw l = some ((Value.float .f32 (P.state s h v (P.length s) k)).byteAt b)

/-! ## The writers of global memory -/

/-- **A performed write that covers a byte of global memory is a write event of a thread or a
write stage of a tensor store**: a tensor load writes shared memory, and the kernel has no
atomic, no linear copy and no cluster-launch-control request. -/
theorem global_write_cases {A : List Assumption} (hX : Consistent L kernel A mem0 X) {w : Ref}
    {a : Acc} {bs : List Byte} {gl : Loc} (hw : X.MemWrites w a bs) (hc : a.Covers gl)
    (hgl : gl.space = .global) :
    (∃ g i pc, w = .thread (g, i) ∧ X.get (g, i) = some ⟨pc, .wr a bs⟩) ∨
    (∃ g i x y z, w = .async (g, i) (.write (.store x y z))) := by
  rcases w with ⟨g, k⟩ | ⟨⟨g, i⟩, part⟩
  · rcases hw with ⟨pc, he⟩ | ⟨old, pc, he⟩
    · exact .inl ⟨g, k, pc, rfl, he⟩
    · exact (no_rmw hX he).elim
  · cases part
    case async.writeStore x y z => exact .inr ⟨g, i, x, y, z, rfl⟩
    case async.writeLoad x y z =>
      obtain ⟨o, addr, b, -, hiss, hwl, -⟩ := hw
      have hsp := load_space hX hiss
      obtain ⟨slot, -, hloc⟩ := Option.map_eq_some_iff.mp hwl
      have : a.loc.space = .shared := by
        rw [← hloc]
        exact hsp
      rw [← hc.1, hgl] at this
      cases this
    case async.writeCopy =>
      obtain ⟨s, hcp, -⟩ := hw
      exact ((noEvents hX).copy _ _ hcp).elim
    case async.writeElem j =>
      obtain ⟨s, hcp, -⟩ := hw
      exact ((noEvents hX).copy _ _ hcp).elim
    case async.writeCta c =>
      obtain ⟨_, _, hi, -⟩ := hw
      exact ((noEvents hX).clc _ _ _ hi).elim
    all_goals exact hw.elim

/-- **In a complete execution the store leader of every block has exited.** -/
theorem leader_exits (hP : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hd : Complete L X) {c : Nat} (hc : c < L.grid) :
    ∃ e pce, X.get (storeLeader L c, e) = some ⟨pce, .exit⟩ := by
  rcases hd.1 _ (storeLeader_lt hP.block hc) with hcancel | ⟨pc, hlast⟩
  · obtain ⟨-, request, h⟩ := hcancel
    obtain ⟨i, s, ts, -, hi, -⟩ := hX.clc.canceled_has_issue h
    exact (Proof.Top.noClcIssue hX hi).elim
  · refine ⟨(X.tr (storeLeader L c)).length - 1, pc, ?_⟩
    change (X.tr (storeLeader L c))[(X.tr (storeLeader L c)).length - 1]? = _
    rwa [← List.getLast?_eq_getElem?]

/-! ## The four fields of `ResultFacts` -/

section fields
variable (hP : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (S : StoresIssued P L X)
include hP hX S

/-- **`ResultFacts.outputWritten`.** -/
theorem outputWritten : Complete L X → ∀ s < P.sequences, ∀ h < P.heads, ∀ t < P.length s,
    ∀ v : Fin 128, ∀ k < 2, ∃ w a bs, X.MemWrites w a bs ∧
      a.Covers ((P.outLoc s h t v).at k) := by
  intro hd s hs h hh t ht v k hk
  obtain ⟨e, pce, he⟩ := leader_exits hP hX hd (blockOf_lt hP hs hh)
  rcases S.outIssued hs hh he t ht v k hk with ⟨i, pc, al, sp, x, y, z, hiss, hwl⟩ |
    ⟨i, pc, a, bs, hget, hcov⟩
  · obtain ⟨o, b, -, -, hw⟩ := hd.store_write hX ⟨pc, hiss⟩ hwl
    exact ⟨_, _, _, hw, rfl, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩
  · exact ⟨.thread (_, i), a, bs, .inl ⟨pc, hget⟩, hcov⟩

/-- **`ResultFacts.stateWritten`.** -/
theorem stateWritten : Complete L X → ∀ s < P.sequences, ∀ h < P.heads, ∀ v k : Fin 128,
    ∀ b < 4, ∃ w a bs, X.MemWrites w a bs ∧ a.Covers ((P.stateLoc s h v k).at b) := by
  intro hd s hs h hh v k b hb
  obtain ⟨e, pce, he⟩ := leader_exits hP hX hd (blockOf_lt hP hs hh)
  obtain ⟨i, pc, al, sp, x, y, z, hiss, hwl⟩ := S.stateIssued hs hh he v k b hb
  obtain ⟨o, b', -, -, hw⟩ := hd.store_write hX ⟨pc, hiss⟩ hwl
  exact ⟨_, _, _, hw, rfl, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩

variable (F : Facts P L X) (U : UnionFacts L X (ctaTiles P) O) (C : StoreCover L X O)
  (V : OutContent P L X O)
include F U C V

/-- **`ResultFacts.outputValue`.** A performed write of an output byte is the write stage of a
tensor store of a full tile, which wrote the owner's last write of the source byte in the tile,
or a write event of the store leader in the partial last tile, whose reads returned the content
of the tile. -/
theorem outputValue (hg : SyncGuarded L kernel X) : ∀ s < P.sequences, ∀ h < P.heads,
    ∀ t < P.length s, ∀ v : Fin 128, ∀ k < 2, ∀ w a bs, X.MemWrites w a bs →
      a.Covers ((P.outLoc s h t v).at k) →
      wbyte a bs ((P.outLoc s h t v).at k) =
        some ((Value.float .bf16 (P.output s h t v)).byteAt k) := by
  intro s hs h hh t ht v k hk w a bs hw hcov
  have hb := hP.block
  have hN := noEvents hX
  have hc := blockOf_lt hP hs hh
  have hrmw : ∀ e pc a o n, X.get e ≠ some ⟨pc, .rmw a o n⟩ := fun _ _ _ _ _ => no_rmw hX
  rcases global_write_cases hX hw hcov rfl with ⟨g, i, pc, rfl, hget⟩ | ⟨g, i, x, y, z, rfl⟩
  · -- the partial last tile: a write event of the store leader
    obtain rfl := S.elem hs hh ht hk hget hcov
    refine V.elem hs hh ht hk hget hcov fun j _ pcr ar br b off hrd hloc hsz hpolls hlive => ?_
    exact U.leader_read C F.life F.load F.store F.state F.init F.bars hN hX hb hg hrmw hc hrd
      (stageOf b) (b / 2) off (outStage P s h b) hpolls hloc hsz fun n hn ga iw aw bw =>
        V.stage hs hh b (off + n) (by omega) (hlive n hn) ga iw aw bw
  · -- a full tile: the write stage of a tensor store
    obtain ⟨rec, addr, b, hrec, ⟨pc, hiss'⟩, hwl, -, hsz, -⟩ := id hw
    have hloc : a.loc = (P.outLoc s h t v).at k := covers_one hsz hcov
    obtain ⟨rfl, hbar, hpolls, hrl⟩ := S.tile hs hh ht hk hiss' (hloc ▸ hwl)
    have hred := (Proof.Top.tensorStore_form hX ⟨pc, hiss'⟩).2.2
    have hrow : t % 16 < 16 := Nat.mod_lt _ (by decide)
    have hoff := outOff_lt v hrow hk
    obtain ⟨hval, -⟩ := U.tile_store_write C F.life F.load F.store F.state F.init F.bars hN hX
      hb hg hrmw hc hiss' hred hbar (stageOf (t / 16)) (t / 16 / 2) (outOff (t % 16) v k) hoff
      hrl hpolls (outStage P s h (t / 16) (outOff (t % 16) v k))
      (V.stage hs hh (t / 16) _ hoff (by rw [outOff_row v hrow hk]; omega)) hw hcov
    rw [hval, outStage_outOff P s h (t / 16) v hrow hk, Nat.div_add_mod]

omit V in
/-- **`ResultFacts.stateValue`**, from the content of the epilogue writes (the field `final`
of `OutContent`). A performed write of a final-state byte is the write stage of a tensor store
of the store leader with eight `bar.sync 0` before it, which wrote the owner's last write of
the source byte in the epilogue. -/
theorem stateValue
    (hfinal : ∀ {s h b i pc al x y z : Nat} {sp : TensorStore.Spec} {l : Loc} {v k : Fin 128},
      s < P.sequences → h < P.heads → b < 4 →
      X.get (storeLeader L (blockOf P s h), i) = some ⟨pc, .tensorStore al sp⟩ →
      TensorStore.writeLoc sp x y z = some ((P.stateLoc s h v k).at b) →
      TensorStore.readLoc sp x y z = some l →
      ∀ (ga : Fin 128) (iw : Nat) (aw : Acc) (bw : List Byte), O.final l = ga.val →
        FinalLast L X (blockOf P s h) ga l iw aw bw →
          wbyte aw bw l = some ((Value.float .f32 (P.state s h v (P.length s) k)).byteAt b)) :
    ∀ s < P.sequences, ∀ h < P.heads, ∀ v k : Fin 128, ∀ b < 4, ∀ w a bs,
      X.MemWrites w a bs → a.Covers ((P.stateLoc s h v k).at b) →
      wbyte a bs ((P.stateLoc s h v k).at b) =
        some ((Value.float .f32 (P.state s h v (P.length s) k)).byteAt b) := by
  intro s hs h hh v k b hb4 w a bs hw hcov
  have hb := hP.block
  have hN := noEvents hX
  have hc := blockOf_lt hP hs hh
  have hrmw : ∀ e pc a o n, X.get e ≠ some ⟨pc, .rmw a o n⟩ := fun _ _ _ _ _ => no_rmw hX
  rcases global_write_cases hX hw hcov rfl with ⟨g, i, pc, rfl, hget⟩ | ⟨g, i, x, y, z, rfl⟩
  · exact (S.finalAsync hs hh hb4 hget hcov).elim
  · obtain ⟨rec, addr, b', hrec, ⟨pc, hiss'⟩, hwl, -, hsz, -⟩ := id hw
    have hloc : a.loc = (P.stateLoc s h v k).at b := covers_one hsz hcov
    obtain ⟨rfl, hbar⟩ := S.final hs hh hb4 hiss' (hloc ▸ hwl)
    have hred := (Proof.Top.tensorStore_form hX ⟨pc, hiss'⟩).2.2
    -- the slot has a shared source byte
    obtain ⟨slot, hslot, -⟩ := Option.bind_eq_some_iff.mp hwl
    have hrl : TensorStore.readLoc rec.spec x y z = some (rec.spec.sharedLoc slot) := by
      simp only [TensorStore.readLoc, hslot, Option.map_some]
    obtain ⟨hval, -⟩ := U.final_store_write C F.life F.load F.store F.state F.init F.bars hN hX
      hb hrmw hc hiss' hred hbar hrl
      (some ((Value.float .f32 (P.state s h v (P.length s) k)).byteAt b))
      (hfinal hs hh hb4 hiss' (hloc ▸ hwl) hrl) hw hcov
    exact hval

/-- **The result facts of one consistent execution**, from the protocol contracts, the events
that write global memory (`StoresIssued`) and the content of the compute threads' writes
(`OutContent`). -/
theorem resultFacts (hg : SyncGuarded L kernel X) : Proof.Top.ResultFacts P L mem0 X where
  outputWritten := outputWritten hP hX S
  outputValue := outputValue hP hX S F U C V hg
  stateWritten := stateWritten hP hX S
  stateValue := stateValue hP hX S F U C V.final

end fields

end PTX.Kernels.FlashKdaFwd.Protocol

end

public section

/-! # The result facts without a safety hypothesis

The read-back theorems use that visibility at a byte has no cycle, which the library proves
for executions whose synchronization is *guarded* (`SyncGuarded`,
`Lemmas/Exec/Order/GuardOrder.lean`:
successful polls head canonical spin loops, no memory order comes from a release/acquire pair
or a thread fence, and no record of an mbarrier history faults before a successful poll).
`syncGuarded` in `Proof/Progress/Progress.lean` gives this from consistency and safety. Here it
follows from the protocol contract instead (`Facts.syncGuarded`): the first two parts are scans
of the decoded program, and the third is `Facts.mbarFaultFree` with `Facts.mbarInitFirst`.

So the result facts need no safety hypothesis: `resultFacts_of_contracts` has the form of the
field `result` of `Top.Layers` (`Proof/Top/Layers.lean`), given the five contracts for the
execution. -/

namespace PTX.Kernels.FlashKdaFwd.Protocol
open PTX PTX.Frame AsyncCopy MBarrier

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {O : Owners}

/-- **Synchronization is guarded in every consistent execution that satisfies the protocol
contract.** -/
theorem Facts.syncGuarded (F : Facts P L X) (hP : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) : SyncGuarded L kernel X where
  spin _ _ _ _ _ _ he := Proof.Top.poll_canonical hX he
  noMemSync e f :=
    ⟨noSynchronizesWith_of (fun _ _ _ _ he => Proof.Progress.noReleasingStore hX he)
      (fun _ _ _ _ _ he => (Proof.Progress.noAtomicEvent hX he).elim) e f,
      not_fenceSync_of_noFence (fun _ _ _ => Proof.Progress.noThreadFence hX) e f⟩
  noFault m _ _ r _ hr _ _ _ := by
    have hmem := List.mem_of_getElem? hr
    by_cases hinit : ∃ n, r.action = .init n
    · obtain ⟨c, hfirst⟩ := F.mbarInitFirst hP hX m (List.ne_nil_of_mem hmem)
      obtain ⟨r0, -, -, hf0, huniq⟩ := hfirst r hmem
      rw [huniq r hmem hinit]
      exact hf0
    · exact F.mbarFaultFree hP hX m r hmem fun n hn => hinit ⟨n, hn⟩

/-- **The result facts of one consistent execution, from the five contracts**: the protocol
contract `Facts`, the classification of the buffer region `UnionFacts`, the source bytes of the
stores `StoreCover` (reference layer, for some owner functions `O`), the events that write
global memory `StoresIssued` (reference layer) and the content of the compute threads' writes
`OutContent` (value layer). -/
theorem resultFacts_of_contracts (hP : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (F : Facts P L X)
    (U : UnionFacts L X (ctaTiles P) O) (C : StoreCover L X O) (S : StoresIssued P L X)
    (V : OutContent P L X O) : Proof.Top.ResultFacts P L mem0 X :=
  resultFacts hP hX S F U C V (F.syncGuarded hP hX)

end PTX.Kernels.FlashKdaFwd.Protocol

end

end
