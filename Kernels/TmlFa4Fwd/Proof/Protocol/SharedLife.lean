-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Iface.Contract
public import Kernels.TmlFa4Fwd.Proof.Lib.Static
public import Lemmas.Kernel.ExitChain
public import Lemmas.V5.Protocol.SharedLife
import Lemmas.Hw.Async.AsyncMBarrier
import Lemmas.Exec.Order.GuardOrder
import Lemmas.Protocol.LoadObserved
import Lemmas.Protocol.ObjectSource
import Lemmas.Protocol.Region
import Lemmas.Hw.Step.BulkWaitReady
import Lemmas.V5.Cert.StaticSafe

public section

/-! # ERR-SHARED-LIFETIME (milestone-2 upper layer)

Every use of a CTA's shared memory is of the issuing thread's own CTA (`LifeCr.own`), and once the
CTA has exited, every use has completed before an exit of one of its threads:

* a thread instruction precedes its own thread's exit (`SharedFinished.of_thread`);
* the source reads of a tensor store are waited for by the output lane's `.read` bulk wait before
  its exit (`LifeCr.store_wait`, `store_finished`);
* a tensor load's notification (Q and Bias stages), a `cp.async` arrive-on (K/V slots), a
  Tensor Core commit's arrive-on (Q-empty, K/V-empty, S-full, O-full) and an MMA's completion are
  observed by a successful poll of a thread of the CTA (`LifeObs`, the rings' hand-offs), and the
  poll's thread exits after it (`finished_of_seen`, a canonical spin resumes the exit);
* a tensor load's byte writes precede its notification (`load_write_finished`), and a `cp.async`
  copy's writes precede the arrive-on that the loader lane makes after it before its exit
  (`LifeCr.copy_arrive`, the arrive-on's `ArriveOk`).

The facts the upper layer does not have yet are the two bundles of hypotheses: `LifeCr` (thread
facts, change requests on `Iface`) and `LifeObs` (ring observations, WP7's `Protocol/Rings*`).
Blueprint: the old tree's `Protocol/Life/*`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Protocol
open PTX PTX.V5 PTX.AsyncCopy PTX.Kernels.TmlFa4Fwd.Proof.Iface

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The asynchronous use `u` is observed by a successful poll of a thread of CTA `c`. -/
@[expose] def Seen (L : Launch) (X : Execution) (u : AsyncCopy.Ref) (c : Nat) : Prop :=
  ∃ w l acq sc, w.1 < L.threads ∧ w.1 / L.block = c ∧ WaitObserves X u w l acq sc

/-- **Thread facts the lifetime proof needs that `Iface` does not state** (change requests
`WP8-life` in `/tmp/tml_v5_iface_cr.md`). -/
structure LifeCr (L : Launch) (X : Execution) : Prop where
  /-- Every use of shared memory is of the issuer's own CTA (`LocalSafety`, a static fact of the
  code: accesses, mbarrier operands, tensor and `cp.async` destinations, commit groups). -/
  own : ∀ e c, SharedUse L X e c → c = e.issuer.1 / L.block
  /-- A tensor store is followed, before its thread's exit, by a `.read` bulk wait covering it
  (`EpiFacts`). -/
  store_wait : ∀ {g k j pc pcx a} {s : TensorStore.Spec}, g < L.threads →
    X.get (g, k) = some ⟨pc, .tensorStore a s⟩ → X.get (g, j) = some ⟨pcx, .exit⟩ →
    ∃ w, k < w ∧ w < j ∧ BulkWaitsFor X .read (g, k) (g, w)
  /-- A `cp.async` copy is followed, before its thread's exit, by a `cp.async.mbarrier.arrive`
  (`LdFacts`: every packet is closed by its arrive-on). -/
  copy_arrive : ∀ {g k j pc pcx} {s : AsyncCopy.Spec}, g < L.threads →
    X.get (g, k) = some ⟨pc, .copy s⟩ → X.get (g, j) = some ⟨pcx, .exit⟩ →
    ∃ i, k < i ∧ i < j ∧ ∃ pci l noinc, X.get (g, i) = some ⟨pci, .asyncArrive l noinc⟩

/-- The contract supplies the thread-local facts used by the shared lifetime proof. -/
theorem lifeCr (ht : Iface.ThreadFacts L X) (hl : Iface.LocalSafety L m X) : LifeCr L X :=
  ⟨hl.sharedOwn, ht.epi.store_wait, ht.ld.copy_arrive⟩

/-- **Ring observations the lifetime proof needs** (WP7, `Protocol/Rings{Load,Tmem}`): once a CTA
has exited, each of its asynchronous notifications was observed by a successful poll of one of its
threads. -/
structure LifeObs (L : Launch) (X : Execution) : Prop where
  /-- A tensor load's notification (Q full: the MMA lane; Bias full: a softmax lane). -/
  load : ∀ i a (s : TensorCopy.Spec), X.TensorIssue i a s → CtaExited L X (i.1 / L.block) →
    Seen L X (.async i (.notify .load)) (i.1 / L.block)
  /-- A `cp.async` arrive-on (K/V full: the MMA lane). -/
  arriveOn : ∀ i l noinc, X.AsyncArrive i l noinc → CtaExited L X (i.1 / L.block) →
    Seen L X (.async i .arriveOn) (i.1 / L.block)
  /-- A commit's notification finishes before an exit. The first Q-empty notification uses
  the ordered completion of the next commit. -/
  commit : ∀ i s rank l, X.Commit i s → TcCommit.target s rank = some l →
    CtaExited L X (i.1 / L.block) →
    SharedFinished L kernel Assumptions.all X (.async i (.tcNotify rank)) (i.1 / L.block)
  /-- An MMA's completion, through a commit tracking it. -/
  mma : ∀ i d s acc mask, X.MmaIssue i d s acc mask → CtaExited L X (i.1 / L.block) →
    ∃ w acq ws, w.1 < L.threads ∧ w.1 / L.block = i.1 / L.block ∧
      AsyncObserved X i .mmaDone w acq ws

/-! ## Exits -/

private theorem lt_of_get (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    {e : Event} (he : X.get (g, k) = some e) : g < L.threads := by
  by_contra h
  simp [Execution.get, hX.outside g (by omega)] at he

private theorem exit_of_exited {c g : Nat} (hx : CtaExited L X c) (hg : g < L.threads)
    (hc : g / L.block = c) : ∃ pc, X.get (g, (X.tr g).length - 1) = some ⟨pc, .exit⟩ := by
  obtain ⟨pc, hl⟩ := hx g hg hc
  rw [List.getLast?_eq_getElem?] at hl
  exact ⟨pc, hl⟩

/-- An event other than an exit is before the thread's last event, an exit. -/
private theorem before_exit {g k pc pcx : Nat} {kd : Kind} (he : X.get (g, k) = some ⟨pc, kd⟩)
    (hne : kd ≠ .exit) (hx : X.get (g, (X.tr g).length - 1) = some ⟨pcx, .exit⟩) :
    k < (X.tr g).length - 1 ∧ (X.tr g).length - 1 < (X.tr g).length := by
  have h1 : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have h2 : (X.tr g).length - 1 < (X.tr g).length := (List.getElem?_eq_some_iff.mp hx).1
  refine ⟨?_, h2⟩
  rcases Nat.lt_or_eq_of_le (show k ≤ (X.tr g).length - 1 by omega) with h | h
  · exact h
  · rw [← h, he] at hx
    cases hx
    exact absurd rfl hne

/-- A successful poll resumes its thread's exit. -/
private theorem poll_resumes_exit (hX : Consistent L kernel Assumptions.all m X) {h j pc par : Nat}
    {l : Loc} {acq : Bool} {sc : MbarScope}
    (hw : X.get (h, j) = some ⟨pc, .wait l par true acq sc⟩) {pcx : Nat}
    (hxh : X.get (h, (X.tr h).length - 1) = some ⟨pcx, .exit⟩) :
    Resumes kernel X (h, j) (h, (X.tr h).length - 1) := by
  obtain ⟨hk, hl⟩ := before_exit hw (by simp) hxh
  obtain ⟨ex, hspin⟩ := poll_canonical hX hw
  exact Resumes.of_spin hw hspin rfl hk hl

/-! ## Observed notifications -/

/-- The record an observation names acts on the observed object. -/
private theorem action_of_observed (hX : Consistent L kernel Assumptions.all m X) {x : Ref}
    {w : EvId} {l : Loc} {acq : Bool} {sc : MbarScope} (h : WaitObserves X x w l acq sc) :
    ∃ act, objectAction X X.async l x = some act := by
  obtain ⟨_, _, a, _, ha, hid, _⟩ := h.before
  have hm := ((hX.tma.2.2.1 l).2.1 a (List.mem_of_getElem? ha)).1
  rw [hid] at hm
  exact ⟨_, hm⟩

/-- An observed tensor load, arrive-on or commit notification has occurred. -/
private theorem present_of_observed (hX : Consistent L kernel Assumptions.all m X) {i w : EvId}
    {q : Part} {l : Loc} {acq : Bool} {sc : MbarScope}
    (hq : q = .notify .load ∨ q = .arriveOn ∨ ∃ r, q = .tcNotify r)
    (h : WaitObserves X (.async i q) w l acq sc) : X.RefPresent (.async i q) := by
  obtain ⟨act, ha⟩ := action_of_observed hX h
  rcases hq with rfl | rfl | ⟨r, rfl⟩
  · simp only [objectAction] at ha
    cases he : X.get i with
    | none => simp [he] at ha
    | some ev =>
      obtain ⟨pc, kind⟩ := ev
      cases kind <;> simp only [he, reduceCtorEq] at ha
      case tensorIssue a s =>
        cases ht : X.tensor i with
        | none => simp [ht] at ha
        | some o =>
          simp only [ht, Option.bind_eq_bind, Option.bind_some] at ha
          split at ha
          · rename_i hh
            exact ⟨o, ht, hh.2⟩
          · cases ha
  · simp only [objectAction] at ha
    cases he : X.get i with
    | none => simp [he] at ha
    | some ev =>
      obtain ⟨pc, kind⟩ := ev
      cases kind <;> simp only [he, reduceCtorEq] at ha
      case asyncArrive l' noinc =>
        split at ha
        · rename_i hh
          exact hh.2
        · cases ha
  · simp only [objectAction] at ha
    cases he : X.get i with
    | none => simp [he] at ha
    | some ev =>
      obtain ⟨pc, kind⟩ := ev
      cases kind <;> simp only [he, reduceCtorEq] at ha
      case tc k =>
        cases k <;> simp only [reduceCtorEq] at ha
        case commit s =>
          split at ha
          · rename_i hh
            exact hh.2
          · cases ha

/-- **An observed notification of an exited CTA is finished.** -/
theorem finished_of_seen (hX : Consistent L kernel Assumptions.all m X) {i : EvId}
    {q : Part} {c : Nat} (hq : q = .notify .load ∨ q = .arriveOn ∨ ∃ r, q = .tcNotify r)
    (hs : Seen L X (.async i q) c) (hx : CtaExited L X c) :
    SharedFinished L kernel Assumptions.all X (.async i q) c := by
  obtain ⟨⟨h, j⟩, l, acq, sc, hh, hc, hob⟩ := hs
  obtain ⟨pc, par, hw⟩ := hob.1
  obtain ⟨pcx, hxh⟩ := exit_of_exited hx hh hc
  exact SharedFinished.of_completedBefore (finish := (h, (X.tr h).length - 1))
    (present_of_observed hX hq hob) ⟨hh, hc, pcx, hxh⟩
    (CompletedBefore.of_before hob.before
      (.single (DepStep.of_resumes L (poll_resumes_exit hX hw hxh))))

/-- A commit notification seen by a poll has been performed. -/
theorem commit_seen_present (hX : Consistent L kernel Assumptions.all m X)
    {i : EvId} {r : Fin 16} {c : Nat} (hs : Seen L X (.async i (.tcNotify r)) c) :
    X.RefPresent (.async i (.tcNotify r)) := by
  obtain ⟨w, l, acq, sc, -, -, hobs⟩ := hs
  exact present_of_observed hX (.inr (.inr ⟨r, rfl⟩)) hobs

/-- An ordered commit notification finishes through the next notification's observer. -/
theorem finished_of_next_commit (hX : Consistent L kernel Assumptions.all m X)
    {i j : EvId} {r : Fin 16} {c : Nat}
    (hn : CommitNext Assumptions.all X (.async i (.tcNotify r)) (.async j (.tcNotify r)))
    (hs : Seen L X (.async j (.tcNotify r)) c) (hx : CtaExited L X c) :
    SharedFinished L kernel Assumptions.all X (.async i (.tcNotify r)) c := by
  obtain ⟨⟨h, k⟩, l, acq, sc, hh, hc, hob⟩ := hs
  obtain ⟨pc, par, hw⟩ := hob.1
  obtain ⟨pcx, hxh⟩ := exit_of_exited hx hh hc
  exact SharedFinished.of_commit_next (finish := (h, (X.tr h).length - 1)) hn.2.2.2.1 hn
    (Witness.of_mbarObserved (mbarObserved_of_waitObserves hX.tma.2.2.1 hn.2.2.2.2.1 hob))
    (.single (DepStep.of_resumes L (poll_resumes_exit hX hw hxh))) ⟨hh, hc, pcx, hxh⟩

/-! ## The asynchronous uses -/

private theorem noBulkPrefetchCode :
    kernel.code.all (fun ins => !Cert.Scan.bulkPrefetchOp ins.op) = true := by
  decide +kernel


section
variable (hX : Consistent L kernel Assumptions.all m X)
include hX

/-- **A tensor load's notification and writes end before an exit of its exited CTA.** -/
private theorem load_finished (hob : LifeObs L X) {i : EvId} {a : Nat} {s : TensorCopy.Spec}
    (hi : X.TensorIssue i a s) (hx : CtaExited L X (i.1 / L.block)) :
    SharedFinished L kernel Assumptions.all X (.async i (.notify .load)) (i.1 / L.block) :=
  finished_of_seen hX (.inl rfl) (hob.load i a s hi hx) hx

/-- **A tensor store's source reads end before its thread's exit.** -/
private theorem store_finished (hcr : LifeCr L X) {i : EvId} {a : Nat}
    {s : TensorStore.Spec} (hi : X.TensorStoreIssue i a s) (hx : CtaExited L X (i.1 / L.block)) :
    SharedFinished L kernel Assumptions.all X (.async i .readsDone) (i.1 / L.block) := by
  obtain ⟨g, k⟩ := i
  obtain ⟨pc, he⟩ := hi
  have hg : g < L.threads := lt_of_get hX he
  obtain ⟨pcx, hxg⟩ := exit_of_exited hx hg rfl
  have hlen : (X.tr g).length - 1 < (X.tr g).length := (List.getElem?_eq_some_iff.mp hxg).1
  obtain ⟨w, -, hwl, hwait⟩ := hcr.store_wait hg he hxg
  have hq : Part.readsDone ∈ GroupWaitStages X (g, k) (.bulk .read) := by
    simp [GroupWaitStages, he]
  have hpres : X.AsyncPresent (g, k) .readsDone :=
    Step.BulkWait.stages_of_returned hX hwait (by simp only; omega) _ hq
  obtain ⟨pcw, rem, hwt, -⟩ := id hwait
  exact SharedFinished.of_observer_exit (finish := (g, (X.tr g).length - 1)) hpres
    (Step.BulkWait.witness_of_waitsFor hwait hq hpres)
    (Resumes.of_blocking hwt (b := false) rfl ⟨rfl, hwl, hlen⟩) ⟨hg, rfl, _, hxg⟩

/-- **An MMA's completion ends before an exit of its exited CTA.** -/
private theorem mma_finished (hob : LifeObs L X) {i : EvId} {d : Nat} {s : TcMma.OperandSpec}
    {acc : Bool} {mask : List Nat} (hi : X.MmaIssue i d s acc mask)
    (hx : CtaExited L X (i.1 / L.block)) :
    SharedFinished L kernel Assumptions.all X (.async i .mmaDone) (i.1 / L.block) := by
  obtain ⟨⟨h, j⟩, acq, ws, hh, hc, hobs⟩ := hob.mma i d s acc mask hi hx
  obtain ⟨n, l, -, hwo⟩ := id hobs
  obtain ⟨⟨pc, par, hw⟩, -⟩ := hwo
  obtain ⟨pcx, hxh⟩ := exit_of_exited hx hh hc
  obtain ⟨hd, hcb⟩ := CompletedBefore.of_observesMma (K := kernel) (A := Assumptions.all)
    hX.tcCommit hobs (.single (DepStep.of_resumes L (poll_resumes_exit hX hw hxh)))
  exact SharedFinished.of_completedBefore (finish := (h, (X.tr h).length - 1)) hd
    ⟨hh, hc, pcx, hxh⟩ hcb

/-- **A `cp.async` copy's writes end before an exit of its exited CTA.** -/
private theorem copy_finished (hcr : LifeCr L X) (hob : LifeObs L X) {i : EvId}
    {s : AsyncCopy.Spec} (hi : X.Copy i s) (hx : CtaExited L X (i.1 / L.block)) :
    SharedFinished L kernel Assumptions.all X (.async i (.write .copy)) (i.1 / L.block) := by
  obtain ⟨g, k⟩ := i
  obtain ⟨pc, he⟩ := hi
  have hg : g < L.threads := lt_of_get hX he
  obtain ⟨pcx, hxg⟩ := exit_of_exited hx hg rfl
  obtain ⟨j, hkj, -, pcj, l, noinc, hj⟩ := hcr.copy_arrive hg he hxg
  have hfin := finished_of_seen hX (.inr (.inl rfl)) (hob.arriveOn (g, j) l noinc ⟨pcj, hj⟩ hx) hx
  have harr : X.async.arrived (g, j) = true := hfin.1
  have ht : TracksCpAsync X (g, k) (g, j) :=
    ⟨rfl, hkj, ⟨s, ⟨pc, he⟩, (actualCopyFrame hX ⟨pc, he⟩).1.completion⟩, l, noinc, ⟨pcj, hj⟩⟩
  have hwr : (X.async.copies (g, k)).writeBytes.isSome := (hX.tma.2.2.2 (g, j) harr).2 _ ht
  exact SharedFinished.of_stage (j := (g, j)) (q := .arriveOn) hwr
    (.inr ⟨rfl, rfl, ht, hwr, harr⟩) hfin

private theorem no_bulkPrefetch {i : EvId} {a : Acc} : ¬ X.BulkPrefetch i a :=
  fun ⟨_, he⟩ => Cert.noBulkPrefetch_of_scan hX noBulkPrefetchCode he

/-- **Every asynchronous use of an exited CTA's shared memory is finished.** -/
private theorem async_finished (ht : Iface.ThreadFacts L X) (hcr : LifeCr L X)
    (hob : LifeObs L X) {i : EvId} {q : Part}
    {c : Nat} (huse : SharedUse L X (.async i q) c) (hx : CtaExited L X c) :
    SharedFinished L kernel Assumptions.all X (.async i q) c := by
  obtain rfl : c = i.1 / L.block := hcr.own _ _ huse
  have hcp : ∀ cp, ¬ X.CpIssue i cp :=
    fun cp ⟨_, he⟩ => ht.mma.no_cp cp (lt_of_get hX he) he rfl
  rcases huse with ⟨hpres, ⟨a, w, hint, hsp, -⟩ | ⟨addr, act, hact⟩⟩ |
      ⟨i', s, heq, -⟩ | ⟨i', address, s, x, y, k, heq, hi, hsl, -⟩ |
      ⟨i', address, s, heq, hi, -⟩ | ⟨i', q', heq, hfin, hsu⟩
  · -- a stage that accesses shared memory
    cases q with
    | mmaRead isB idx =>
      obtain ⟨-, -, hfp⟩ := hint
      rcases hfp with ⟨d, sp, acc, mask, hmi, -⟩ | ⟨c', k', cta, hcpi, -⟩
      · have hf := mma_finished hX hob hmi hx
        exact SharedFinished.of_stage (j := i) (q := .mmaDone) hpres
          (.inr ⟨rfl, rfl, rfl, hpres, hf.1⟩) hf
      · exact (hcp _ hcpi).elim
    | readStore x y k =>
      obtain ⟨-, sp, addr, hti, -⟩ := hint
      have hf := store_finished hX hcr hti hx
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
      obtain ⟨-, ⟨s, hcopy, rfl⟩ | hb⟩ := hint
      · rw [(actualCopyFrame hX hcopy).1.srcGlobal] at hsp
        cases hsp
      · exact (no_bulkPrefetch hX hb).elim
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
      exact load_write_finished hX hti (load_finished hX hob hti hx) (by simp [hslot])
    | writeCta c' =>
      obtain ⟨-, s, tg, hcl, -⟩ := hint
      exact (noClcIssue hX hcl).elim
    | writeCopy =>
      obtain ⟨-, s, hcopy, -⟩ := hint
      exact copy_finished hX hcr hob hcopy hx
    | writeElem j =>
      obtain ⟨-, s, hcopy, hel⟩ := hint
      simp [AsyncCopy.Spec.elems, AsyncCopy.Spec.elemOffsets,
        (actualCopyFrame hX hcopy).1.whole] at hel
    | oldElem j =>
      obtain ⟨-, s, r, hcopy, hw, -⟩ := hint
      rw [(actualCopyFrame hX hcopy).1.whole] at hw
      cases hw
    | _ => exact hint.2.elim
  · -- a stage that acts on an mbarrier object
    have hsrc := objectAction_source
      (r := (⟨.async i q, act, { state := none }, none⟩ : MBarrier.Record Ref)) hact
    cases hsrc with
    | init hid _ _ | inval hid _ _ | arrive hid _ _ | wait hid _ _ | increment hid _ _ =>
      cases hid
    | tensor hid he _ _ =>
      cases hid
      exact load_finished hX hob ⟨_, he⟩ hx
    | arriveOn hid he _ _ _ =>
      cases hid
      exact finished_of_seen hX (.inr (.inl rfl)) (hob.arriveOn _ _ _ ⟨_, he⟩ hx) hx
    | bulk _ he hc _ _ =>
      rw [(actualCopyFrame hX ⟨_, he⟩).1.completion] at hc
      cases hc
    | commit hid he ht _ =>
      cases hid
      exact hob.commit _ _ _ _ ⟨_, he⟩ ht hx
    | clc _ he _ _ _ => exact (noClcIssue hX ⟨_, he⟩).elim
  · cases heq
  · -- a byte write of a load, performed or not
    cases heq
    exact load_write_finished hX hi (load_finished hX hob hi hx) hsl
  · -- the source reads of a store
    cases heq
    exact store_finished hX hcr hi hx
  · -- the final stage of an operation
    cases heq
    rcases hfin with ⟨s, l, hcopy, hcm, rfl⟩ | ⟨s, hcopy, -, rfl⟩ | ⟨l, noinc, -, rfl⟩ |
        ⟨-, rfl⟩ | ⟨s, tg, c', hcl, -⟩ | ⟨a, s, hti, rfl⟩ | ⟨a, s, -, rfl⟩ |
        ⟨s, rank, l, hcm, ht, rfl⟩
    · rw [(actualCopyFrame hX hcopy).1.completion] at hcm
      cases hcm
    · exact copy_finished hX hcr hob hcopy hx
    · exact hsu.elim
    · rcases hsu with ⟨d, s, acc, mask, hmi, -⟩ | ⟨cp, hcpi, -⟩
      · exact mma_finished hX hob hmi hx
      · exact (hcp _ hcpi).elim
    · exact (noClcIssue hX hcl).elim
    · exact load_finished hX hob hti hx
    · exact hsu.elim
    · exact hob.commit _ _ _ _ hcm ht hx

end

/-- A thread instruction that uses shared memory is no exit. -/
private theorem sharedUse_thread_event {e : EvId} {c : Nat} (h : SharedUse L X (.thread e) c) :
    ∃ ev, X.get e = some ev ∧ ∀ pc, ev ≠ ⟨pc, .exit⟩ := by
  rcases h with ⟨-, ⟨a, w, hi, -⟩ | ⟨addr, act, ho⟩⟩ | ⟨i, s, he, ⟨pc, hc⟩, -⟩ |
      ⟨_, _, _, _, _, _, he, -⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, he, -⟩
  · rcases hi with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨old, new, pc, he⟩
    all_goals exact ⟨_, he, fun _ h => by cases h⟩
  · exact objectAction_thread ho
  · cases he
    exact ⟨_, hc, fun _ h => by cases h⟩
  · cases he
  · cases he
  · cases he

/-- **ERR-SHARED-LIFETIME**: no use of a CTA's shared memory is unsafe. -/
theorem noSharedLifetime (_hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Iface.ThreadFacts L X) (_hl : Iface.LocalSafety L m X) (hcr : LifeCr L X)
    (hob : LifeObs L X) : ¬ SharedLifetimeUnsafe L kernel Assumptions.all X := by
  refine sharedLifetime_of_cta_local_thread hX.outside hcr.own fun e c hu => ?_
  rcases e with i | ⟨i, q⟩
  · obtain ⟨ev, he, hne⟩ := sharedUse_thread_event hu
    exact .inl ⟨i, ev, rfl, he, hne⟩
  · exact .inr fun hx => async_finished hX ht hcr hob hu hx

end
end PTX.Kernels.TmlFa4Fwd.Proof.Protocol
