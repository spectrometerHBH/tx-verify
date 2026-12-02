-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Iface.Contract
public import Kernels.TmlFa4Fwd.Assumptions.WellFormed
public import Lemmas.Hw.Tmem.Tmem1Ready
public import Lemmas.Hw.Step.TmemPair
public import Lemmas.Hw.Step.DrainInOrder
public import Lemmas.Hw.Step.CtaBarNamed
public import Kernels.TmlFa4Fwd.Proof.Progress.AsyncSrc
public import Lemmas.Hw.Step.TensorDrainInOrder
public import Lemmas.Hw.Step.StoreDoneInOrder
public import Lemmas.Hw.Step.MmaVisible
public import Lemmas.Exec.Order.GuardSnoc
public import Lemmas.Protocol.CpAsyncArriveOrder
public import Lemmas.Protocol.CpAsyncCompletionOrder

public section

/-! # The Tensor Memory obligation steps

The V5 port of `Lemmas.Exec.Quiet.Progress.TmemOne` for this kernel (`tmem_steps`). The paired
Tensor Memory operations are warp 12's, `cta_group::1` (`MmaFacts.tmem1`). An operation that is not
covered is its lane's last event. If every lane of the warp has made the collective, the
allocator performs it (`Tmem.One.entry_ready`), a counted extension; otherwise a lane of the warp
has not, it has not exited (an exit short of a collective of its warp is an aligned mismatch,
excluded by `LocalSafety.noAligned`), so it is pending, and it ranks below the obligation
(`V5.Progress.rank_thread_lt_tmem`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Progress
open PTX PTX.V5 PTX.V5.Progress Iface

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A thread that has made more than `k` warp-collective `tcgen05` events has a `k`-th. -/
theorem tcK_of_lt {h k : Nat} (hk : k < (X.tr h).countP isTcColl) : ∃ j, X.TcK (h, j) k := by
  obtain ⟨j, e, hj, he, hjk⟩ := NamedBar.exists_ordinal isTcColl (X.tr h) hk
  exact ⟨j, ⟨e, hj, he⟩, hjk⟩

/-- **An open Tensor Memory obligation steps.** -/
theorem tmem_steps (hp : Pre p L m) {T : TileMap} (hc : Iface.Contract p L m T) {M : Iface.Timed L}
    (hmax : Maximal L kernel Assumptions.all m X) (ho : PTX.Descent.Obl L X .tmem) :
    V5.Progress.Steps M m X .tmem := by
  have hX := hmax.1
  have hto := (hc.facts X hX).mma.tmem1
  have htc := (hc.locals X hX).noAligned
  simp only [PTX.Descent.Obl, Tmem.Pair.Drained, not_forall] at ho
  obtain ⟨⟨g, k⟩, pc, grp, dst, act, he, hnc⟩ := ho
  have hg := Frame.lt_of_get hX he
  have hperf : ¬ Tmem.Pair.Performed L X (g, k) := fun h =>
    hnc (Tmem.One.covered_of_performed hX hto h)
  have hlen := len_of_get he
  simp only at hlen
  have hlast : k = (X.tr g).length - 1 := by
    by_contra hne
    exact hperf (hX.tmemPairBlocking.performed he (by simp only; omega))
  rw [hlast] at he hperf
  clear hlast hnc
  generalize hK : (X.tr g).length - 1 = k' at he hperf
  have hk : X.TcK (g, k') (((X.tr g).take k').countP isTcColl) := ⟨⟨_, he, rfl⟩, rfl⟩
  by_cases hall : ∀ h, h < L.threads → SameWarp L g h →
      ∃ j, X.TcK (h, j) (((X.tr g).take k').countP isTcColl)
  · rw [← hK] at he hperf hk hall
    obtain ⟨c, r, hR⟩ := Tmem.One.entry_ready hX hto
      ⟨hp.cluster.2.2, by rw [hp.cluster.1, Nat.mod_one]⟩ htc hg he hperf hk hall
    obtain ⟨Y, hY, hle, hsize, -⟩ := Step.entry_counted hX hR
      (Assumptions.wfStep.quiet hX Tmem.Pair.le_recordEntry rfl
        (Execution.noNewRead_of_tr rfl))
    exact .inl ⟨Y, hY, hle, hsize⟩
  · obtain ⟨h, hh, hsw, hnh⟩ : ∃ h, h < L.threads ∧ SameWarp L g h ∧
        ∀ j, ¬ X.TcK (h, j) (((X.tr g).take k').countP isTcColl) := by
      by_contra hcon
      push Not at hcon
      exact hall fun h hh hw => hcon h hh hw
    have hle : (X.tr h).countP isTcColl ≤ ((X.tr g).take k').countP isTcColl := by
      by_contra hlt
      obtain ⟨j, hj⟩ := tcK_of_lt (Nat.lt_of_not_le hlt)
      exact hnh j hj
    have hnx : ∀ j pc, X.get (h, j) ≠ some ⟨pc, .exit⟩ := fun j pc hj =>
      htc ⟨.tc, .inr ⟨(g, k'), (h, j), _, hsw, he, rfl, rfl, ⟨pc, hj⟩, hle⟩⟩
    have hne : X.tr g ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hph := pending_of_noExit hX hg hne hh (cluster_of_sameWarp hsw) hnx
    exact .inr ⟨X, .thread h, hmax, hph, rank_thread_lt_tmem hph.1⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.Progress

/-! # The asynchronous obligations of a maximal execution

The V5 port of `Lemmas.Kernel.Progress.{Async,AsyncCp}` and of the old `Protocol/Async.lean` for
this kernel (`async_steps`, design section 3e). An open obligation other than a thread steps:

* **`cp.async` copies and arrive-ons** (`bulk_steps_cp`, `arriveOn_steps_cp`): whole copies of
  initial, unwritten bytes (`Iface.CpSrc`, `AsyncFacts.cp`) are written by a maximal execution,
  and an arrive-on (all no-increment, `RingFacts.arriveOn`) is performed once its copies are;
* **tensor loads** from fixed sources (`AsyncFacts.tensor`);
* **MMAs** with visible operands (`OperandVisible`), apart Tensor Memory A cells and injective
  layouts, under guarded synchronization (`syncGuarded`: canonical spins, no releasing write, no
  atomic, no fence, no faulting record);
* **tensor stores** with visible sources (`storeSources`, `Progress/AsyncSrc.lean`);
* **commits** whose earlier commits notify the same ranks (`RingFacts.commit_rank`: rank 0);
* **CLC requests**: none (`RingFacts.no_clc`); **Tensor Memory**: `Progress.tmem_steps`.

`OperandVisible` (an upper protocol fact) and `WrLen` (a static fact, change request CR-7.A1) are
not yet proved (`AsyncUpper`, the premise of `async_steps`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Progress
open PTX PTX.V5 PTX.V5.Progress Iface AsyncCopy

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The facts of the asynchronous obligations** not yet proved: the MMAs' operands have
visible sources (upper protocol fact), and every thread write carries as many bytes as its
footprint (`WrLen`, change request CR-7.A1, a static fact; the tensor stores' sources follow,
`storeSources`). -/
structure AsyncUpper (L : Launch) (X : Execution) : Prop where
  operand : OperandVisible L X
  wrLen : WrLen X

/-- **Synchronization is guarded**: every successful poll is a canonical spin, no write releases,
there is no atomic and no fence, and no record faults. -/
theorem syncGuarded (ha : AsyncFacts L m X) (hff : ∀ l r, r ∈ X.objects l → r.fault = none) :
    SyncGuarded L kernel X where
  spin w pc l q acq sc h := ha.spin w pc l q true acq sc h
  noMemSync e f := ⟨noSynchronizesWith_of ha.noRelease
    (fun e pc a o n h => (ha.noRmw e pc a o n h).elim) e f, not_fenceSync_of_noFence ha.noFence e f⟩
  noFault l _ _ r _ hr' _ _ _ := hff l r (List.mem_of_getElem? hr')

/-- A safe execution has no faulting record. -/
theorem noFault_of_safe (hs : ¬ Unsafe L kernel Assumptions.all m X) :
    ∀ l r, r ∈ X.objects l → r.fault = none := by
  intro l r hr
  cases hf : r.fault with
  | none => rfl
  | some f => exact (hs (by simp [Unsafe]; exact .inr (.inr (.inr (.inr (.inr (.inl
      (.inl ⟨l, r, hr, by simp [hf]⟩)))))))).elim

/-- A maximal execution has written every `cp.async` copy. -/
theorem cp_written (hmax : Maximal L kernel Assumptions.all m X) (hcp : CpSrc m X) {i : EvId}
    {spec : AsyncCopy.Spec} (hi : X.Copy i spec) : (X.async.copies i).writeBytes.isSome := by
  obtain ⟨hc, hw, hd, hno, hsize, ha, hsrc⟩ := hcp i spec hi
  cases hn : (X.async.copies i).writeBytes with
  | none =>
    exact (hmax.not_grows (pending_cpAsync_extendsInOrder Assumptions.wfStep hmax.1 hi hc hw hd hn
      hno hsize ha hsrc)).elim
  | some bytes => rfl

/-- **An open asynchronous obligation of a maximal execution steps.** -/
theorem async_steps (hp : Pre p L m) {T : TileMap} (hc : Iface.Contract p L m T) {M : Iface.Timed L}
    (hs : SafeGoal kernel Assumptions.all L m) (hmax : Maximal L kernel Assumptions.all m X)
    (hu : AsyncUpper L X) {o : PTX.Descent.Obligation} (ho : PTX.Descent.Obl L X o)
    (hno : ∀ g, o ≠ .thread g) : V5.Progress.Steps M m X o := by
  have hX := hmax.1
  have ht := hc.facts X hX
  have ha := hc.async X hX
  have hsg := syncGuarded ha (noFault_of_safe (hs.2 X hX))
  have hdone : ∀ {i d sp acc mask}, X.MmaIssue i d sp acc mask → X.async.mmaDone i = true :=
    fun hi => Maximal.mma_all_done_visible Assumptions.wfStep hmax hsg hu.operand ha.apart
      ha.layout hi
  have hcp : ∀ e c, ¬ X.CpIssue e c := fun ⟨g, k⟩ c ⟨pc, he⟩ =>
    ht.mma.no_cp c (Frame.lt_of_get hX he) he rfl
  have hsh : ∀ e s, ¬ X.ShiftIssue e s := fun ⟨g, k⟩ s ⟨pc, he⟩ =>
    ht.mma.no_shift s (Frame.lt_of_get hX he) he rfl
  cases o with
  | thread g => exact absurd rfl (hno g)
  | bulk =>
    refine (ho fun i s hi => ?_).elim
    rw [(ha.cp i s hi).1]
    exact cp_written hmax ha.cp hi
  | arriveOn =>
    refine (ho fun ⟨g, k⟩ l noinc ⟨pc, hi⟩ => ?_).elim
    obtain ⟨rfl, -⟩ := ht.ring.arriveOn (Frame.lt_of_get hX hi) hi rfl
    cases hn : X.async.arrived (g, k) with
    | true => rfl
    | false =>
      exact (hmax.not_grows (pending_cpAsyncArrive_extendsInOrder Assumptions.wfStep hX ⟨pc, hi⟩
        hn fun j ⟨_, _, ⟨s, hs', _⟩, _⟩ => cp_written hmax ha.cp hs')).elim
  | mma =>
    refine (ho fun i hi => ?_).elim
    rcases hi with ⟨_, _, _, _, hm⟩ | ⟨c, hc'⟩ | ⟨s, hs'⟩
    · exact hdone hm
    · exact (hcp i c hc').elim
    · exact (hsh i s hs').elim
  | clc =>
    exact (ho fun ⟨g, k⟩ s tg ⟨pc, he⟩ =>
      (ht.ring.no_clc (Frame.lt_of_get hX he) he rfl).elim).elim
  | tensor =>
    exact (ho fun _ _ _ hi => Maximal.tensor_all_notified_inOrder Assumptions.wfStep hmax
      ha.tensor hi).elim
  | store =>
    obtain ⟨i, a, s, hi, hn⟩ : ∃ i a s, X.TensorStoreIssue i a s ∧
        ¬ ∃ o, X.tensorStores i = some o ∧ o.effects.fullDone = true := by
      by_contra hcon
      push Not at hcon
      exact ho fun i a s hi => hcon i a s hi
    obtain ⟨hv, hred, hsrc⟩ := storeSources hp hX ht ha (hc.mem X hX) hu.wrLen i a s hi
    exact .inl (Step.StoreDone.pending_issue_visible_inOrder Assumptions.wfStep hX ⟨a, hi⟩ hv hn
      hsrc hsg hred)
  | commit =>
    refine (ho fun i sp rank l hi htg => ?_).elim
    refine Maximal.commit_notified_inOrder Assumptions.wfStep hmax
      (fun g j j' pc pc' sp sp' rank l he _ he' _ ht' => ?_) hi htg fun x hx => ?_
    · have hg := Frame.lt_of_get hX he
      have h0 := ht.ring.commit_rank (Frame.lt_of_get hX he') he' rfl ht'
      obtain ⟨r, hr⟩ := ht.ring.commit_self hg he rfl
      have h1 := ht.ring.commit_rank hg he rfl hr
      have : rank = r := Fin.ext (by omega)
      subst this
      exact ⟨_, hr⟩
    · refine hX.tma.2.1.2 x ?_
      rcases hx.2.2.1 with ⟨_, _, _, _, hm⟩ | ⟨c, hc'⟩ | ⟨s, hs'⟩
      · exact hdone hm
      · exact (hcp x c hc').elim
      · exact (hsh x s hs').elim
  | tmem => exact tmem_steps hp hc hmax ho

end
end PTX.Kernels.TmlFa4Fwd.Proof.Progress
