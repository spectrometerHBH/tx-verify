-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Protocol.TmaUnits
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Bar
public import Lemmas.Protocol.PairTmaRing.Order
public import Lemmas.Protocol.UnitNotify
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.TcSteps
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
import Lemmas.Protocol.UnitHandoff
public import Lemmas.Hw.Tcgen05.CpIncomplete
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
public import Lemmas.Protocol.NotifyBlocker
public import Lemmas.Protocol.UnitReachBlocker
import Lemmas.Hw.MBarrier.MBarrierInitOrder
public import Lemmas.Protocol.TmaUnitsBlock
public import Lemmas.Protocol.MbarUnitTx
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Collective
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.CollWg1
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.MiscA
public import Lemmas.Protocol.KindRingOff
public import Lemmas.Protocol.UnitCounted
public import Lemmas.Protocol.ReachJoint
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Rescale
import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Export
public import Lemmas.Protocol.KindRing
import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.Export
public import Lemmas.Protocol.NamedBarLedger
public import Lemmas.Protocol.NamedBarSources
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Export.Store
public import Lemmas.Protocol.KRingFirst
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Export.Rows
public import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Out
import Lemmas.Protocol.UnitGate
import Lemmas.Hw.Tensor.BoxNone
import Lemmas.Hw.Tensor.BoxNoneInj
import Lemmas.Protocol.UnitNotifyWait
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Lemmas.Hw.Tmem.Tmem1Protocol
import Lemmas.Hw.Tmem.AllocResultDependency
import Lemmas.Hw.Tmem.AllocWordOrder
import Lemmas.Hw.Tensor.BoxInj
import Lemmas.Hw.Tcgen05.MmaObservedReads
public import Lemmas.Hw.CtaBarrier.CtaBarrierIdSourceCount
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Chain

open PTX.V5.Domain (commitsTo issuesTo_tensorIssue)

section

section

public section

/-! # What the query waits observe

Trace-level, from the rows and the two objects (`qTma_obj`, `qUtccp_obj`):

* `qTma` is used for one phase: the MMA lane's one arrival expecting 65536 bytes and its eight
  tensor loads of 8192 bytes. Its only successful poll is the MMA lane's first, at pc 1931, and it
  observes the arrival and each of the eight loads (`qTma_observes`): the phase it observes holds
  nine counted items (`TmaUnits.Obj.card_phase`), and with at most one arrival and eight loads
  there are no others.
* `qUtccp` is notified by the MMA lane's commit at pc 1982. A successful poll is a first poll with
  parity 0 of one of the three waiter kinds (1983, 2205, 2644) and observes that commit's
  notification (`qUtccp_observes`, `Notify.Obj.observes` with `Reach` vacuous: the lane commits
  to `qUtccp` once).

**Inputs owed by lane B** (counts of the MMA lane's trace; its machine runs each site once):
`(X.tr y).countP (issuesTo qTma) ≤ 8`, `arrivals qTma (X.tr y) ≤ 1` and
`(X.tr y).countP (commitsTo qUtccp) ≤ 1` for `y = mmaLane L X c`; and the inputs of `initFirst`
(`InitRows`, lane A; `Bar0Rows`, all roles). -/

/-! # The query copy's notify object `qUtccp`

From `mbar_use` and the rows only. The events that name `qUtccp` of CTA `c` are the startup's
initialization, the MMA lane's `tcgen05.commit` (pc 1982), and the first polls, with parity 0, of
its three waiter kinds: the MMA lane (1983), the TMA lane (2205) and warpgroup 2 (2644)
(`qUtccp_use`). So the object is a `Notify.Obj` of the CTA's MMA lane with offset 0
(`qUtccp_obj`): one commit notifies it, and every successful poll is a lane's first.

Input of `qUtccp_obj` beyond the rows: `MmaOne L X` (`Iface/Sync.lean`, producer B) and
the inputs of `initFirst` as for `qTma` (`Query/Obj.lean`). No cancellation request completes on it
(`no_clcGet`, the static scan of `Lib/StaticCode.lean`). -/

/-! # The query's TMA barrier `qTma` as a `TmaUnits` object

From `mbar_use` and the rows only. The events that name `qTma` of CTA `c` are the startup's
initialization and the MMA lane's eight tensor loads of 8192 bytes (pcs `qLoadPcs`), its arrival
expecting 65536 bytes (pc 1929) and its first poll with parity 0 (pc 1931) (`qTma_use`). With one
MMA lane per CTA (`MmaOne`, `Iface/Sync.lean`), all updates are the lane `mmaLane L X c`'s,
so the object is a `MbarRing.TmaUnits.Obj` with eight loads of 8192 bytes (`qTma_obj`).

The object's first record is its one initialization (`initFirst`, `Protocol/Mbar/InitFirst.lean`),
whose inputs `InitRows` and `Bar0Rows` the objects take. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The MMA pcs that name `qTma` are after the election. -/
private theorem mmaOn_of {g pc : Nat} (hw : MbarRow.MmaAt L g pc)
    (hpc : pc ∈ MbarRow.qLoadPcs ∨ pc = 1929 ∨ pc = 1931 ∨ pc = 1982 ∨ pc = 1983) :
    MmaOn L g pc := by
  refine ⟨hw, ?_⟩
  simp only [MbarRow.qLoadPcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
  omega

/-- **The uses of `qTma` of CTA `c`**: the startup's initialization, or the MMA lane of the CTA
loading 8192 bytes, arriving with 65536 expected bytes (pc 1929), or polling first with parity 0
(pc 1931). -/
theorem qTma_use (hR : MbarRows P L X) {c g k : Nat} {e : Event} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hm : MbarRow.Names e (mbarLoc L c .qTma)) :
    (∃ n, e.kind = .mbInit (mbarLoc L c .qTma) n) ∨
      MmaOn L g e.pc ∧ g / L.block = c ∧
        ((e.pc ∈ MbarRow.qLoadPcs ∧ MbarRow.Issue e (mbarLoc L c .qTma) 8192) ∨
          (e.pc = 1929 ∧ MbarRow.Arrive e (mbarLoc L c .qTma) 65536) ∨
            (e.pc = 1931 ∧ MbarRow.Wait e (mbarLoc L c .qTma) 0 ∧
              okPolls (mbarLoc L c .qTma) ((X.tr g).take k) = 0)) := by
  rcases mbar_use hR hg he hm with ⟨-, ⟨-, j, -, -, hk⟩⟩ | ⟨-, h⟩ | ⟨hw, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ |
    ⟨-, h⟩
  · exact .inl ⟨_, hk⟩
  · cases h with
    | lastStore _ hl _ | coordReady _ hl _ | qkDone _ hl _ | coordFree _ hl _ | soReady _ hl _
    | svDone _ hl _ => nomatch (fam_eq hl).2
  · cases h with
    | qLoad hpc hl hk =>
      exact .inr ⟨mmaOn_of hw (.inl hpc), (fam_eq hl).1.symm, .inl ⟨hpc, hk⟩⟩
    | qArrive hpc hl hk =>
      exact .inr ⟨mmaOn_of hw (.inr (.inl hpc)), (fam_eq hl).1.symm, .inr (.inl ⟨hpc, hk⟩)⟩
    | qWait hpc hl hk h0 =>
      exact .inr ⟨mmaOn_of hw (.inr (.inr (.inl hpc))), (fam_eq hl).1.symm,
        .inr (.inr ⟨hpc, hk, h0⟩)⟩
    | qCommit _ hl _ | qCopyWait _ hl _ _ | kvWait _ hl _ | qkCommit _ hl _ | soWait _ hl _
    | svCommit _ hl _ => nomatch (fam_eq hl).2
  · cases h with
    | qWait _ hl _ _ | lastWait _ hl _ _ | coordWait _ hl _ | freeWait _ hl _ | rawLoad _ hl _
    | rawArrive _ hl _ | coordFree _ hl _ => nomatch (fam_eq hl).2
  · cases h with
    | freeWait _ hl _ | readyArrive _ hl _ => nomatch (fam_eq hl).2
  · cases h with
    | qWait _ hl _ _ | rawWait _ hl _ | svWait _ hl _ | readyArrive _ hl _ | freeArrive _ hl _ =>
      nomatch (fam_eq hl).2

/-- **`qTma` of CTA `c` is a `TmaUnits` object of the CTA's MMA lane**: one arrival expecting
65536 bytes per use and eight tensor loads of 8192 bytes. -/
theorem qTma_obj (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (hO : MmaOne L X) {c : Nat} :
    TmaUnits.Obj X (mbarLoc L c .qTma) (mmaLane L X c) 8 8192 :=
  tmaUnits_of_uses hX hR (initFirst hp hX hFw hR hI hB c .qTma) fun he hm => by
    rcases qTma_use hR (V5.Frame.lt_of_get hX he) he hm with hk | ⟨hat, hc, ⟨-, hk⟩ | ⟨-, hk⟩ |
      ⟨-, hk, -⟩⟩
    · exact .inl hk
    · have hy := laneOn_eq hO he (notUb_of_kind (mbar_kind hX hR he hm)) hat
      rw [hc] at hy
      exact .inr (.inr ⟨hy, .inl hk⟩)
    · have hy := laneOn_eq hO he (notUb_of_kind (mbar_kind hX hR he hm)) hat
      rw [hc] at hy
      exact .inr (.inr ⟨hy, .inr hk⟩)
    · exact .inr (.inl ⟨_, hk⟩)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The waiter kinds of `qUtccp`: the lane's pc range and site. -/
@[expose]
def QWaiter (L : Launch) (g pc : Nat) : Prop :=
  (MbarRow.MmaAt L g pc ∧ pc = 1983) ∨ (MbarRow.TmaAt L g pc ∧ pc = 2205) ∨
    (MbarRow.DequantAt L g pc ∧ pc = 2644)

/-- **The uses of `qUtccp` of CTA `c`**: the startup's initialization, the MMA lane's commit, or
a first poll with parity 0 of one of the three waiter kinds; the lane is of the CTA. -/
theorem qUtccp_use (hR : MbarRows P L X) {c g k : Nat} {e : Event} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hm : MbarRow.Names e (mbarLoc L c .qUtccp)) :
    (∃ n, e.kind = .mbInit (mbarLoc L c .qUtccp) n) ∨ g / L.block = c ∧
      ((MmaOn L g e.pc ∧ e.pc = 1982 ∧ MbarRow.Commit e (mbarLoc L c .qUtccp)) ∨
        (QWaiter L g e.pc ∧ MbarRow.Wait e (mbarLoc L c .qUtccp) 0 ∧
          okPolls (mbarLoc L c .qUtccp) ((X.tr g).take k) = 0)) := by
  rcases mbar_use hR hg he hm with ⟨-, ⟨-, j, -, -, hk⟩⟩ | ⟨-, h⟩ | ⟨hw, h⟩ | ⟨hw, h⟩ | ⟨-, h⟩ |
    ⟨hw, h⟩
  · exact .inl ⟨_, hk⟩
  · cases h with
    | lastStore _ hl _ | coordReady _ hl _ | qkDone _ hl _ | coordFree _ hl _ | soReady _ hl _
    | svDone _ hl _ => nomatch (fam_eq hl).2
  · cases h with
    | qCommit hpc hl hk =>
      exact .inr ⟨(fam_eq hl).1.symm, .inl ⟨⟨hw, by omega⟩, hpc, hk⟩⟩
    | qCopyWait hpc hl hk h0 =>
      exact .inr ⟨(fam_eq hl).1.symm, .inr ⟨.inl ⟨hw, hpc⟩, hk, h0⟩⟩
    | qLoad _ hl _ | qArrive _ hl _ | qWait _ hl _ _ | kvWait _ hl _ | qkCommit _ hl _
    | soWait _ hl _ | svCommit _ hl _ => nomatch (fam_eq hl).2
  · cases h with
    | qWait hpc hl hk h0 =>
      exact .inr ⟨(fam_eq hl).1.symm, .inr ⟨.inr (.inl ⟨hw, hpc⟩), hk, h0⟩⟩
    | lastWait _ hl _ _ | coordWait _ hl _ | freeWait _ hl _ | rawLoad _ hl _
    | rawArrive _ hl _ | coordFree _ hl _ => nomatch (fam_eq hl).2
  · cases h with
    | freeWait _ hl _ | readyArrive _ hl _ => nomatch (fam_eq hl).2
  · cases h with
    | qWait hpc hl hk h0 =>
      exact .inr ⟨(fam_eq hl).1.symm, .inr ⟨.inr (.inr ⟨hw, hpc⟩), hk, h0⟩⟩
    | rawWait _ hl _ | svWait _ hl _ | readyArrive _ hl _ | freeArrive _ hl _ =>
      nomatch (fam_eq hl).2

/-- **`qUtccp` of CTA `c` is a notify object of the CTA's MMA lane**, with offset 0: its records
are its initialization, polls and the notifications of that lane's commits addressing it. -/
theorem qUtccp_obj (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (hO : MmaOne L X) {c : Nat} :
    Notify.Obj X (mbarLoc L c .qUtccp) (mmaLane L X c) (mbarLoc L c .qUtccp) 0 := by
  refine Notify.Obj.of_commits hX (initFirst hp hX hFw hR hI hB c .qUtccp) ?_ ?_ ?_ ?_
    (no_clcGet hX) ?_ ?_ ?_ (Nat.zero_le _)
  · intro h i pc tx cnt rel sc he
    rcases qUtccp_use hR (V5.Frame.lt_of_get hX he) he rfl with ⟨n, hk⟩ |
      ⟨-, ⟨-, -, s, hk, -⟩ | ⟨-, ⟨ok, hk⟩, -⟩⟩ <;> cases hk
  · intro i pc a sp he hm
    obtain ⟨h, j⟩ := i
    rcases qUtccp_use hR (V5.Frame.lt_of_get hX he) he hm with ⟨n, hk⟩ |
      ⟨-, ⟨-, -, s, hk, -⟩ | ⟨-, ⟨ok, hk⟩, -⟩⟩ <;> cases hk
  · intro i pc s he hc
    exact no_copy hX hR he hc
  · intro i pc m' noinc he _
    exact no_asyncArrive hX hR he
  · intro i pc m' he
    exact no_inval hX hR i m' ⟨pc, he⟩
  · intro i pc sp r he ht
    obtain ⟨h, j⟩ := i
    rcases qUtccp_use hR (V5.Frame.lt_of_get hX he) he ⟨r, ht⟩ with ⟨n, hk⟩ |
      ⟨hc, ⟨hat, -, s, hk, hs, -⟩ | ⟨-, ⟨ok, hk⟩, -⟩⟩
    · cases hk
    · simp only [Kind.tc.injEq, TcKind.commit.injEq] at hk
      subst hk
      have hy := laneOn_eq hO he (fun _ h => by cases h) hat
      rw [hc] at hy
      exact ⟨hy, hs⟩
    · cases hk
  · intro h k pc p acq sc he
    rcases qUtccp_use hR (V5.Frame.lt_of_get hX he) he rfl with ⟨n, hk⟩ |
      ⟨-, ⟨-, -, s, hk, -⟩ | ⟨-, ⟨ok, hk⟩, h0⟩⟩
    · cases hk
    · cases hk
    · simp only [Kind.wait.injEq] at hk
      obtain ⟨-, rfl, -⟩ := hk
      rw [h0]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing PTX.AsyncCopy

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem countP_lt_of_get {p : Event → Bool} {i : EvId} {e : Event}
    (he : X.get i = some e) (hp : p e = true) :
    ((X.tr i.1).take i.2).countP p < (X.tr i.1).countP p := by
  obtain ⟨g, j⟩ := i
  show ((X.tr g).take j).countP p < (X.tr g).countP p
  have h1 := V5.Core.countP_take_succ he hp
  have h2 : ((X.tr g).take (j + 1)).countP p ≤ (X.tr g).countP p :=
    (List.take_sublist _ _).countP_le
  omega

/-- **The counted items of `qTma` are of use 0**, when the MMA lane arrives at most once and loads
at most eight times. -/
theorem qTma_items {c : Nat}
    (o : TmaUnits.Obj X (mbarLoc L c .qTma) (mmaLane L X c) 8 8192)
    (hN : (X.tr (mmaLane L X c)).countP (issuesTo (mbarLoc L c .qTma)) ≤ 8)
    (hA : arrivals (mbarLoc L c .qTma) (X.tr (mmaLane L X c)) ≤ 1) {x : Fin 9 × Nat}
    (hx : x ∈ TmaUnits.S X (mbarLoc L c .qTma) (mmaLane L X c) 8 8192) : x.2 = 0 := by
  obtain ⟨-, h0', h1'⟩ := o.source hx
  have e1 : (TmaUnits.op X (mbarLoc L c .qTma) (mmaLane L X c) 8 x.1 x.2).1 = mmaLane L X c :=
    rfl
  by_cases hz : x.1.val = 0
  · obtain ⟨⟨pc', rel, sc', hget⟩, hcnt⟩ := h0' hz
    have hlt' := countP_lt_of_get (p := arrivesOn (mbarLoc L c .qTma)) hget
      (by simp [arrivesOn, sourceArrive])
    rw [e1] at hlt'
    simp only [arrivals] at hcnt hA
    omega
  · obtain ⟨⟨pc', al, sp, hget, hm⟩, hcnt⟩ := h1' hz
    have hlt' := countP_lt_of_get (p := issuesTo (mbarLoc L c .qTma)) hget
      (by simp [issuesTo, hm])
    rw [e1] at hlt'
    omega

/-- Every successful poll of `qTma` has parity 0 and no earlier successful poll. -/
private theorem qTma_poll (hR : MbarRows P L X) (hX : Consistent L kernel Assumptions.all m X)
    {c h k pc p : Nat} {acq : Bool} {sc : MbarScope}
    (he : X.get (h, k) = some ⟨pc, .wait (mbarLoc L c .qTma) p true acq sc⟩) :
    MmaOn L h pc ∧ h / L.block = c ∧ pc = 1931 ∧ p = 0 ∧
      okPolls (mbarLoc L c .qTma) ((X.tr h).take k) = 0 := by
  rcases qTma_use hR (V5.Frame.lt_of_get hX he) he rfl with ⟨n, hk⟩ |
    ⟨hat, hc, ⟨-, a, s, hk, -⟩ | ⟨-, hk⟩ | ⟨hpc, ⟨ok, hk⟩, h0⟩⟩
  · cases hk
  · cases hk
  · cases hk
  · simp only [Kind.wait.injEq] at hk
    obtain ⟨-, rfl, -⟩ := hk
    exact ⟨hat, hc, hpc, rfl, h0⟩

/-- **The query wait observes the query tile.** A successful poll of `qTma` of CTA `c` is the
MMA lane's at pc 1931, and it observes the lane's arrival and each of its eight tensor loads
(the load with `a` earlier loads to `qTma`). -/
theorem qTma_observes (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (hO : MmaOne L X) {c : Nat}
    (hN : (X.tr (mmaLane L X c)).countP (issuesTo (mbarLoc L c .qTma)) ≤ 8)
    (hA : arrivals (mbarLoc L c .qTma) (X.tr (mmaLane L X c)) ≤ 1)
    {h j pc p : Nat} {acq : Bool} {sc : MbarScope}
    (he : X.get (h, j) = some ⟨pc, .wait (mbarLoc L c .qTma) p true acq sc⟩) :
    h = mmaLane L X c ∧ pc = 1931 ∧
      (∃ i pc' rel sc', X.get (mmaLane L X c, i) =
          some ⟨pc', .arrive (mbarLoc L c .qTma) 65536 1 rel sc'⟩ ∧
        WaitObserves X (.thread (mmaLane L X c, i)) (h, j) (mbarLoc L c .qTma) acq sc) ∧
      ∀ a : Fin 8, ∃ i pc' al sp, X.get (mmaLane L X c, i) = some ⟨pc', .tensorIssue al sp⟩ ∧
        sp.mbar = mbarLoc L c .qTma ∧
        ((X.tr (mmaLane L X c)).take i).countP (issuesTo (mbarLoc L c .qTma)) = a.val ∧
        WaitObserves X (.async (mmaLane L X c, i) (.notify .load)) (h, j) (mbarLoc L c .qTma)
          acq sc := by
  classical
  have o := qTma_obj hp hX hFw hR hI hB hO (c := c)
  obtain ⟨hat, hc, hpc, -, h0⟩ := qTma_poll hR hX he
  have hhy : h = mmaLane L X c := by
    have := laneOn_eq hO he (fun _ h => by cases h) hat
    rw [hc] at this
    exact this
  have hAlt := MbarRing.Poll.alternates hX (o.counted.pclean hX) (δ := 0) (g := h)
    fun _ _ _ _ _ he' => by
      obtain ⟨-, -, -, rfl, h0'⟩ := qTma_poll hR hX he'
      rw [h0']
  have hlt : 0 < okPolls (mbarLoc L c .qTma) (X.tr h) := by
    rw [← h0]; exact PairTmaRing.okPolls_lt_of_get he
  have hcard :=
    o.card_phase hX (by decide) (by decide) (δ := 0) (j := 0) (by decide) hAlt le_rfl hlt
  -- the counted items are those of use 0
  let T : Finset (Fin 9 × Nat) := Finset.univ.image fun k => (k, 0)
  have hST : TmaUnits.S X (mbarLoc L c .qTma) (mmaLane L X c) 8 8192 ⊆ T := fun x hx =>
    Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, Prod.ext rfl (qTma_items o hN hA hx).symm⟩
  let F := (TmaUnits.S X (mbarLoc L c .qTma) (mmaLane L X c) 8 8192).filter fun x =>
    Counted.ph X (mbarLoc L c .qTma) (TmaUnits.it X (mbarLoc L c .qTma) (mmaLane L X c) 8) x =
      Unit.obsOf X (mbarLoc L c .qTma) h 0
  have hFT : F = T := by
    refine Finset.eq_of_subset_of_card_le ((Finset.filter_subset _ _).trans hST) ?_
    calc T.card ≤ (Finset.univ : Finset (Fin 9)).card := Finset.card_image_le
      _ = 9 := by simp
      _ ≤ F.card := hcard
  have hin : ∀ k : Fin 9, (k, 0) ∈ TmaUnits.S X (mbarLoc L c .qTma) (mmaLane L X c) 8 8192 ∧
      MBarrier.UpdateBeforeWait (X.objects (mbarLoc L c .qTma))
        (TmaUnits.it X (mbarLoc L c .qTma) (mmaLane L X c) 8 k 0) (.thread (h, j)) := by
    intro k
    have hk : (k, 0) ∈ F := hFT ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    obtain ⟨hS, hph⟩ := Finset.mem_filter.mp hk
    have hub := o.counted.ubw hX (δ := 0) (n := 0) (by decide) hAlt le_rfl hlt hS hph
    rw [show Poll.nth X (mbarLoc L c .qTma) h 0 = j by rw [← h0]; exact Poll.nth_eq he] at hub
    exact ⟨hS, hub⟩
  refine ⟨hhy, hpc, ?_, fun a => ?_⟩
  · obtain ⟨hS, hub⟩ := hin 0
    obtain ⟨-, h0', -⟩ := o.source hS
    obtain ⟨⟨pc', rel, sc', hget⟩, -⟩ := h0' rfl
    refine ⟨_, pc', rel, sc', hget, ⟨⟨pc, p, he⟩, ?_⟩⟩
    simp only [TmaUnits.it, Fin.val_zero, ↓reduceIte] at hub
    exact hub
  · obtain ⟨hS, hub⟩ := hin a.succ
    obtain ⟨-, -, h1'⟩ := o.source hS
    obtain ⟨⟨pc', al, sp, hget, hm⟩, hcnt⟩ := h1' (by simp)
    refine ⟨(TmaUnits.op X (mbarLoc L c .qTma) (mmaLane L X c) 8 a.succ 0).2, pc', al, sp, hget,
      hm, hcnt.trans (by simp), ⟨⟨pc, p, he⟩, ?_⟩⟩
    simp only [TmaUnits.it, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte] at hub
    exact hub

/-- **The reuse paths of `qUtccp` are vacuous** when its lane commits at most once: a counted
unit's commit has no earlier one. -/
theorem qUtccp_reach {c : Nat} {y : Nat}
    (N : Notify.Obj X (mbarLoc L c .qUtccp) y (mbarLoc L c .qUtccp) 0)
    (hC1 : (X.tr y).countP (commitsTo (mbarLoc L c .qUtccp)) ≤ 1) (h : Nat) :
    Notify.Reach L kernel Assumptions.all X (mbarLoc L c .qUtccp) y (mbarLoc L c .qUtccp) 0 h := by
  intro x hx jj hjj
  obtain ⟨-, pc', sp, hget, hb, -, hcnt⟩ := N.S_rec hx
  have hlt := countP_lt_of_get (p := commitsTo (mbarLoc L c .qUtccp)) hget
    (by simp [commitsTo, hb])
  dsimp only at hlt
  omega

/-- **The query copy's waits observe its commit.** A successful poll of `qUtccp` of CTA `c` is a
first poll of one of its three waiter kinds (pcs 1983, 2205, 2644) of the CTA, and it observes the
notification of the MMA lane's commit at pc 1982. -/
theorem qUtccp_observes (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (hO : MmaOne L X) {c : Nat}
    (hC1 : (X.tr (mmaLane L X c)).countP (commitsTo (mbarLoc L c .qUtccp)) ≤ 1)
    {h j pc p : Nat} {acq : Bool} {sc : MbarScope}
    (he : X.get (h, j) = some ⟨pc, .wait (mbarLoc L c .qUtccp) p true acq sc⟩) :
    QWaiter L h pc ∧ h / L.block = c ∧
      ∃ i sp rank, X.get (mmaLane L X c, i) = some ⟨1982, .tc (.commit sp)⟩ ∧
        sp.mbar = mbarLoc L c .qUtccp ∧ TcCommit.target sp rank = some (mbarLoc L c .qUtccp) ∧
        rank ∈ X.tcNotified (mmaLane L X c, i) ∧
        WaitObserves X (.async (mmaLane L X c, i) (.tcNotify rank)) (h, j)
          (mbarLoc L c .qUtccp) acq sc := by
  have N := qUtccp_obj hp hX hFw hR hI hB hO (c := c)
  rcases qUtccp_use hR (V5.Frame.lt_of_get hX he) he rfl with ⟨n, hk⟩ |
    ⟨hc, ⟨-, -, s, hk, -⟩ | ⟨hw, -, h0⟩⟩
  · cases hk
  · cases hk
  obtain ⟨i, pc', sp, rank, hget, hm, ht, -, hrank, hwo⟩ :=
    N.observes hX (qUtccp_reach N hC1 h) he (u := 0) h0
  refine ⟨hw, hc, i, sp, rank, ?_, hm, ht, hrank, hwo⟩
  rcases qUtccp_use hR (V5.Frame.lt_of_get hX hget) hget ⟨rank, ht⟩ with ⟨n, hk⟩ |
    ⟨-, ⟨-, hpc, -⟩ | ⟨-, ⟨ok, hk⟩, -⟩⟩
  · cases hk
  · simp only at hpc
    rw [hget, hpc]
  · cases hk

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # A pending query copy is no Tensor Memory source

Every MMA of the MMA lane follows the lane's poll of `qUtccp`, which observes the notification of
the commit at pc 1982, which tracks every copy before it (`qUtccp_observes`): a copy is done before
any MMA is issued (`cp_done_of_mma`). So a copy that is not done is the source of no A read (the
copy-to-A pipeline reaches an MMA of the lane), of no Tensor Memory load, and the kernel has no
shift: finishing it keeps the read rule (`cp_readOk`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing PTX.AsyncCopy MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
include hp hX hFw hR hI hB

/-- **A copy is done before every MMA of the lane**: the MMA's poll of `qUtccp` observes the
completion of the commit tracking the copy. -/
theorem cp_done_of_mma {g i j pc pc' dc : Nat} {c : TcCopy.Spec} {sp : TcMma.OperandSpec}
    {acc : Bool} {mask : List Nat} (hi : X.get (g, i) = some ⟨pc, .tc (.cp c)⟩)
    (hat : MmaAt L g pc) (hj : X.get (g, j) = some ⟨pc', .tc (.mma dc sp acc mask)⟩)
    (hat' : MmaAt L g pc') : X.async.mmaDone (g, i) = true := by
  have hq := mma_mma_qUt hp hX hFw hj hat'
  obtain ⟨jq, pcq, p, acq, sc, -, hpoll, -⟩ := UnitHandoff.exists_poll
    (m := mbarLoc L (g / L.block) .qUtccp) (h := g) (f := j) (c := 0) hq.ge
  have hlane : g = mmaLane L X (g / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) hi (fun _ h => by cases h) ⟨hat, mma_cp_on hp hX hFw hi hat⟩
  have hw4 := hat.1
  generalize hc : g / L.block = c' at *
  subst hlane
  have hC1 : (X.tr (mmaLane L X c')).countP (V5.Domain.commitsTo (mbarLoc L c' .qUtccp)) ≤ 1 := by
    have := mma_commits_le hp hX hFw hw4
    simpa only [loc, hc] using this
  obtain ⟨-, -, ic, sp', rank, hget, -, -, hrank, -⟩ :=
    qUtccp_observes hp hX hFw hR hI hB (mmaOne hp hX hFw) (c := c') hC1 hpoll
  have hlt := mma_cp_before_commit hp hX hFw hi ⟨hat.2.1, hat.2.2⟩ hget (by decide)
  exact (hX.tcCommit _ rank hrank).2 _
    ⟨rfl, hlt, .inr (.inl ⟨c, pc, hi⟩), sp', 1982, hget⟩

omit hR hI hB in
/-- **A copy is at a pc of the MMA code.** -/
theorem cp_mmaAt {g i pc : Nat} {c : TcCopy.Spec} (hcp : X.get (g, i) = some ⟨pc, .tc (.cp c)⟩) :
    MmaAt L g pc := by
  have hT := tmem_rows hp hX hFw
  have hg := V5.Frame.lt_of_get hX hcp
  rcases TmRace.tc_role hT hg hcp rfl with ⟨-, hW⟩ | ⟨h, -⟩ | ⟨_, _, _, h⟩
  · rcases hW with h | h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨-, _, _, h⟩ <;>
      cases h
  · exact h
  · cases h

/-- **Finishing a pending copy keeps the Tensor Memory read rule.** -/
theorem cp_readOk {g i pc : Nat} {c : TcCopy.Spec} (hi : X.CpIssue (g, i) c)
    (hd : X.async.mmaDone (g, i) = false) (hcp : X.get (g, i) = some ⟨pc, .tc (.cp c)⟩) :
    CpReadKept L Assumptions.all X (g, i) := by
  intro v ra rb
  have hT := tmem_rows hp hX hFw
  have hat : MmaAt L g pc := cp_mmaAt hp hX hFw hcp
  refine TcMma.ReadOk.finishCp hX.tcRead hi (fun e s ⟨pc', he⟩ =>
    V5.Cert.no_shift_of_code hX code_noShift he s rfl) (fun e addr vals shape hLoad cell =>
      no_ld_source_of_incomplete_cp hi hX.tcCommit hd hLoad cell) ?_
  intro e dst sp accum mask hMma cell hSrc
  obtain ⟨hw, -, copy, dst', sp', accum', mask', -, -, hMma', -⟩ :=
    incomplete_cp_pipelined hi hX.tcCommit hd hSrc.2.2.1
  obtain ⟨pc', he⟩ := hMma'
  obtain ⟨-, hon, -⟩ := TmRace.mma_on hX hT he
  obtain ⟨e1, e2⟩ := e
  have hsame : g = e1 :=
    TmRace.mma_same (mmaOne hp hX hFw) hcp he ⟨hat, mma_cp_on hp hX hFw hcp hat⟩ hon hw.1.2.2
  subst hsame
  have := cp_done_of_mma hp hX hFw hR hI hB hcp hat he hon.1
  rw [hd] at this
  cases this

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The query channels' progress rows

The waiting sites of the two query objects, described by their next events (`VProgress.NextEv`) and
the glued time table `timed P L` only, with no machine state:

* **`qUtccp`** (waits at 1983, 2205, 2644, blocked on the MMA lane's commit at 1982): the
  schedule `VProgress.LagN` with the commit slot `qUtccpSlot` (`qUtccp_lag`), producer
  the MMA lane while it has not committed (guarded by `MmaPast`: an event of the MMA code from the
  arrival at 1929 on; a CTA that exits early has no MMA lane), consumers the waiters at their first
  poll, counted events the lane's commits to `qUtccp`, `U = 1`, `δ = 0`. `LagN.blk` then makes
  the lagging MMA lane a blocker of every waiter (`qUtccp_blk`).
* **`qTma`** (wait at 1931, blocked on the eight tensor loads: environment steps): the lane is its
  own producer, so no time fact is needed, only its prefix at the wait (`qTma_pre`: its arrival
  and its eight loads are made, `mma_tmaPre`); `qTma_blk` in `Protocol/Query/LagTma.lean`.

The MMA lane's facts are its exports (`mma_tmaPre`, `mma_slot_wait`, `mma_slot_early`,
`mma_commitExit`); a waiter's first poll is the rows' (`qUtccp_use`, `qUtccp_first`).
**Inputs (`QueryTime`):** the TMA lane's (A) and the dequant lanes' (D) waits are at the slot. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- Lane `g` of CTA `c` waits next on `qUtccp` at one of its waiter sites. -/
@[expose]
def QWaitNext (L : Launch) (m : Mem0) (X : Execution) (c g : Nat) : Prop :=
  g < L.threads ∧ g / L.block = c ∧ ∃ pc p ok acq sc, QWaiter L g pc ∧
    VProgress.NextEv L kernel Assumptions.all m X g ⟨pc, .wait (mbarLoc L c .qUtccp) p ok acq sc⟩

/-- **The waiters' slot facts** (inputs of lanes A and D): the TMA lane at its `qUtccp` wait
(2205) and a dequant lane at its (2644) are no earlier than the commit's slot. -/
structure QueryTime (P : Params) (L : Launch) (m : Mem0) (X : Execution) : Prop where
  /-- (lane A) The TMA lane at its wait on `qUtccp` is no earlier than the slot. -/
  tmaSlot : ∀ {g c p : Nat} {ok acq : Bool} {sc : MbarScope}, MbarRow.TmaAt L g 2205 →
    VProgress.NextEv L kernel Assumptions.all m X g
      ⟨2205, .wait (mbarLoc L c .qUtccp) p ok acq sc⟩ →
    qUtccpSlot ≤ V5.Progress.threadTime (timed P L) X g
  /-- (lane D) A dequant lane at its wait on `qUtccp` is no earlier than the slot. -/
  deqSlot : ∀ {g c p : Nat} {ok acq : Bool} {sc : MbarScope}, MbarRow.DequantAt L g 2644 →
    VProgress.NextEv L kernel Assumptions.all m X g
      ⟨2644, .wait (mbarLoc L c .qUtccp) p ok acq sc⟩ →
    qUtccpSlot ≤ V5.Progress.threadTime (timed P L) X g

/-- Lane `y` has an event of the MMA code from the arrival on `qTma` (pc 1929) on that is neither
undefined behaviour nor its exit. -/
@[expose]
def MmaPast (L : Launch) (X : Execution) (y : Nat) : Prop :=
  ∃ j e0, X.get (y, j) = some e0 ∧ (∀ f, e0.kind ≠ .ub f) ∧ e0.kind ≠ .exit ∧
    MbarRow.MmaAt L y e0.pc ∧ 1929 ≤ e0.pc

/-- The producer of `qUtccp` while it lags: the MMA lane of the CTA past its arrival, before its
commit. -/
@[expose]
def QProd (L : Launch) (X : Execution) (c y : Nat) : Prop :=
  y = mmaLane L X c ∧ y / L.block = c ∧ MmaPast L X y ∧
    (X.tr y).countP (commitsTo (mbarLoc L c .qUtccp)) = 0

/-- **A waiter at its `qUtccp` wait has no successful poll of it** (the rows' first polls). -/
theorem qUtccp_first (hR : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows P L Y)
    {c g : Nat} (hg : QWaitNext L m X c g) : okPolls (mbarLoc L c .qUtccp) (X.tr g) = 0 := by
  obtain ⟨hgt, -, pc, p, ok, acq, sc, -, Y, hY, htk, he⟩ := hg
  rcases qUtccp_use (hR Y hY) hgt he rfl with ⟨n, hk⟩ | ⟨-, ⟨-, -, s, hk, -⟩ | ⟨-, -, h0⟩⟩
  · cases hk
  · cases hk
  · rwa [htk] at h0

/-- **At its wait on `qTma` the lane has made its arrival and its eight loads.** -/
theorem qTma_pre (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows P L Y)
    {y c pc p : Nat} {ok acq : Bool} {sc : MbarScope}
    (hn : VProgress.NextEv L kernel Assumptions.all m X y
      ⟨pc, .wait (mbarLoc L c .qTma) p ok acq sc⟩) :
    arrivals (mbarLoc L c .qTma) (X.tr y) = 1 ∧
      (X.tr y).countP (issuesTo (mbarLoc L c .qTma)) = 8 := by
  have hn' := hn
  obtain ⟨Y, hY, -, he⟩ := hn'
  rcases qTma_use (hR Y hY) hn.lt he rfl with ⟨n, hk⟩ | ⟨⟨⟨hw, hlo, hhi⟩, -⟩, hc, -⟩
  · cases hk
  · subst hc
    exact mma_tmaPre hp hX hFw hw hn ⟨hlo, hhi⟩

/-- **The `qUtccp` schedule**: the waiters of CTA `c` wait for the MMA lane's commit, at the
slot `qUtccpSlot`. -/
theorem qUtccp_lag (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows P L Y)
    (hnu : ¬ HasUb X) (hT : QueryTime P L m X) (c : Nat) :
    VProgress.LagN (timed P L) X (mbarLoc L c .qUtccp) 0 (QProd L X c) (QWaitNext L m X c)
      (fun _ => qUtccpSlot) 1 (commitsTo (mbarLoc L c .qUtccp)) := by
  refine ⟨fun _ _ _ => le_rfl, fun g hg => ?_, ?_, ?_, fun g hg => ?_⟩
  · obtain ⟨-, -, pc, p, ok, acq, sc, hw, hn⟩ := hg
    rcases hw with ⟨-, rfl⟩ | ⟨ht, rfl⟩ | ⟨hd, rfl⟩
    · exact (mma_slot_wait hp hFw hn).ge
    · exact hT.tmaSlot ht hn
    · exact hT.deqSlot hd hn
  · rintro y ⟨-, hc, ⟨j, e0, he0, hu0, -, ⟨hw, -, hhi⟩, hlo⟩, h0⟩ -
    subst hc
    exact mma_slot_early hp hX hFw hnu hw he0 hu0 ⟨hlo, hhi⟩ h0
  · rintro y k pc ⟨-, hc, ⟨j, e0, he0, hu0, hx0, ⟨hw, -, hhi⟩, hlo⟩, -⟩ hx
    subst hc
    have hl := Execution.exit_last hX (V5.Frame.lt_of_get hX hx) hx
    have hj : j < (X.tr y).length := (List.getElem?_eq_some_iff.mp he0).1
    have hjk : j < k := by
      rcases Nat.lt_or_ge j k with h | h
      · exact h
      · have hjk : j = k := by omega
        subst hjk
        rw [hx] at he0
        cases he0
        exact absurd rfl hx0
    exact mma_commitExit hp hX hFw hw he0 hu0 ⟨hlo, hhi⟩ hjk hx
  · rw [qUtccp_first hR hg]
    omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section

/-! # The MMA lane's own `qUtccp` wait row (pc 1983)

The MMA lane waits on `qUtccp` right after its own commit to it (pc 1982), so it is its own
producer and no time fact is needed. At the wait it has no successful poll and one commit
(`mma_qUt_wait`); it is the CTA's MMA lane (its commit is a use of the object, `qUtccp_use`,
`mmaOne`), so the object is its notify object (`qUtccp_obj`). The object has its initialization
record (the commit follows the lane's barrier-0 event, so the CTA's elected startup lane
initialized it: `use_after_bar0`, `won_inits`), hence a final state. When that state's phase is
even, `Notify.Obj.blocker` (reuse paths vacuous with one commit, `qUtccp_reach`; each commit
targets its mbarrier, `mma_commitHit`) bounds the phase by the lane's successful polls, 0, so the
one commit is not a counted unit: its notification is undelivered, an open `.commit` obligation. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The MMA lane at its wait on `qUtccp` is blocked** by its commit's undelivered
notification, when the object's records do not fault. -/
theorem qUtccp_mmaBlk (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    {g pc : Nat} {ok acq : Bool} {sc : MbarScope}
    (hff : ∀ r ∈ X.objects (MbarRow.loc L g .qUtccp), r.fault = none)
    (hw : MbarRow.warp L g = 4) (hr : 1850 ≤ pc ∧ pc < 2162)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨pc, .wait (MbarRow.loc L g .qUtccp) 0 ok acq sc⟩) :
    VProgress.WaitBlk (timed P L) X g (MbarRow.loc L g .qUtccp) 0 := by
  obtain ⟨h0, h1⟩ := mma_qUt_wait hp hX hFw hw hn hr
  simp only [MbarRow.loc] at h0 h1 hff
  -- the lane's commit, a use of the object
  obtain ⟨e, hmem, hpe⟩ := List.countP_pos_iff.mp (show 0 < (X.tr g).countP
    (commitsTo (mbarLoc L (g / L.block) .qUtccp)) by omega)
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  have he : X.get (g, k) = some e := hk
  obtain ⟨sp, hks, hsm⟩ := Notify.commit_of_commitsTo hpe
  obtain ⟨pce, kd⟩ := e
  simp only at hks
  subst hks
  obtain ⟨rank, ht⟩ := mma_commitHit hp hX he hsm
  have hg := V5.Frame.lt_of_get hX he
  have hm : MbarRow.Names ⟨pce, .tc (.commit sp)⟩ (mbarLoc L (g / L.block) .qUtccp) :=
    ⟨rank, ht⟩
  -- the lane is the CTA's MMA lane
  have hy : g = mmaLane L X (g / L.block) := by
    rcases qUtccp_use hR hg he hm with ⟨n, hk'⟩ | ⟨-, ⟨hat, -, -⟩ | ⟨-, ⟨ok', hk'⟩, -⟩⟩
    · cases hk'
    · exact laneOn_eq (mmaOne hp hX hFw) he (fun _ h => by cases h) hat
    · cases hk'
  have N := qUtccp_obj hp hX hFw hR hI hB (mmaOne hp hX hFw) (c := g / L.block)
  rw [← hy] at N
  -- the object has its initialization record, hence a final state
  have hpos := use_after_bar0 hp hX hFw he hm (fun c' h => by cases h)
  obtain ⟨g0, j, kb, mk, inst, pcb, cnt, mode, hcg, hj, hb, h0j, h0b⟩ :=
    hI.winner hg (.inl (List.getElem?_eq_some_iff.mp he).1) hpos
  obtain ⟨i, -, pci, hgi⟩ := won_inits hp hX hFw hj rfl hb h0j h0b .qUtccp
  rw [hcg] at hgi
  obtain ⟨_, r, hr0, -⟩ := init_record_of_actual_get hX hgi
  have hne : X.objects (mbarLoc L (g / L.block) .qUtccp) ≠ [] := by
    intro hnil
    rw [hnil] at hr0
    simp at hr0
  obtain ⟨st, hst⟩ := Unit.final_of_init hX N.init N.noInval hne
  refine ⟨st, hst, fun hpar => ?_⟩
  obtain ⟨hle, hb'⟩ := N.blocker hX (qUtccp_reach N (by omega) g) hff
    (fun he' hm' => mma_commitHit hp hX he' hm') hst (by rw [h0]; simpa using hpar)
    (Nat.zero_le _)
  rcases hb' with hb' | hb'
  · omega
  · exact .inl ⟨.commit, .inl rfl, hb'⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section

/-! # The `qTma` wait row

The MMA lane waits on `qTma` at pc 1931 for its own arrival and its own eight tensor loads, so
the lane is its own producer and no time fact is needed: at the wait it has made the arrival and
the eight loads (`qTma_pre`), the object is used for one phase (its one arrival record of
count 1 bounds the phase by 1), and while the phase is 0 some load has not completed
(`TmaUnits.Obj.short`): an open tensor obligation, the blocker of `V5.Progress.Blk`. The object's
records are fault-free by safety (`hff`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A lane with an arrival on `qTma` of CTA `c` is the CTA's MMA lane. -/
theorem qTma_lane (hR : MbarRows P L X) (hO : MmaOne L X) {c y : Nat} (hy : y < L.threads)
    (hA : 0 < arrivals (mbarLoc L c .qTma) (X.tr y)) : y = mmaLane L X c := by
  obtain ⟨e, hmem, hpe⟩ := List.countP_pos_iff.mp hA
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  have he : X.get (y, k) = some e := hk
  obtain ⟨pc, kind⟩ := e
  cases kind with
  | arrive l tx cnt rel sc =>
    have hl : l = mbarLoc L c .qTma := by simpa [arrivesOn, sourceArrive] using hpe
    subst hl
    rcases qTma_use hR hy he rfl with ⟨n, hk'⟩ | ⟨hat, hc, -⟩
    · cases hk'
    · have := laneOn_eq hO he (fun _ h => by cases h) hat
      rw [hc] at this
      exact this
  | _ => simp [arrivesOn, sourceArrive] at hpe

/-- A checked history holds at most one record of a given identity. -/
theorem countP_id_le_one {ι : Type} [DecidableEq ι] {log : List (MBarrier.Record ι)}
    (hch : MBarrier.CheckedLog log) (R : ι) : log.countP (fun r => decide (r.id = R)) ≤ 1 := by
  have h := List.nodup_iff_count_le_one.mp hch.1 R
  rw [List.count, List.countP_map] at h
  exact (List.countP_congr fun r _ => by simp).trans_le h

/-- **The `qTma` wait row**: a lane whose next event is a failed poll of `qTma` of CTA `c` with
parity 0 is the CTA's MMA lane, and it is blocked as `VProgress.WaitBlk` states. -/
theorem qTma_blk (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hRY : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows P L Y)
    (hI : InitRows L X) (hB : Bar0Rows L X) (hO : MmaOne L X) {c y pc : Nat} {ok : Bool}
    {sc : MbarScope}
    (hff : ∀ r ∈ X.objects (mbarLoc L c .qTma), r.fault = none)
    (hn : VProgress.NextEv L kernel Assumptions.all m X y
      ⟨pc, .wait (mbarLoc L c .qTma) 0 ok true sc⟩) :
    y = mmaLane L X c ∧ VProgress.WaitBlk (timed P L) X y (mbarLoc L c .qTma) 0 := by
  have hR := hRY X hX
  obtain ⟨hA1, hN8⟩ := qTma_pre hp hX hFw hRY hn
  have hy := qTma_lane hR hO (c := c) hn.lt (by omega)
  subst hy
  refine ⟨rfl, ?_⟩
  have o := qTma_obj hp hX hFw hR hI hB hO (c := c)
  have hitems := fun x (hx : x ∈ TmaUnits.S X _ _ 8 8192) => qTma_items o hN8.le hA1.le hx
  have hrec := Unit.arrivals_le_unitRec hX hff (mmaLane L X c)
  have hne : X.objects (mbarLoc L c .qTma) ≠ [] := by
    intro h
    rw [h, List.countP_nil] at hrec
    omega
  obtain ⟨st, hst⟩ := Unit.final_of_init hX o.init o.noInval hne
  refine ⟨st, hst, fun hpar => ?_⟩
  -- the phase is at most the arrival units, at most the one arrival record
  have hch := X.objects_checked hX (mbarLoc L c .qTma)
  have hexp := PairTmaRing.expected_of_init hX o.init o.noInval hst
  have hacc := (hch.accounted o.noInval le_rfl).2 st hst
  rw [hexp] at hacc
  simp only [MBarrier.unitsBefore, List.take_length] at hacc
  have hau := MBarrier.arrivalUnits_le_countP
    (xs := X.objects (mbarLoc L c .qTma))
    (fun r => decide (r.id = TmaUnits.it X (mbarLoc L c .qTma) (mmaLane L X c) 8 0 0))
    (fun r hr hf cnt tx ha => by
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hr
      obtain ⟨x, hx, h0, hid⟩ := TmaUnits.Obj.rec_zero o (by decide) hk hf ha
      have hx1 : x.1 = 0 := Finset.mem_singleton.mp h0
      have hx2 := hitems x hx
      refine ⟨(o.arrive hk ha).1, ?_⟩
      rw [hid, hx1, hx2]
      exact decide_eq_true rfl)
  have h1 := countP_id_le_one hch (TmaUnits.it X (mbarLoc L c .qTma) (mmaLane L X c) 8 0 0)
  by_cases htens : Descent.Obl L X .tensor
  · exact .inl ⟨.tensor, .inr (.inr (.inl rfl)), htens⟩
  · rcases TmaUnits.Obj.short hX o (by decide) hff htens hst
      (fun x hx => by rw [hitems x hx]; omega) with h | h <;> omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section

/-! # The `qUtccp` waits of the TMA and dequant lanes (pcs 2205, 2644)

A waiter's poll has parity 0 and no successful poll before it (`qUtccp_first`). The object is
the MMA lane's notify object (`qUtccp_obj`) with its final state (the waiter is past barrier 0:
`bar0_next`, `objects_ne`). At an even phase the notify blocker (`Notify.Obj.blocker`, reuse
paths `qUtccp_reach` with at most one commit, `mma_commits_le`) gives either an undelivered
commit notification (an open `.commit` obligation, as for the MMA lane's own wait,
`qUtccp_mmaBlk`) or no commit of the CTA's MMA lane. In that case the CTA's MMA producer
(`MmaProd`, `mma_producer`) has not committed either (a lane that committed to `qUtccp` is the
CTA's `mmaLane`, `qut_lane`), and the schedule `qUtccp_lagE` (`τ = qUtccpSlot`, `δ = 0`,
`U = 1`; the producer before the election: `electSlot < qUtccpSlot`; after it:
`mma_qUtEarly`, `mma_qUtExit`) makes it a blocker. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The producer of `qUtccp` of CTA `c` while it lags: the CTA's MMA producer before its
commit. -/
@[expose]
def QProdE (P : Params) (L : Launch) (X : Execution) (c y : Nat) : Prop :=
  MmaProd P L X c y ∧ (X.tr y).countP (commitsTo (mbarLoc L c .qUtccp)) = 0

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **The `qUtccp` schedule from the election on.** -/
theorem qUtccp_lagE (hR : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows P L Y)
    (hnu : ¬ HasUb X) (hT : QueryTime P L m X) (c : Nat) :
    VProgress.LagN (timed P L) X (mbarLoc L c .qUtccp) 0 (QProdE P L X c) (QWaitNext L m X c)
      (fun _ => qUtccpSlot) 1 (commitsTo (mbarLoc L c .qUtccp)) := by
  have H := qUtccp_lag hp hX hFw hR hnu hT c
  refine ⟨H.mono, H.wait, fun y hy _ => ?_, fun y k pc hy hx => ?_, H.bound⟩
  · obtain ⟨⟨hyc, -, ⟨-, ht⟩ | ⟨k, e0, he0, hu0, hon⟩⟩, h0⟩ := hy
    · have := elect_lt_q
      omega
    · exact mma_qUtEarly hp hX hFw hnu he0 hu0 hon (by simp only [MbarRow.loc, hyc]; exact h0)
  · obtain ⟨⟨hyc, -, ⟨hnx, -⟩ | ⟨k0, e0, he0, hu0, hon⟩⟩, -⟩ := hy
    · exact (hnx k pc hx).elim
    · have := mma_qUtExit hp hX hFw he0 hu0 hon hx
      simp only [MbarRow.loc, hyc] at this
      exact this

/-- **A lane that committed to `qUtccp` of CTA `c` is the CTA's MMA lane**, of warp 4. -/
theorem qut_lane (hR : MbarRows P L X) {z c : Nat}
    (hpos : 0 < (X.tr z).countP (commitsTo (mbarLoc L c .qUtccp))) :
    z = mmaLane L X c ∧ MbarRow.warp L z = 4 ∧ z / L.block = c := by
  obtain ⟨e, hmem, hpe⟩ := List.countP_pos_iff.mp hpos
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  have he : X.get (z, k) = some e := hk
  obtain ⟨sp, hks, hsm⟩ := Notify.commit_of_commitsTo hpe
  obtain ⟨pce, kd⟩ := e
  simp only at hks
  subst hks
  obtain ⟨rank, ht⟩ := mma_commitHit hp hX he hsm
  have hm : MbarRow.Names ⟨pce, .tc (.commit sp)⟩ (mbarLoc L c .qUtccp) := ⟨rank, ht⟩
  rcases qUtccp_use hR (V5.Frame.lt_of_get hX he) he hm with ⟨n, hk'⟩ |
    ⟨hzc, ⟨hat, -, -⟩ | ⟨-, ⟨ok', hk'⟩, -⟩⟩
  · cases hk'
  · refine ⟨?_, hat.1.1, hzc⟩
    rw [← hzc]
    exact laneOn_eq (mmaOne hp hX hFw) he (fun _ h => by cases h) hat
  · cases hk'

/-- **A waiter of `qUtccp` at pc 2205 or 2644 is blocked**, when the object's records do not
fault: by the MMA commit's undelivered notification, or by the MMA producer before its
commit. -/
theorem qUtccp_restBlk (hR : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows P L Y)
    (hI : InitRows L X) (hB : Bar0Rows L X) (hT : QueryTime P L m X) (hub : ¬ HasUb X)
    {g pc : Nat} {sc : MbarScope} (hw : QWaiter L g pc)
    (hff : ∀ r ∈ X.objects (MbarRow.loc L g .qUtccp), r.fault = none)
    (hrel : Step.Released L X g)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨pc, .wait (MbarRow.loc L g .qUtccp) 0 false true sc⟩) :
    VProgress.WaitBlk (timed P L) X g (MbarRow.loc L g .qUtccp) 0 := by
  simp only [MbarRow.loc] at hff hn ⊢
  have hg := hn.lt
  have hRx := hR X hX
  have hgN : QWaitNext L m X (g / L.block) g := ⟨hg, rfl, pc, 0, false, true, sc, hw, hn⟩
  have h0g := qUtccp_first hR hgN
  have hpc97 : 97 < pc := by rcases hw with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hb0 := bar0_next hp hFw hn (fun _ h => by cases h) hpc97
  have N := qUtccp_obj hp hX hFw hRx hI hB (mmaOne hp hX hFw) (c := g / L.block)
  obtain ⟨st, hst⟩ := Unit.final_of_init hX N.init N.noInval
    (objects_ne hp hX hFw hI hg (.inr ⟨rfl, hrel⟩) (k := (X.tr g).length)
      (by rwa [List.take_length]) .qUtccp)
  refine ⟨st, hst, fun hpar => ?_⟩
  have hC1 : (X.tr (mmaLane L X (g / L.block))).countP
      (commitsTo (mbarLoc L (g / L.block) .qUtccp)) ≤ 1 := by
    by_contra hlt
    obtain ⟨-, hw4, hzc⟩ := qut_lane hp hX hFw hRx (z := mmaLane L X (g / L.block))
      (c := g / L.block) (by omega)
    have := mma_commits_le hp hX hFw hw4
    simp only [MbarRow.loc, hzc] at this
    omega
  obtain ⟨hle, hb'⟩ := N.blocker hX (qUtccp_reach N hC1 g) hff
    (fun he' hm' => mma_commitHit hp hX he' hm') hst (by rw [h0g]; simpa using hpar)
    (Nat.zero_le _)
  rcases hb' with hb' | hb'
  · have hne : X.tr g ≠ [] := by
      intro h
      simp [h] at hb0
    obtain ⟨y, hyt, hyP, -⟩ := mma_producer hp hX hFw hub (c := g / L.block) (by
      have := hp.block
      have := Nat.div_mul_le_self g L.block
      omega)
    have h0y : (X.tr y).countP (commitsTo (mbarLoc L (g / L.block) .qUtccp)) = 0 := by
      by_contra hpos
      obtain ⟨hym, -⟩ := qut_lane hp hX hFw hRx (z := y) (c := g / L.block)
        (by omega)
      rw [hym] at hpos
      omega
    exact (qUtccp_lagE hp hX hFw hR hub hT (g / L.block)).blk hX hub hg hgN hne ⟨hyP, h0y⟩ hyt
      (by rw [hyP.1]) (by rw [h0y, h0g])
  · exact .inl ⟨.commit, .inl rfl, hb'⟩

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

end

end

section

section

public section

/-! # The main loop's score and PV barriers as objects

From `mbar_use` and the rows only, for slot `s` of CTA `c`:

* `qkDone s` is named by the initialization (count 1), the MMA lane's commits at pc 2105 and
  warpgroup 0's polls at pc 272 with the parity of their earlier successful polls. It is a commit
  object `MbarRing.Notify.Obj` of the CTA's `mmaLane`, polled with offset 0 (`qkDone_obj`;
  library pattern `UnitNotify`).
* `soReady s` is named by the initialization (count 128), warpgroup 0's unit arrivals at pc 1122
  and the MMA lane's polls at pc 2107 with the parity of its earlier successful polls. It is a
  `MbarRing.Unit.Obj` of the warpgroup-0 lanes, polled with offset 0 (`soReady_obj`).
* `svDone s` is named by the initialization (count 1), the MMA lane's commits at pc 2148,
  warpgroup 0's epilogue poll at pc 1184 and the dequant lanes' polls at pc 2684 with the parity
  of their earlier successful polls plus one. It is a commit object of the MMA lane whose
  selected pollers, the threads of warps 4 and up (so the dequant lanes), use offset 1
  (`svDone_obj`): the epilogue's parity is that of its QK polls, not of its `svDone` polls.

Each object takes `MmaOne` (lane B, row-proved as `mmaOne`) besides the inputs of `initFirst`.

**Observe / Lag** (not here): `qkDone` / `soReady` form the score ring of the MMA lane and
warpgroup 0 (`KRing`: full `qkDone` of one commit kind, empty `soReady` of 128 notifications; the
commit's issue precedes its notification by `Reach.commit_notify`), with inputs of lane B (the
commit of use `u` follows `u + 1` polls of `soReady`, the MMA lane's first `soReady` poll being
for use 0 of the opposite slot as the row's parities say) and W1 (the arrival of use `u` follows
`u + 1` polls of `qkDone`); `svDone`'s observes are `Notify.Obj.observes` with the reuse paths
`Reach` through `dequantReady` (see `Protocol/Dequant/Obj.lean`); their Lags need, as
`QueryTime`, the slot-waiter time facts of lanes B, W1 and D. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The uses of the score and PV barriers of slot `s` of CTA `c`.** For `qkDone s`, `soReady s`
and `svDone s`: the initialization, the MMA lane's commits and polls, warpgroup 0's arrivals and
polls, and the dequant lanes' polls, by family. -/
theorem score_use (hR : MbarRows P L X) {c g k : Nat} {e : Event} {f : MbarFam}
    (hf : ∃ s, f = .qkDone s ∨ f = .soReady s ∨ f = .svDone s)
    (hg : g < L.threads) (he : X.get (g, k) = some e) (hm : MbarRow.Names e (mbarLoc L c f)) :
    (∃ n, e.kind = .mbInit (mbarLoc L c f) n) ∨ g / L.block = c ∧
      ((MmaOn L g e.pc ∧ ((∃ s, f = .qkDone s ∨ f = .svDone s) ∧ MbarRow.Commit e (mbarLoc L c f) ∨
          (∃ s, f = .soReady s) ∧ MbarRow.Wait e (mbarLoc L c f)
            (okPolls (mbarLoc L c f) ((X.tr g).take k) % 2))) ∨
        (MbarRow.Wg0At L g e.pc ∧ ((∃ s, f = .qkDone s) ∧ MbarRow.Wait e (mbarLoc L c f)
            (okPolls (mbarLoc L c f) ((X.tr g).take k) % 2) ∨
          (∃ s, f = .soReady s) ∧ MbarRow.Arrive e (mbarLoc L c f) 0 ∨
          (∃ s, f = .svDone s) ∧ ∃ q, MbarRow.Wait e (mbarLoc L c f) q)) ∨
        (MbarRow.DequantAt L g e.pc ∧ (∃ s, f = .svDone s) ∧ MbarRow.Wait e (mbarLoc L c f)
          ((okPolls (mbarLoc L c f) ((X.tr g).take k) + 1) % 2))) := by
  obtain ⟨s, hs⟩ := hf
  rcases mbar_use hR hg he hm with ⟨-, ⟨-, j, -, -, hk⟩⟩ | ⟨hw, h⟩ | ⟨hw, h⟩ | ⟨-, h⟩ |
    ⟨-, h⟩ | ⟨hw, h⟩
  · exact .inl ⟨_, hk⟩
  · cases h with
    | lastStore _ hl _ | coordReady _ hl _ | coordFree _ hl _ =>
      rcases hs with rfl | rfl | rfl <;> nomatch (fam_eq hl).2
    | qkDone _ hl hk =>
      exact .inr ⟨(fam_eq hl).1.symm, .inr (.inl ⟨hw, .inl ⟨⟨_, (fam_eq hl).2⟩, hk⟩⟩)⟩
    | soReady _ hl hk =>
      exact .inr ⟨(fam_eq hl).1.symm, .inr (.inl ⟨hw, .inr (.inl ⟨⟨_, (fam_eq hl).2⟩, hk⟩)⟩)⟩
    | svDone _ hl hk =>
      exact .inr ⟨(fam_eq hl).1.symm,
        .inr (.inl ⟨hw, .inr (.inr ⟨⟨_, (fam_eq hl).2⟩, _, hk⟩)⟩)⟩
  · cases h with
    | qLoad _ hl _ | qArrive _ hl _ | qWait _ hl _ _ | qCommit _ hl _ | qCopyWait _ hl _ _
    | kvWait _ hl _ => rcases hs with rfl | rfl | rfl <;> nomatch (fam_eq hl).2
    | qkCommit hpc hl hk =>
      exact .inr ⟨(fam_eq hl).1.symm, .inl ⟨⟨hw, by omega⟩, .inl ⟨⟨_, .inl (fam_eq hl).2⟩, hk⟩⟩⟩
    | svCommit hpc hl hk =>
      exact .inr ⟨(fam_eq hl).1.symm, .inl ⟨⟨hw, by omega⟩, .inl ⟨⟨_, .inr (fam_eq hl).2⟩, hk⟩⟩⟩
    | soWait hpc hl hk =>
      exact .inr ⟨(fam_eq hl).1.symm, .inl ⟨⟨hw, by omega⟩, .inr ⟨⟨_, (fam_eq hl).2⟩, hk⟩⟩⟩
  · cases h with
    | qWait _ hl _ _ | lastWait _ hl _ _ | coordWait _ hl _ | freeWait _ hl _ | rawLoad _ hl _
    | rawArrive _ hl _ | coordFree _ hl _ =>
      rcases hs with rfl | rfl | rfl <;> nomatch (fam_eq hl).2
  · cases h with
    | freeWait _ hl _ | readyArrive _ hl _ =>
      rcases hs with rfl | rfl | rfl <;> nomatch (fam_eq hl).2
  · cases h with
    | qWait _ hl _ _ | rawWait _ hl _ | readyArrive _ hl _ | freeArrive _ hl _ =>
      rcases hs with rfl | rfl | rfl <;> nomatch (fam_eq hl).2
    | svWait _ hl hk =>
      exact .inr ⟨(fam_eq hl).1.symm, .inr (.inr ⟨hw, ⟨_, (fam_eq hl).2⟩, hk⟩)⟩

/-- **`qkDone s` of CTA `c` is a commit object of the CTA's MMA lane**, polled with offset 0. -/
theorem qkDone_obj (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (hO : MmaOne L X) (c : Nat) (s : Fin 2) :
    Notify.Obj X (mbarLoc L c (.qkDone s)) (mmaLane L X c) (mbarLoc L c (.qkDone s)) 0 :=
  notify_of_uses hX hR (Nat.zero_le _) (initFirst hp hX hFw hR hI hB c (.qkDone s))
    fun he hm => by
    rcases score_use hR ⟨s, .inl rfl⟩ (V5.Frame.lt_of_get hX he) he hm with hk | ⟨hc, ⟨hat,
      ⟨-, hk⟩ | ⟨⟨_, hf⟩, -⟩⟩ | ⟨-, ⟨-, hk⟩ | ⟨⟨_, hf⟩, -⟩ | ⟨⟨_, hf⟩, -⟩⟩ | ⟨-, ⟨_, hf⟩, -⟩⟩
    · exact .inl hk
    · have hy := laneOn_eq hO he (notUb_of_kind (mbar_kind hX hR he hm)) hat
      rw [hc] at hy
      exact .inr (.inr ⟨hy, hk⟩)
    · cases hf
    · exact .inr (.inl ⟨_, hk, fun _ => by omega⟩)
    all_goals cases hf

/-- **`soReady s` of CTA `c` is a unit object of warpgroup 0's 128 lanes**, polled with
offset 0. -/
theorem soReady_obj (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (c : Nat) (s : Fin 2) :
    Unit.Obj X (mbarLoc L c (.soReady s)) 128 (wg0Lane L c) 0 :=
  unit_of_uses hX hR (by decide) (wg0Lane_inj L c) (Nat.zero_le _)
    (initFirst hp hX hFw hR hI hB c (.soReady s)) fun he hm => by
    rcases score_use hR ⟨s, .inr (.inl rfl)⟩ (V5.Frame.lt_of_get hX he) he hm with hk | ⟨hc, ⟨-,
      ⟨⟨_, hf | hf⟩, -⟩ | ⟨-, hk⟩⟩ | ⟨hw, ⟨⟨_, hf⟩, -⟩ | ⟨-, hk⟩ | ⟨⟨_, hf⟩, -⟩⟩ |
      ⟨-, ⟨_, hf⟩, -⟩⟩
    · exact .inl hk
    · cases hf
    · cases hf
    · exact .inr (.inl ⟨_, hk, by omega⟩)
    · cases hf
    · obtain ⟨b, hb⟩ := wg0_lane hp hw
      rw [hc] at hb
      exact .inr (.inr ⟨⟨b, hb⟩, hk⟩)
    all_goals cases hf

/-- **`svDone s` of CTA `c` is a commit object of the CTA's MMA lane**, whose pollers of warps 4
and up (the dequant lanes) use offset 1. -/
theorem svDone_obj (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (hO : MmaOne L X) (c : Nat) (s : Fin 2) :
    Notify.Obj X (mbarLoc L c (.svDone s)) (mmaLane L X c) (mbarLoc L c (.svDone s)) 1
      (fun h => 4 ≤ MbarRow.warp L h) :=
  notify_of_uses hX hR le_rfl (initFirst hp hX hFw hR hI hB c (.svDone s))
    fun he hm => by
    rcases score_use hR ⟨s, .inr (.inr rfl)⟩ (V5.Frame.lt_of_get hX he) he hm with hk | ⟨hc, ⟨hat,
      ⟨-, hk⟩ | ⟨⟨_, hf⟩, -⟩⟩ | ⟨hw, ⟨⟨_, hf⟩, -⟩ | ⟨⟨_, hf⟩, -⟩ | ⟨-, q, hk⟩⟩ | ⟨-, -, hk⟩⟩
    · exact .inl hk
    · have hy := laneOn_eq hO he (notUb_of_kind (mbar_kind hX hR he hm)) hat
      rw [hc] at hy
      exact .inr (.inr ⟨hy, hk⟩)
    · cases hf
    · cases hf
    · cases hf
    · exact .inr (.inl ⟨q, hk, fun h4 => absurd hw.1 (by omega)⟩)
    · exact .inr (.inl ⟨_, hk, fun _ => Nat.mod_mod _ _⟩)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The score ring: its reuse paths

Slot `s` of the score ring of CTA `c` is a slot of a one-CTA ring of kinds whose producer polls
the empty barrier with offset 0 (`MbarRing.KRingOff … 0`, library pattern `KindRingOff`): full
barrier `qkDone s` (`qkDone_obj`, a commit object: the notification of the MMA lane's commit),
empty barrier `soReady s` (`soReady_obj`, one notification per warpgroup-0 lane: its unit
arrival), one producer (the CTA's MMA lane) and 128 consumers (the warpgroup-0 lanes). The MMA
lane's commit of use `u` to `qkDone s` follows `u` successful polls of `soReady s` (`mma_qkArr`),
a warpgroup-0 lane's arrival of use `u` on `soReady s` follows `u + 1` successful polls of
`qkDone s` (`wg0_soArr`). Then `soReach`: the reuse paths of `soReady s` as the MMA lane polls
it (`KRingOff.reachE`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing PTX.AsyncCopy

noncomputable section
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
include hp hX hFw hR hI hB

/-- **Slot `s` of the score ring of CTA `c`** as a ring of kinds with empty-side offset 0. -/
@[expose]
def scoreSlot (c : Nat) (s : Fin 2) : KRingOff L kernel X 1 128 1 0 :=
  have N := qkDone_obj hp hX hFw hR hI hB (mmaOne hp hX hFw) c s
  have O := soReady_obj hp hX hFw hR hI hB c s
  { F := mbarLoc L c (.qkDone s)
    E := mbarLoc L c (.soReady s)
    prod := fun _ => mmaLane L X c
    cons := wg0Lane L c
    ownF := fun _ => 0
    opF := fun _ t => (mmaLane L X c, Notify.cm X (mmaLane L X c) (mbarLoc L c (.qkDone s)) t)
    itF := fun _ t => Notify.it X (mbarLoc L c (.qkDone s)) (mmaLane L X c)
      (mbarLoc L c (.qkDone s)) t
    cm := Unit.it X (mbarLoc L c (.soReady s)) (wg0Lane L c)
    note := Unit.itRef X (mbarLoc L c (.soReady s)) (wg0Lane L c)
    SF := Notify.S X (mbarLoc L c (.qkDone s)) (mmaLane L X c) (mbarLoc L c (.qkDone s))
    SE := Unit.S X (mbarLoc L c (.soReady s)) (wg0Lane L c)
    dE_le := Nat.zero_le _
    cover := fun _ => ⟨0, Subsingleton.elim _ _⟩
    cF :=
      { record := fun x hx => by
          obtain ⟨⟨k, r, hk, hid, hf, ha⟩, -⟩ := N.S_rec hx
          exact ⟨k, r, hk, hid, hf, by rw [ha]; trivial⟩
        init := ⟨1, N.init⟩
        noInval := N.noInval }
    cE := O.counted
    spins := fun _ _ _ _ _ _ he => poll_canonical hX he
    parF := fun _ _ _ _ _ _ he => N.parity he
    parE := fun _ _ _ _ _ _ he => O.parity he
    fullF := fun _ _ hj => N.card_phase hX (Nat.zero_le _) hj
    fullE := fun _ _ hn hj => O.card_phase hX hn hj
    polF := fun x hx => by
      obtain ⟨-, pc, sp, hget, hb, -, hcnt⟩ := N.S_rec hx
      refine ⟨_, rfl, len_of_get hget, ?_⟩
      have h1 := mma_qkArr hp hX hFw (mma_commit_warp hp hX hFw hget) hget hb
      rw [hcnt] at h1
      omega
    polE := fun _ hy => O.pol (fun {a} _ _ _ h => wg0_soArr hp hX hFw a.isLt h) hy
    issueF := fun x hx => by
      obtain ⟨⟨k, r, hk, hid, -, -⟩, pc, sp, hget, -⟩ := N.S_rec hx
      obtain ⟨-, -, -, -, hr⟩ := Reach.notify_rec hX (List.mem_of_getElem? hk) hid
      exact .single (Reach.commit_notify hget hr)
    issueE := fun _ _ => .refl }

/-- **The reuse paths of `soReady s`** as the MMA lane polls it: a warpgroup-0 lane's arrival of
use `t` follows the MMA lane's successful polls for the uses before `t`. -/
theorem soReach (c : Nat) (s : Fin 2) :
    Unit.Reach L kernel Assumptions.all X (mbarLoc L c (.soReady s)) 128 (wg0Lane L c) 0
      (mmaLane L X c) :=
  fun _ hx _ hj => (scoreSlot hp hX hFw hR hI hB c s).reachE hX hx 0 (Nat.zero_le _) hj

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The softmax output's progress row (`so_ready`, wait at 2107)

The MMA lane waits at pc 2107 on `soReady j` of its CTA with the parity of its successful polls.
Block `r` of slot `j = r % 2` is filled by the 128 warpgroup-0 lanes' arrivals at `soArr r` and
awaited by the MMA lane at `soWait r = soArr r + 10`. The schedule (`soReady_lag`,
`VProgress.LagN`): `τ u = soArr (2 u + j) + 2`, `δ = 0` (a warpgroup-0 lane short of a use is
one past the arrival's slot, `wg0_soEarly`: its last state may be the arrival site itself),
producers the warpgroup-0 lanes short of the CTA's uses of the slot (`wg0_soEarly`,
`wg0_soExit`), consumers the lanes whose next event is the wait (`mma_soWait`), `U` the CTA's uses
of the slot.

**The reuse paths** (`soReach`, `Protocol/Score/Observe.lean`): the arrival of use `t` of a
warpgroup-0 lane on `soReady s` follows the MMA lane's successful polls of `soReady s` for the uses
before `t`, from the score ring (full `qkDone s`, commits of the MMA lane; empty `soReady s`,
arrivals of warpgroup 0) as a `KRingOff` with empty-side offset 0. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The producers of `soReady j` of CTA `c` while they lag: its warpgroup-0 lanes short of the
uses of the slot. -/
@[expose]
def SoProd (P : Params) (L : Launch) (X : Execution) (c : Nat) (j : Fin 2) (y : Nat) : Prop :=
  (∃ b, y = wg0Lane L c b) ∧
    arrivals (mbarLoc L c (.soReady j)) (X.tr y) < ringUses 2 j.val (blocksOf P L c)

/-- Lane `g`'s next event is the wait at 2107 on `soReady j` of CTA `c`. -/
@[expose]
def SoCons (L : Launch) (m : Mem0) (X : Execution) (c : Nat) (j : Fin 2) (g : Nat) : Prop :=
  ∃ p ok acq sc, VProgress.NextEv L kernel Assumptions.all m X g
    ⟨2107, .wait (mbarLoc L c (.soReady j)) p ok acq sc⟩

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **The `soReady` schedule** of slot `j` of CTA `c`. -/
theorem soReady_lag (hub : ¬ HasUb X) (c : Nat) (j : Fin 2) :
    VProgress.LagN (timed P L) X (mbarLoc L c (.soReady j)) 0 (SoProd P L X c j) (SoCons L m X c j)
      (fun u => soArr (2 * u + j.val) + 2) (ringUses 2 j.val (blocksOf P L c))
      (arrivesOn (mbarLoc L c (.soReady j))) := by
  refine ⟨fun a b h => ?_, fun g hg => ?_, fun y hy hyt => ?_, fun y k pc hy hx => ?_,
    fun g hg => ?_⟩
  · simp only [soArr, frame, stride, loopBase, wg0Off, w0ArrS]
    omega
  · obtain ⟨p, ok, acq, sc, hn⟩ := hg
    obtain ⟨-, -, hw⟩ := mma_soWait hp hX hFw hn
    simp only [soArr, soWait, frame, stride, loopBase, wg0Off, w0ArrS, mmaOff, mmaSo] at hw ⊢
    omega
  · obtain ⟨⟨b, rfl⟩, hlt⟩ := hy
    obtain ⟨hw, hc⟩ := wg0Lane_at hp c b
    have := wg0_soEarly hp hX hFw hub hw hyt j (by rw [MbarRow.loc, hc]; exact hlt)
    rw [MbarRow.loc, hc] at this
    simp only [arrivals, Nat.add_zero] at this ⊢
    omega
  · obtain ⟨⟨b, rfl⟩, -⟩ := hy
    obtain ⟨hw, hc⟩ := wg0Lane_at hp c b
    have h := wg0_soExit hp hX hFw hw j hx (startup_exit hp hX hFw hx)
    rw [MbarRow.loc, hc] at h
    exact h
  · obtain ⟨p, ok, acq, sc, hn⟩ := hg
    exact (mma_soWait hp hX hFw hn).2.1

/-- **The MMA lane's wait on `soReady s` is blocked** by a lagging warpgroup-0 lane, when the
object's records do not fault. -/
theorem soReady_blk (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (hub : ¬ HasUb X) {g q : Nat} {s : Fin 2} {sc : MbarScope}
    (hff : ∀ r ∈ X.objects (MbarRow.loc L g (.soReady s)), r.fault = none)
    (hq : q = okPolls (MbarRow.loc L g (.soReady s)) (X.tr g) % 2)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨2107, .wait (MbarRow.loc L g (.soReady s)) q false true sc⟩) :
    VProgress.WaitBlk (timed P L) X g (MbarRow.loc L g (.soReady s)) q := by
  simp only [MbarRow.loc] at hff hq hn ⊢
  obtain ⟨⟨k, e, he, hu, hon, hb0⟩, -, -⟩ := mma_soWait hp hX hFw hn
  have hg := hn.lt
  have hy : g = mmaLane L X (g / L.block) := laneOn_eq (mmaOne hp hX hFw) he hu hon
  have O := soReady_obj hp hX hFw hR hI hB (g / L.block) s
  obtain ⟨st, hst⟩ := Unit.final_of_init hX O.init O.noInval
    (objects_ne hp hX hFw hI hg (.inl (List.getElem?_eq_some_iff.mp he).1) hb0 (.soReady s))
  refine ⟨st, hst, fun hpar => ?_⟩
  rw [hq, Nat.mod_mod] at hpar
  have hpar' : st.phase % 2 = (okPolls (mbarLoc L (g / L.block) (.soReady s))
      (X.tr (mmaLane L X (g / L.block))) + 0) % 2 := by
    rw [← hy]
    exact hpar
  obtain ⟨hph, b, hb⟩ := O.reach_short hX (soReach hp hX hFw hR hI hB (g / L.block) s) hff hst
    (Nat.zero_le _) hpar'
  rw [← hy] at hph
  obtain ⟨-, hc⟩ := wg0Lane_at hp (g / L.block) b
  have hyl : wg0Lane L (g / L.block) b < L.threads := by
    have := b.isLt
    have h := NamedBar.cta_thread_lt (NamedBar.cta_lt hg) (g := b.val)
      (by rw [hp.block]; omega)
    simp only [wg0Lane]
    omega
  have hne : X.tr g ≠ [] := by
    intro h
    simp [Execution.get, h] at he
  have hlt := (mma_soWait hp hX hFw hn).2.1
  change _ < ringUses 2 s.val (blocksOf P L (g / L.block)) at hlt
  exact (soReady_lag hp hX hFw hub (g / L.block) s).blk hX hub hg ⟨_, _, _, _, hn⟩ hne
    ⟨⟨b, rfl⟩, by simp only [arrivals] at hb ⊢; omega⟩ hyl (by rw [hc])
    (by simp only [arrivals] at hb; omega)

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

section

public section

/-! # What the index ring's waits observe

Slot `s` of the index ring of CTA `c` is a slot of a one-CTA ring of kinds (`MbarRing.KRing`,
library pattern `KindRing`): full barrier `coordReady s` (`coordReady_obj`, 32 kinds: the index
lanes' unit arrivals), empty barrier `coordFree s` (`coordFree_obj`, one notification per
consumer: its unit arrival), 32 producers (the index lanes) and 129 consumers (warpgroup 0's 128
lanes and the TMA thread, `coordCons`). Then, from the acyclicity of the dependency order alone:

* `coordReady_observes`: a consumer's successful poll of `coordReady s` with `u` earlier ones
  observes every index lane's arrival of use `u` on it;
* `coordFree_observes`: an index lane's successful poll of `coordFree s` with `u + 1` earlier ones
  observes every consumer's arrival of use `u` on it.

The instance needs no case split on role state (risk 3): the consumers are fixed threads
(`coordCons`), and the TMA lane enters only through `TmaOne` and the counts below.

**Inputs** (`CoordInputs`, trace counts of the lanes' own events; block `t` uses slot `t % 4`, the
index lanes wait for its free slot before they arrive on its ready barrier, the consumers wait
for the ready barrier before they free it): an index lane's arrival on `coordReady s` follows more
successful polls of `coordFree s` than its earlier arrivals on `coordReady s` (`idxArr`), and a
consumer's arrival on `coordFree s` more successful polls of `coordReady s` than its earlier
arrivals on `coordFree s` (`wg0Arr`, `tmaArr`); and one TMA lane per CTA (`tmaOne`).

**Lag** (not here): the blocked waits at 264, 2234, 2446 and 2534 need, as `QueryTime`, each
lane's slot-waiter fact (a lane waiting on a slot has made its arrivals of the earlier uses of the
slot) and the fault-freedom of both objects (`Unit.Gate`, from `KRing.reachF` / `reachE`). -/

/-! # The index ring's barriers as objects

From `mbar_use` and the rows only. Slot `s` of the four-slot index ring of CTA `c` has two
barriers:

* `coordReady s` is named by the startup's initialization (count 32), the 32 index lanes' unit
  arrivals (pcs 2476, 2565; `idxLane L c a`, warp 7), and the polls of its consumers with the
  parity of their earlier successful polls: the 128 lanes of warpgroup 0 (pc 264) and the TMA
  lane (pc 2234) (`coordReady_use`). It is a `MbarRing.Unit.Obj` of the index lanes, polled with
  offset 0 (`coordReady_obj`; library pattern `UnitObject`).
* `coordFree s` is named by the initialization (count 129), the unit arrivals of the 129
  consumers (warpgroup 0 at pc 571, the TMA lane at pc 2308), and the index lanes' polls (pcs
  2446, 2534) with the parity of their earlier successful polls plus one (`coordFree_use`). It is
  a unit object of the consumers `coordCons L X c b` (`b < 128`: thread `b` of warpgroup 0;
  `b = 128`: `tmaThread`), polled with offset 1 (`coordFree_obj`).

The ring needs no case split on role state: the 129th producer is `tmaThread`, a warp-5 thread
of the CTA whether or not the CTA has a TMA lane, so the producers are distinct threads
(`coordCons_inj`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- Index lane `a` of CTA `c` (warp 7). -/
@[expose]
def idxLane (L : Launch) (c : Nat) (a : Fin 32) : Nat := c * L.block + 224 + a.val

/-- Consumer `b` of the index ring of CTA `c`: lane `b` of warpgroup 0, or the TMA thread. -/
@[expose]
def coordCons (L : Launch) (X : Execution) (c : Nat) (b : Fin 129) : Nat :=
  if b.val < 128 then c * L.block + b.val else tmaThread L X c

theorem idxLane_inj (L : Launch) (c : Nat) : Function.Injective (idxLane L c) := by
  intro a b h
  simp only [idxLane] at h
  exact Fin.ext (by omega)

theorem coordCons_inj (hp : Pre P L m) (c : Nat) : Function.Injective (coordCons L X c) := by
  intro a b h
  have ht := tmaThread_mod (X := X) hp c
  simp only [coordCons, hp.block] at h
  refine Fin.ext ?_
  split at h <;> split at h <;> omega

/-- **A warp-7 lane is an index lane of its CTA.** -/
theorem idx_lane (hp : Pre P L m) {g pc : Nat} (hw : MbarRow.IndexAt L g pc) :
    ∃ a, g = idxLane L (g / L.block) a := by
  obtain ⟨h7, -, -⟩ := hw
  simp only [MbarRow.warp, tidOf_x_eq hp] at h7
  refine ⟨⟨g % 384 - 224, by omega⟩, ?_⟩
  simp only [idxLane, hp.block]
  omega

/-- The consumer lanes of the index ring: warpgroup 0, or the TMA row's lane. -/
@[expose]
def CoordConsAt (L : Launch) (X : Execution) (g k : Nat) (e : Event) (l : Loc) : Prop :=
  MbarRow.Wg0At L g e.pc ∨ MbarRow.TmaAt L g e.pc ∧ MbarRow.TmaUse L X g k e l

/-- **A consumer lane is a consumer of its CTA's index ring.** -/
theorem coord_cons (hp : Pre P L m) (hO : TmaOne L X) {g k : Nat} {e : Event} {l : Loc}
    (he : X.get (g, k) = some e) (hn : ∀ f, e.kind ≠ .ub f) (hw : CoordConsAt L X g k e l) :
    ∃ b, g = coordCons L X (g / L.block) b := by
  rcases hw with ⟨h4, -, -⟩ | ⟨hw, hu⟩
  · simp only [MbarRow.warp, tidOf_x_eq hp] at h4
    refine ⟨⟨g % 384, by omega⟩, ?_⟩
    simp only [coordCons, hp.block, show g % 384 < 128 from by omega, ↓reduceIte]
    omega
  · refine ⟨⟨128, by omega⟩, ?_⟩
    simp only [coordCons, show ¬ (128 < 128) from by omega, ↓reduceIte]
    exact tma_thread_eq hO he hn hw hu

/-- **The uses of `coordReady s` of CTA `c`**: the initialization, a consumer's poll with the
parity of its earlier successful polls, or an index lane's unit arrival. -/
theorem coordReady_use (hR : MbarRows P L X) {c g k : Nat} {s : Fin 4} {e : Event}
    (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hm : MbarRow.Names e (mbarLoc L c (.coordReady s))) :
    (∃ n, e.kind = .mbInit (mbarLoc L c (.coordReady s)) n) ∨
      ((∃ q, MbarRow.Wait e (mbarLoc L c (.coordReady s)) q ∧
          q % 2 = (okPolls (mbarLoc L c (.coordReady s)) ((X.tr g).take k) + 0) % 2) ∧
        g / L.block = c ∧ CoordConsAt L X g k e (mbarLoc L c (.coordReady s))) ∨
      MbarRow.IndexAt L g e.pc ∧ g / L.block = c ∧
        MbarRow.Arrive e (mbarLoc L c (.coordReady s)) 0 := by
  rcases mbar_use hR hg he hm with ⟨-, ⟨-, j, -, -, hk⟩⟩ | ⟨hw, h⟩ | ⟨-, h⟩ | ⟨hw, h⟩ |
    ⟨hw, h⟩ | ⟨-, h⟩
  · exact .inl ⟨_, hk⟩
  · cases h with
    | lastStore _ hl _ | qkDone _ hl _ | coordFree _ hl _ | soReady _ hl _ | svDone _ hl _ =>
      nomatch (fam_eq hl).2
    | coordReady _ hl hk =>
      exact .inr (.inl ⟨⟨_, hk, by omega⟩, (fam_eq hl).1.symm, .inl hw⟩)
  · cases h with
    | qLoad _ hl _ | qArrive _ hl _ | qWait _ hl _ _ | qCommit _ hl _ | qCopyWait _ hl _ _
    | kvWait _ hl _ | qkCommit _ hl _ | soWait _ hl _ | svCommit _ hl _ => nomatch (fam_eq hl).2
  · cases h with
    | qWait _ hl _ _ | lastWait _ hl _ _ | freeWait _ hl _ | rawLoad _ hl _ | rawArrive _ hl _
    | coordFree _ hl _ => nomatch (fam_eq hl).2
    | coordWait hpc hl hk =>
      exact .inr (.inl ⟨⟨_, hk, by omega⟩, (fam_eq hl).1.symm,
        .inr ⟨hw, .coordWait hpc hl hk⟩⟩)
  · cases h with
    | freeWait _ hl _ => nomatch (fam_eq hl).2
    | readyArrive _ hl hk => exact .inr (.inr ⟨hw, (fam_eq hl).1.symm, hk⟩)
  · cases h with
    | qWait _ hl _ _ | rawWait _ hl _ | svWait _ hl _ | readyArrive _ hl _ | freeArrive _ hl _ =>
      nomatch (fam_eq hl).2

/-- **The uses of `coordFree s` of CTA `c`**: the initialization, an index lane's poll with the
parity of its earlier successful polls plus one, or a consumer's unit arrival. -/
theorem coordFree_use (hR : MbarRows P L X) {c g k : Nat} {s : Fin 4} {e : Event}
    (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hm : MbarRow.Names e (mbarLoc L c (.coordFree s))) :
    (∃ n, e.kind = .mbInit (mbarLoc L c (.coordFree s)) n) ∨
      ((∃ q, MbarRow.Wait e (mbarLoc L c (.coordFree s)) q ∧
          q % 2 = (okPolls (mbarLoc L c (.coordFree s)) ((X.tr g).take k) + 1) % 2) ∧
        g / L.block = c ∧ MbarRow.IndexAt L g e.pc) ∨
      CoordConsAt L X g k e (mbarLoc L c (.coordFree s)) ∧ g / L.block = c ∧
        MbarRow.Arrive e (mbarLoc L c (.coordFree s)) 0 := by
  rcases mbar_use hR hg he hm with ⟨-, ⟨-, j, -, -, hk⟩⟩ | ⟨hw, h⟩ | ⟨-, h⟩ | ⟨hw, h⟩ |
    ⟨hw, h⟩ | ⟨-, h⟩
  · exact .inl ⟨_, hk⟩
  · cases h with
    | lastStore _ hl _ | qkDone _ hl _ | coordReady _ hl _ | soReady _ hl _ | svDone _ hl _ =>
      nomatch (fam_eq hl).2
    | coordFree _ hl hk => exact .inr (.inr ⟨.inl hw, (fam_eq hl).1.symm, hk⟩)
  · cases h with
    | qLoad _ hl _ | qArrive _ hl _ | qWait _ hl _ _ | qCommit _ hl _ | qCopyWait _ hl _ _
    | kvWait _ hl _ | qkCommit _ hl _ | soWait _ hl _ | svCommit _ hl _ => nomatch (fam_eq hl).2
  · cases h with
    | qWait _ hl _ _ | lastWait _ hl _ _ | freeWait _ hl _ | rawLoad _ hl _ | rawArrive _ hl _
    | coordWait _ hl _ => nomatch (fam_eq hl).2
    | coordFree hpc hl hk =>
      exact .inr (.inr ⟨.inr ⟨hw, .coordFree hpc hl hk⟩, (fam_eq hl).1.symm, hk⟩)
  · cases h with
    | readyArrive _ hl _ => nomatch (fam_eq hl).2
    | freeWait _ hl hk => exact .inr (.inl ⟨⟨_, hk, Nat.mod_mod _ _⟩, (fam_eq hl).1.symm, hw⟩)
  · cases h with
    | qWait _ hl _ _ | rawWait _ hl _ | svWait _ hl _ | readyArrive _ hl _ | freeArrive _ hl _ =>
      nomatch (fam_eq hl).2

/-- **`coordReady s` of CTA `c` is a unit object of the CTA's 32 index lanes**, polled with
offset 0. -/
theorem coordReady_obj (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (c : Nat) (s : Fin 4) :
    Unit.Obj X (mbarLoc L c (.coordReady s)) 32 (idxLane L c) 0 :=
  unit_of_uses hX hR (by decide) (idxLane_inj L c) (Nat.zero_le _)
    (initFirst hp hX hFw hR hI hB c (.coordReady s)) fun he hm => by
    rcases coordReady_use hR (V5.Frame.lt_of_get hX he) he hm with hk | ⟨hk, -, -⟩ | ⟨hw, hc, hk⟩
    · exact .inl hk
    · exact .inr (.inl hk)
    · obtain ⟨a, ha⟩ := idx_lane hp hw
      rw [hc] at ha
      exact .inr (.inr ⟨⟨a, ha⟩, hk⟩)

/-- **`coordFree s` of CTA `c` is a unit object of the CTA's 129 consumers**, polled with
offset 1. -/
theorem coordFree_obj (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (hO : TmaOne L X) (c : Nat) (s : Fin 4) :
    Unit.Obj X (mbarLoc L c (.coordFree s)) 129 (coordCons L X c) 1 :=
  unit_of_uses hX hR (by decide) (coordCons_inj hp c) le_rfl
    (initFirst hp hX hFw hR hI hB c (.coordFree s)) fun he hm => by
    rcases coordFree_use hR (V5.Frame.lt_of_get hX he) he hm with hk | ⟨hk, -, -⟩ | ⟨hw, hc, hk⟩
    · exact .inl hk
    · exact .inr (.inl hk)
    · obtain ⟨b, hb⟩ := coord_cons hp hO he (notUb_of_kind (mbar_kind hX hR he hm)) hw
      rw [hc] at hb
      exact .inr (.inr ⟨⟨b, hb⟩, hk⟩)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing PTX.AsyncCopy

noncomputable section
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The inputs of the index ring.** -/
structure CoordInputs (L : Launch) (X : Execution) : Prop where
  /-- One TMA lane per CTA (lane A, `Iface/Sync.lean`). -/
  tmaOne : TmaOne L X
  /-- An index lane's arrival on `coordReady s` follows more successful polls of `coordFree s`
  than its earlier arrivals on `coordReady s` (lane A). -/
  idxArr : ∀ {c i pc : Nat} {s : Fin 4} {a : Fin 32} {sc : MbarScope},
    X.get (idxLane L c a, i) = some ⟨pc, .arrive (mbarLoc L c (.coordReady s)) 0 1 true sc⟩ →
    arrivals (mbarLoc L c (.coordReady s)) ((X.tr (idxLane L c a)).take i) <
      okPolls (mbarLoc L c (.coordFree s)) ((X.tr (idxLane L c a)).take i)
  /-- A warpgroup-0 lane's arrival on `coordFree s` follows more successful polls of
  `coordReady s` than its earlier arrivals on `coordFree s` (lane W1). -/
  wg0Arr : ∀ {c i pc b : Nat} {s : Fin 4} {sc : MbarScope}, b < 128 →
    X.get (c * L.block + b, i) = some ⟨pc, .arrive (mbarLoc L c (.coordFree s)) 0 1 true sc⟩ →
    arrivals (mbarLoc L c (.coordFree s)) ((X.tr (c * L.block + b)).take i) <
      okPolls (mbarLoc L c (.coordReady s)) ((X.tr (c * L.block + b)).take i)
  /-- The TMA thread's arrival on `coordFree s` follows more successful polls of `coordReady s`
  than its earlier arrivals on `coordFree s` (lane A). -/
  tmaArr : ∀ {c i pc : Nat} {s : Fin 4} {sc : MbarScope},
    X.get (tmaThread L X c, i) = some ⟨pc, .arrive (mbarLoc L c (.coordFree s)) 0 1 true sc⟩ →
    arrivals (mbarLoc L c (.coordFree s)) ((X.tr (tmaThread L X c)).take i) <
      okPolls (mbarLoc L c (.coordReady s)) ((X.tr (tmaThread L X c)).take i)

/-- The consumers' arrivals, by consumer. -/
theorem CoordInputs.consArr (hN : CoordInputs L X) {c i pc : Nat} {s : Fin 4} {b : Fin 129}
    {sc : MbarScope}
    (he : X.get (coordCons L X c b, i) =
      some ⟨pc, .arrive (mbarLoc L c (.coordFree s)) 0 1 true sc⟩) :
    arrivals (mbarLoc L c (.coordFree s)) ((X.tr (coordCons L X c b)).take i) <
      okPolls (mbarLoc L c (.coordReady s)) ((X.tr (coordCons L X c b)).take i) := by
  by_cases hb : b.val < 128
  · simp only [coordCons, hb, ↓reduceIte] at he ⊢
    exact hN.wg0Arr hb he
  · simp only [coordCons, hb, ↓reduceIte] at he ⊢
    exact hN.tmaArr he

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : CoordInputs L X)
include hp hX hFw hR hI hB hN

/-- **Slot `s` of the index ring of CTA `c`** as a ring of kinds. -/
@[expose]
def coordSlot (c : Nat) (s : Fin 4) : KRing L kernel X 32 129 32 :=
  have O := coordReady_obj hp hX hFw hR hI hB c s
  have N := coordFree_obj hp hX hFw hR hI hB hN.tmaOne c s
  { F := mbarLoc L c (.coordReady s)
    E := mbarLoc L c (.coordFree s)
    prod := idxLane L c
    cons := coordCons L X c
    ownF := id
    opF := Unit.it X (mbarLoc L c (.coordReady s)) (idxLane L c)
    itF := Unit.itRef X (mbarLoc L c (.coordReady s)) (idxLane L c)
    cm := Unit.it X (mbarLoc L c (.coordFree s)) (coordCons L X c)
    note := Unit.itRef X (mbarLoc L c (.coordFree s)) (coordCons L X c)
    SF := Unit.S X (mbarLoc L c (.coordReady s)) (idxLane L c)
    SE := Unit.S X (mbarLoc L c (.coordFree s)) (coordCons L X c)
    cover := fun a => ⟨a, rfl⟩
    cF := O.counted
    cE := N.counted
    spins := fun _ _ _ _ _ _ he => poll_canonical hX he
    parF := fun _ _ _ _ _ _ he => O.parity he
    parE := fun _ _ _ _ _ _ he => N.parity he
    fullF := fun _ _ hj => O.card_phase hX (Nat.zero_le _) hj
    fullE := fun _ _ hn hj => N.card_phase hX hn hj
    polF := fun _ hx => O.pol (fun h => hN.idxArr h) hx
    polE := fun _ hy => N.pol (fun h => hN.consArr h) hy
    issueF := fun _ _ => .refl
    issueE := fun _ _ => .refl }

/-- **The coordinate waits observe the indices.** A successful poll of `coordReady s` of CTA `c`
with `u` earlier ones is a consumer's, and it observes every index lane's arrival of use `u`. -/
theorem coordReady_observes {c : Nat} {s : Fin 4} {h j pc p : Nat} {acq : Bool}
    {sc : MbarScope}
    (he : X.get (h, j) = some ⟨pc, .wait (mbarLoc L c (.coordReady s)) p true acq sc⟩) :
    (∃ b, h = coordCons L X c b) ∧ ∀ a : Fin 32, ∃ i pc' sc', X.get (idxLane L c a, i) =
        some ⟨pc', .arrive (mbarLoc L c (.coordReady s)) 0 1 true sc'⟩ ∧
      arrivals (mbarLoc L c (.coordReady s)) ((X.tr (idxLane L c a)).take i) =
        okPolls (mbarLoc L c (.coordReady s)) ((X.tr h).take j) ∧
      WaitObserves X (.thread (idxLane L c a, i)) (h, j) (mbarLoc L c (.coordReady s)) acq sc := by
  have hb : ∃ b, h = coordCons L X c b := by
    rcases coordReady_use hR (V5.Frame.lt_of_get hX he) he rfl with ⟨n, hk⟩ | ⟨-, hc, hw⟩ |
      ⟨-, -, hk⟩
    · cases hk
    · obtain ⟨b, hb⟩ := coord_cons hp hN.tmaOne he (notUb_of_kind (mbar_kind hX hR he rfl)) hw
      exact ⟨b, hc ▸ hb⟩
    · cases hk
  obtain ⟨b, rfl⟩ := hb
  refine ⟨⟨b, rfl⟩, fun a => ?_⟩
  have O := coordReady_obj hp hX hFw hR hI hB c s
  obtain ⟨hS, hub⟩ := (coordSlot hp hX hFw hR hI hB hN c s).full_observes hX (b := b)
    (PairTmaRing.okPolls_lt_of_get he) a
  have hub' : MBarrier.UpdateBeforeWait (X.objects (mbarLoc L c (.coordReady s)))
      (.thread (Unit.it X (mbarLoc L c (.coordReady s)) (idxLane L c) a
        (okPolls (mbarLoc L c (.coordReady s)) ((X.tr (coordCons L X c b)).take j))))
      (.thread (coordCons L X c b, MbarRing.Poll.nth X (mbarLoc L c (.coordReady s))
        (coordCons L X c b)
        (okPolls (mbarLoc L c (.coordReady s)) ((X.tr (coordCons L X c b)).take j)))) := hub
  rw [MbarRing.Poll.nth_eq he] at hub'
  exact O.wait_obs hS he hub'

/-- **The free waits observe the release.** A successful poll of `coordFree s` of CTA `c` with
`u + 1` earlier ones is an index lane's, and it observes every consumer's arrival of use `u`. -/
theorem coordFree_observes {c : Nat} {s : Fin 4} {h j pc p u : Nat} {acq : Bool}
    {sc : MbarScope}
    (he : X.get (h, j) = some ⟨pc, .wait (mbarLoc L c (.coordFree s)) p true acq sc⟩)
    (hj : okPolls (mbarLoc L c (.coordFree s)) ((X.tr h).take j) = u + 1) :
    (∃ a, h = idxLane L c a) ∧ ∀ b : Fin 129, ∃ i pc' sc', X.get (coordCons L X c b, i) =
        some ⟨pc', .arrive (mbarLoc L c (.coordFree s)) 0 1 true sc'⟩ ∧
      arrivals (mbarLoc L c (.coordFree s)) ((X.tr (coordCons L X c b)).take i) = u ∧
      WaitObserves X (.thread (coordCons L X c b, i)) (h, j) (mbarLoc L c (.coordFree s))
        acq sc := by
  have ha : ∃ a, h = idxLane L c a := by
    rcases coordFree_use hR (V5.Frame.lt_of_get hX he) he rfl with ⟨n, hk⟩ | ⟨-, hc, hw⟩ |
      ⟨-, -, hk⟩
    · cases hk
    · obtain ⟨a, ha⟩ := idx_lane hp hw
      exact ⟨a, hc ▸ ha⟩
    · cases hk
  obtain ⟨a, rfl⟩ := ha
  refine ⟨⟨a, rfl⟩, fun b => ?_⟩
  have N := coordFree_obj hp hX hFw hR hI hB hN.tmaOne c s
  have hu := PairTmaRing.okPolls_lt_of_get he
  rw [hj] at hu
  obtain ⟨hS, hub⟩ := (coordSlot hp hX hFw hR hI hB hN c s).empty_observes hX (a := a) hu b
  have hub' : MBarrier.UpdateBeforeWait (X.objects (mbarLoc L c (.coordFree s)))
      (.thread (Unit.it X (mbarLoc L c (.coordFree s)) (coordCons L X c) b u))
      (.thread (idxLane L c a, MbarRing.Poll.nth X (mbarLoc L c (.coordFree s)) (idxLane L c a)
        (u + 1))) := hub
  rw [← hj, MbarRing.Poll.nth_eq he] at hub'
  exact N.wait_obs hS he hub'

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The index ring's handoffs

Slot `s` of the index ring of CTA `c` as two unit handoffs (`Protocol/Shared/Ring.lean`), from
the observation lemmas of `Protocol/Coord/Observe.lean`: the index lanes to the consumers on
`coordReady s` (offset 0, `coordReady_handoff`), the consumers to the index lanes on
`coordFree s` (offset 1, `coordFree_handoff`). Producers and consumers are taken among the
launch's threads, so they are threads of CTA `c`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The index lanes of CTA `c` among the launch's threads. -/
@[expose]
def IdxOf (L : Launch) (c g : Nat) : Prop := g < L.threads ∧ ∃ a, g = idxLane L c a

/-- The consumers of the index ring of CTA `c` among the launch's threads. -/
@[expose]
def ConsOf (L : Launch) (X : Execution) (c h : Nat) : Prop :=
  h < L.threads ∧ ∃ b, h = coordCons L X c b

/-- A consumer of the index ring of CTA `c` is a thread of CTA `c`. -/
theorem coordCons_cta (hp : Pre P L m) (c : Nat) (b : Fin 129) :
    coordCons L X c b / L.block = c := by
  have ht := tmaThread_mod (X := X) hp c
  have hb := b.isLt
  simp only [coordCons, hp.block]
  split <;> omega

/-- The index lanes and the consumers of one CTA are threads of one CTA. -/
theorem idx_cons_cta (hp : Pre P L m) {c g h : Nat} (hg : IdxOf L c g) (hh : ConsOf L X c h) :
    SameCta L g h := by
  obtain ⟨hgl, a, rfl⟩ := hg
  obtain ⟨hhl, b, rfl⟩ := hh
  have ha := a.isLt
  have hc : idxLane L c a / L.block = c := by simp only [idxLane, hp.block]; omega
  exact ⟨hgl, hhl, by rw [hc, coordCons_cta hp c b]⟩

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : CoordInputs L X)
include hp hX hFw hR hI hB hN

/-- **The full handoff of the index ring**: a consumer's successful poll of `coordReady s` with
`q` earlier ones synchronizes with every index lane's arrival of use `q`. -/
theorem coordReady_handoff (c : Nat) (s : Fin 4) :
    UnitHandoff L X (mbarLoc L c (.coordReady s)) (IdxOf L c) (ConsOf L X c) 0 :=
  handoff_of_observes hX hR (fun _ _ hg hh => idx_cons_cta hp hg hh) fun _ he hq g hg => by
    obtain ⟨-, a, rfl⟩ := hg
    obtain ⟨-, hall⟩ := coordReady_observes hp hX hFw hR hI hB hN he
    obtain ⟨i, pc', sc', ha, hi, hob⟩ := hall a
    exact ⟨i, pc', sc', ha, hi.trans hq, hob⟩

/-- **The empty handoff of the index ring**: an index lane's successful poll of `coordFree s`
with `q + 1` earlier ones synchronizes with every consumer's arrival of use `q`. -/
theorem coordFree_handoff (c : Nat) (s : Fin 4) :
    UnitHandoff L X (mbarLoc L c (.coordFree s)) (ConsOf L X c) (IdxOf L c) 1 :=
  handoff_of_observes hX hR (fun _ _ hg hh => by
    obtain ⟨h1, h2, h3⟩ := idx_cons_cta hp hh hg
    exact ⟨h2, h1, h3.symm⟩) fun _ he hq g hg => by
    obtain ⟨-, b, rfl⟩ := hg
    obtain ⟨-, hall⟩ := coordFree_observes hp hX hFw hR hI hB hN he hq
    exact hall b

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The index ring's ready side: progress row (`valid_coord_ready`, waits at 264 and 2234)

The consumers of the index ring (warpgroup 0's lanes at pc 264, the TMA lane at pc 2234) wait on
`coordReady j` of their CTA with the parity of their successful polls. Block `r` of slot
`j = r % 4` is filled by the 32 index lanes' arrivals at `crArr r` and awaited by warpgroup 0 at
`crWaitW0 r` and by the TMA lane at `crWaitT r` (`cr_lt_w0`, `cr_lt_t`). The schedule
(`coordReady_lag`, `VProgress.LagN`): `τ u = crArr (4 u + j) + 1`, `δ = 0`, producers the index
lanes short of the CTA's uses of the slot (`ix_crEarly`, `ix_crExit`). Every lane of warp 7
arrives), consumers the lanes whose next event is one of the two waits (`wg0_crWait`,
`tma_crWait`), `U` the CTA's uses of the slot.

At a blocked poll the final phase is the consumer's successful polls and some index lane has made
no more arrivals (`Unit.Obj.reach_short`, reuse paths `crReach` from the ring, `KRing.reachF`);
that lane is short of the uses the waiter still needs, so `LagN.blk` makes it a blocker
(`coordReady_blk`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- An index lane of CTA `c` is a lane of warp 7 of CTA `c`. -/
theorem idxLane_at (hp : Pre P L m) (c : Nat) (a : Fin 32) :
    MbarRow.warp L (idxLane L c a) = 7 ∧ idxLane L c a / L.block = c := by
  have ha := a.isLt
  simp only [MbarRow.warp, idxLane, tidOf_x_eq hp, hp.block]
  omega

/-- An index lane of a CTA of a lane `g` is a thread of the launch. -/
theorem idxLane_lt (hp : Pre P L m) {g : Nat} (hg : g < L.threads) (a : Fin 32) :
    idxLane L (g / L.block) a < L.threads := by
  have := a.isLt
  have h := NamedBar.cta_thread_lt (NamedBar.cta_lt hg) (g := 224 + a.val)
    (by rw [hp.block]; omega)
  simp only [idxLane]
  omega

/-- The producers of `coordReady j` of CTA `c` while they lag: its index lanes short of the
uses of the slot. -/
@[expose]
def CrProd (P : Params) (L : Launch) (X : Execution) (c : Nat) (j : Fin 4) (y : Nat) : Prop :=
  (∃ a, y = idxLane L c a) ∧
    arrivals (mbarLoc L c (.coordReady j)) (X.tr y) < ringUses 4 j.val (blocksOf P L c)

/-- Lane `g`'s next event is a consumer's wait (pc 264 or 2234) on `coordReady j` of CTA `c`. -/
@[expose]
def CrCons (L : Launch) (m : Mem0) (X : Execution) (c : Nat) (j : Fin 4) (g : Nat) : Prop :=
  ∃ pc p ok acq sc, (pc = 264 ∨ pc = 2234) ∧ VProgress.NextEv L kernel Assumptions.all m X g
    ⟨pc, .wait (mbarLoc L c (.coordReady j)) p ok acq sc⟩

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- A consumer's facts: a use below the CTA's uses, no earlier than the ready slot. -/
theorem crCons_wait {c : Nat} {j : Fin 4} {g : Nat} (hg : CrCons L m X c j g) :
    okPolls (mbarLoc L c (.coordReady j)) (X.tr g) < ringUses 4 j.val (blocksOf P L c) ∧
    crArr (4 * okPolls (mbarLoc L c (.coordReady j)) (X.tr g) + j.val) + 1 ≤
      V5.Progress.threadTime (timed P L) X g := by
  obtain ⟨pc, p, ok, acq, sc, hpc, hn⟩ := hg
  rcases hpc with rfl | rfl
  · obtain ⟨-, hlt, hw, -⟩ := wg0_crWait hp hX hFw hn
    have := cr_lt_w0 (4 * okPolls (mbarLoc L c (.coordReady j)) (X.tr g) + j.val)
    exact ⟨hlt, by omega⟩
  · obtain ⟨-, hlt, hw⟩ := tma_crWait hp hX hFw hn
    have := cr_lt_t (4 * okPolls (mbarLoc L c (.coordReady j)) (X.tr g) + j.val)
    exact ⟨hlt, by omega⟩

/-- **The `coordReady` schedule** of slot `j` of CTA `c`. -/
theorem coordReady_lag (hub : ¬ HasUb X) (c : Nat) (j : Fin 4) :
    VProgress.LagN (timed P L) X (mbarLoc L c (.coordReady j)) 0 (CrProd P L X c j)
      (CrCons L m X c j) (fun u => crArr (4 * u + j.val) + 1)
      (ringUses 4 j.val (blocksOf P L c)) (arrivesOn (mbarLoc L c (.coordReady j))) := by
  refine ⟨fun a b h => ?_, fun g hg => (crCons_wait hp hX hFw hg).2, fun y hy hyt => ?_,
    fun y k pc hy hx => ?_, fun g hg => (crCons_wait hp hX hFw hg).1⟩
  · simp only [crArr, frame, stride, loopBase, ixOff, ixArr]
    omega
  · obtain ⟨⟨a, rfl⟩, hlt⟩ := hy
    obtain ⟨hw, hc⟩ := idxLane_at hp c a
    have := ix_crEarly hp hX hFw hw hub hyt hc hlt
    simp only [arrivals, Nat.add_zero] at this ⊢
    omega
  · obtain ⟨⟨a, rfl⟩, -⟩ := hy
    obtain ⟨hw, hc⟩ := idxLane_at hp c a
    exact ix_crExit hp hX hFw hw hc hx

variable (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : CoordInputs L X)
include hR hI hB hN

/-- **The reuse paths of `coordReady s`** as consumer `b` polls it (`KRing.reachF`). -/
theorem crReach (c : Nat) (s : Fin 4) (b : Fin 129) :
    Unit.Reach L kernel Assumptions.all X (mbarLoc L c (.coordReady s)) 32 (idxLane L c) 0
      (coordCons L X c b) :=
  fun _ hx _ hj => (coordSlot hp hX hFw hR hI hB hN c s).reachF hX hx b hj

/-- **A consumer's wait on `coordReady s` is blocked** by a lagging index lane, when the object's
records do not fault. The consumer is warpgroup 0's lane (pc 264, warps 0–3) or the TMA lane
(pc 2234). -/
theorem coordReady_blk (hub : ¬ HasUb X) {g q pc : Nat} {s : Fin 4} {sc : MbarScope}
    (hpc : pc = 264 ∧ MbarRow.warp L g < 4 ∨ pc = 2234)
    (hff : ∀ r ∈ X.objects (MbarRow.loc L g (.coordReady s)), r.fault = none)
    (hq : q = okPolls (MbarRow.loc L g (.coordReady s)) (X.tr g) % 2)
    (hrel : Step.Released L X g)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨pc, .wait (MbarRow.loc L g (.coordReady s)) q false true sc⟩) :
    VProgress.WaitBlk (timed P L) X g (MbarRow.loc L g (.coordReady s)) q := by
  simp only [MbarRow.loc] at hff hq hn ⊢
  have hg := hn.lt
  -- the waiter is a consumer of its CTA's ring, past barrier 0
  have hcons : (∃ b, g = coordCons L X (g / L.block) b) ∧ 0 < (X.tr g).countP isBar0 := by
    rcases hpc with ⟨rfl, hw⟩ | rfl
    · obtain ⟨-, -, -, hb0⟩ := wg0_crWait hp hX hFw hn
      refine ⟨⟨⟨g % 384, by simp only [MbarRow.warp, tidOf_x_eq hp] at hw; omega⟩, ?_⟩, hb0⟩
      simp only [MbarRow.warp, tidOf_x_eq hp] at hw
      simp only [coordCons, hp.block, show g % 384 < 128 from by omega, ↓reduceIte]
      omega
    · obtain ⟨⟨k, e, he, hu, hon⟩, -, -⟩ := tma_crWait hp hX hFw hn
      have hb0 := bar0_before hp hX hFw he hu (by have := hon.2; omega)
      refine ⟨⟨⟨128, by omega⟩, ?_⟩, ?_⟩
      · simp only [coordCons, show ¬ (128 < 128) from by omega, ↓reduceIte]
        exact tma_thread_on hN.tmaOne he hu hon
      · exact Nat.lt_of_lt_of_le hb0 (List.take_sublist k _).countP_le
  obtain ⟨⟨b, hb⟩, hb0⟩ := hcons
  have hb0' : 0 < ((X.tr g).take (X.tr g).length).countP isBar0 := by
    rw [List.take_length]
    exact hb0
  have O := coordReady_obj hp hX hFw hR hI hB (g / L.block) s
  obtain ⟨st, hst⟩ := Unit.final_of_init hX O.init O.noInval
    (objects_ne hp hX hFw hI hg (.inr ⟨rfl, hrel⟩) hb0' (.coordReady s))
  refine ⟨st, hst, fun hpar => ?_⟩
  rw [hq, Nat.mod_mod] at hpar
  have hpar' : st.phase % 2 = (okPolls (mbarLoc L (g / L.block) (.coordReady s))
      (X.tr (coordCons L X (g / L.block) b)) + 0) % 2 := by
    rw [← hb]
    exact hpar
  obtain ⟨hph, a, ha⟩ := O.reach_short hX (crReach hp hX hFw hR hI hB hN (g / L.block) s b) hff
    hst (Nat.zero_le _) hpar'
  rw [← hb] at hph
  have hne : X.tr g ≠ [] := by
    intro h
    simp [h] at hb0
  have hcy := (idxLane_at hp (g / L.block) a).2
  exact (coordReady_lag hp hX hFw hub (g / L.block) s).blk hX hub hg
    ⟨_, _, _, _, _, (by rcases hpc with ⟨h, -⟩ | h <;> simp [h]), hn⟩ hne
    ⟨⟨a, rfl⟩, by have := (crCons_wait hp hX hFw ⟨_, _, _, _, _, (by rcases hpc with ⟨h, -⟩ | h <;>
      simp [h]), hn⟩).1; omega⟩ (idxLane_lt hp hg a) (by rw [hcy])
    (by simp only [arrivals] at ha; omega)

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The index ring's free side: progress row (`coordFree`, waits at 2446 and 2534)

The index lanes wait at pc 2446 or 2534 on `coordFree j` of their CTA with the parity of their
successful polls plus one (the first use of each slot passes). Block `r` of slot `j = r % 4` is
released by the arrivals of warpgroup 0's 128 lanes at `cfArrW0 r` and of the TMA lane at
`cfArrT r`, awaited by the index lanes in block `r + 4` at `cfWait (r + 4)`. The schedule
(`coordFree_lag`, `VProgress.LagN`, `δ = 1`): `τ u = 0` for `u = 0`, else
`cfArrW0 (4 (u - 1) + j) + 2`; producers warpgroup 0's lanes (`wg0_cfEarly`, `wg0_cfExit`) and
the CTA's TMA producer (`TmaProd`, `tma_producer`: before every channel event, or the election's
winner with `tma_cfEarly`, `tma_cfExit`), short of the CTA's uses of the slot; consumers the lanes
whose next event is one of the two waits (`ix_cfWait`).

At a blocked poll with a successful earlier poll, the final phase is the waiter's successful
polls less one and some consumer of the ring has made no more arrivals (`Unit.Obj.reach_short`,
reuse paths `cfReach` from the ring, `KRing.reachE`). The ring's 129th consumer `tmaThread` is
the TMA producer when it has arrived (`cfArr_tma`), else the producer has no arrival either.
Before the waiter's first successful poll the object is in phase 0 (`KRing.empty_first`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The producers of `coordFree j` of CTA `c` while they lag: warpgroup 0's lanes and the TMA
producer, short of the uses of the slot. -/
@[expose]
def CfProd (P : Params) (L : Launch) (X : Execution) (c : Nat) (j : Fin 4) (y : Nat) : Prop :=
  ((∃ b < 128, y = c * L.block + b) ∨ TmaProd P L X c y) ∧
    arrivals (mbarLoc L c (.coordFree j)) (X.tr y) < ringUses 4 j.val (blocksOf P L c)

/-- Lane `g`'s next event is an index lane's wait (pc 2446 or 2534) on `coordFree j` of CTA
`c`. -/
@[expose]
def CfCons (L : Launch) (m : Mem0) (X : Execution) (c : Nat) (j : Fin 4) (g : Nat) : Prop :=
  ∃ pc p ok acq sc, (pc = 2446 ∨ pc = 2534) ∧ VProgress.NextEv L kernel Assumptions.all m X g
    ⟨pc, .wait (mbarLoc L c (.coordFree j)) p ok acq sc⟩

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **The `coordFree` schedule** of slot `j` of CTA `c`. -/
theorem coordFree_lag (hub : ¬ HasUb X) (c : Nat) (j : Fin 4) :
    VProgress.LagN (timed P L) X (mbarLoc L c (.coordFree j)) 1 (CfProd P L X c j)
      (CfCons L m X c j) (fun u => if u = 0 then 0 else cfArrW0 (4 * (u - 1) + j.val) + 2)
      (ringUses 4 j.val (blocksOf P L c)) (arrivesOn (mbarLoc L c (.coordFree j))) := by
  have hj := j.isLt
  refine ⟨fun a b h => ?_, fun g hg => ?_, fun y hy hyt => ?_, fun y k pc hy hx => ?_,
    fun g hg => ?_⟩
  · simp only [cfArrW0, frame, stride, loopBase, wg0Off, w0ArrV]
    split_ifs <;> omega
  · obtain ⟨pc, p, ok, acq, sc, hpc, hn⟩ := hg
    obtain ⟨-, -, -, hw⟩ := ix_cfWait hp hX hFw hpc hn
    split_ifs with h0
    · exact Nat.zero_le _
    · simp only [cfWait, cfArrW0, frame, stride, loopBase, ixOff, ixWait, wg0Off, w0ArrV] at hw ⊢
      omega
  · obtain ⟨hk, hlt⟩ := hy
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rcases hk with ⟨b, hb, rfl⟩ | ⟨hyc, hw, ⟨-, ht⟩ | ⟨k, inst, hk⟩⟩
    · have hyc : (c * L.block + b) / L.block = c := by rw [hp.block]; omega
      have hw : MbarRow.warp L (c * L.block + b) < 4 := by
        simp only [MbarRow.warp, tidOf_x_eq hp, hp.block]
        omega
      have := wg0_cfEarly hp hX hFw hub hw hyt j (by simp only [MbarRow.loc, hyc]; exact hlt)
      simp only [MbarRow.loc, hyc, arrivals] at this
      omega
    · simp only [electSlot, tmaOrg, cfArrW0, frame, stride, loopBase, wg0Off, w0ArrV] at ht ⊢
      omega
    · have := tma_cfEarly hp hX hFw hk hub hyc hlt
      simp only [arrivals, cfArrT, cfArrW0, frame, stride, loopBase, tmaOff, tmaCf, wg0Off,
        w0ArrV] at this ⊢
      omega
  · obtain ⟨hk, -⟩ := hy
    rcases hk with ⟨b, hb, rfl⟩ | ⟨hyc, hw, ⟨hnx, -⟩ | ⟨k', inst, hk⟩⟩
    · have hyc : (c * L.block + b) / L.block = c := by rw [hp.block]; omega
      have hw : MbarRow.warp L (c * L.block + b) < 4 := by
        simp only [MbarRow.warp, tidOf_x_eq hp, hp.block]
        omega
      have := wg0_cfExit hp hX hFw hw j hx (startup_exit hp hX hFw hx)
      simp only [MbarRow.loc, hyc] at this
      exact this
    · exact (hnx k pc hx).elim
    · exact tma_cfExit hp hX hFw hk hyc hx
  · obtain ⟨pc, p, ok, acq, sc, hpc, hn⟩ := hg
    have := (ix_cfWait hp hX hFw hpc hn).2.2.1
    omega

variable (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : CoordInputs L X)

include hR in
omit hp hFw in
/-- **A lane of warp 5 that arrived on `coordFree s` of its CTA is the CTA's `tmaThread`.** -/
theorem cfArr_tma (hO : TmaOne L X) {c y : Nat} {s : Fin 4} (hw : MbarRow.warp L y = 5)
    (hyc : y / L.block = c) (hpos : 0 < arrivals (mbarLoc L c (.coordFree s)) (X.tr y)) :
    y = tmaThread L X c := by
  obtain ⟨e, he, hok⟩ := List.countP_pos_iff.mp hpos
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  have hget : X.get (y, k) = some (X.tr y)[k] := List.getElem?_eq_getElem hk
  generalize (X.tr y)[k] = ev at hok hget
  obtain ⟨pc, kind⟩ := ev
  cases kind with
  | arrive l tx cnt rel sc =>
    simp only [arrivesOn, sourceArrive, decide_eq_true_eq] at hok
    subst hok
    rcases coordFree_use hR (V5.Frame.lt_of_get hX hget) hget rfl with ⟨n, h⟩ |
      ⟨⟨q, ⟨ok, h⟩, -⟩, -⟩ | ⟨hcc, -, -⟩
    · cases h
    · cases h
    · rcases hcc with ⟨h4, -, -⟩ | ⟨hT, hu⟩
      · rw [hw] at h4
        omega
      · rw [← hyc]
        exact tma_thread_eq hO hget (fun _ h => by cases h) hT hu
  | _ => simp [arrivesOn, sourceArrive] at hok

include hR hI hB hN

/-- **The reuse paths of `coordFree s`** as index lane `a` polls it (`KRing.reachE`). -/
theorem cfReach (c : Nat) (s : Fin 4) (a : Fin 32) :
    Unit.Reach L kernel Assumptions.all X (mbarLoc L c (.coordFree s)) 129 (coordCons L X c) 1
      (idxLane L c a) :=
  fun _ hx _ hj => (coordSlot hp hX hFw hR hI hB hN c s).reachE hX hx a (by omega) (by omega)

/-- **An index lane's wait on `coordFree s` is blocked** by a lagging consumer of the ring, when
the object's records do not fault. -/
theorem coordFree_blk (hub : ¬ HasUb X) {g q pc : Nat} {s : Fin 4} {sc : MbarScope}
    (hpc : pc = 2446 ∨ pc = 2534)
    (hff : ∀ r ∈ X.objects (MbarRow.loc L g (.coordFree s)), r.fault = none)
    (hq : q = (okPolls (MbarRow.loc L g (.coordFree s)) (X.tr g) + 1) % 2)
    (hrel : Step.Released L X g)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨pc, .wait (MbarRow.loc L g (.coordFree s)) q false true sc⟩) :
    VProgress.WaitBlk (timed P L) X g (MbarRow.loc L g (.coordFree s)) q := by
  simp only [MbarRow.loc] at hff hq hn ⊢
  have hg := hn.lt
  have hb := hp.block
  obtain ⟨hw7, -, hlt, -⟩ := ix_cfWait hp hX hFw hpc hn
  simp only [MbarRow.warp, tidOf_x_eq hp] at hw7
  have ha : idxLane L (g / L.block) ⟨g % 384 - 224, by omega⟩ = g := by
    simp only [idxLane, hb]
    omega
  have hb0 := bar0_next hp hFw hn (fun _ h => by cases h) (by show 97 < pc; omega)
  have O := coordFree_obj hp hX hFw hR hI hB hN.tmaOne (g / L.block) s
  obtain ⟨st, hst⟩ := Unit.final_of_init hX O.init O.noInval
    (objects_ne hp hX hFw hI hg (.inr ⟨rfl, hrel⟩) (k := (X.tr g).length)
      (by rwa [List.take_length]) (.coordFree s))
  refine ⟨st, hst, fun hpar => ?_⟩
  rw [hq, Nat.mod_mod] at hpar
  by_cases h0 : okPolls (mbarLoc L (g / L.block) (.coordFree s)) (X.tr g) = 0
  · rw [h0] at hpar
    have := (coordSlot hp hX hFw hR hI hB hN (g / L.block) s).empty_first hX O
      (fun _ h => h) (by decide) ⟨g % 384 - 224, by omega⟩ (by
        show okPolls (mbarLoc L (g / L.block) (.coordFree s))
          (X.tr (idxLane L (g / L.block) ⟨g % 384 - 224, by omega⟩)) = 0
        rw [ha]
        exact h0) hst
    omega
  have hpar' : st.phase % 2 = (okPolls (mbarLoc L (g / L.block) (.coordFree s))
      (X.tr (idxLane L (g / L.block) ⟨g % 384 - 224, by omega⟩)) + 1) % 2 := by
    rw [ha]
    exact hpar
  obtain ⟨hph, b, hbl⟩ := O.reach_short hX (cfReach hp hX hFw hR hI hB hN (g / L.block) s _) hff
    hst (by rw [ha]; omega) hpar'
  rw [ha] at hph
  have hne : X.tr g ≠ [] := by
    intro h
    simp [h] at hb0
  have hcons : CfCons L m X (g / L.block) s g := ⟨_, _, _, _, _, hpc, hn⟩
  have hL := coordFree_lag hp hX hFw hub (g / L.block) s
  by_cases hb128 : b.val < 128
  · simp only [coordCons, hb128, ↓reduceIte] at hbl
    have hyc : (g / L.block * L.block + b.val) / L.block = g / L.block := by rw [hb]; omega
    exact hL.blk hX hub hg hcons hne
      ⟨.inl ⟨b.val, hb128, rfl⟩, by simp only [arrivals] at hbl ⊢; omega⟩ (by rw [hb]; omega)
      (by rw [hyc]) (by simp only [arrivals] at hbl ⊢; omega)
  · simp only [coordCons, hb128, ↓reduceIte] at hbl
    obtain ⟨y, hyt, hyP, -⟩ := tma_producer hp hX hFw hub (c := g / L.block) (by rw [hb]; omega)
    obtain ⟨hyc, hyw, -⟩ := id hyP
    have hy : arrivals (mbarLoc L (g / L.block) (.coordFree s)) (X.tr y) ≤ st.phase := by
      by_cases hpos : 0 < arrivals (mbarLoc L (g / L.block) (.coordFree s)) (X.tr y)
      · rw [cfArr_tma hX hR hN.tmaOne hyw hyc hpos]
        exact hbl
      · omega
    exact hL.blk hX hub hg hcons hne ⟨.inr hyP, by simp only [arrivals] at hy ⊢; omega⟩
      hyt (by rw [hyc]) (by simp only [arrivals] at hy ⊢; omega)

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end

section

-- domain: consistent
public section

/-! # The TMA coordinates are ordered

The bytes of `tmaCoord` (`221728 + 256 s + o`, `o < 256`, slot `s < 4` of the index ring) are
accessed only by threads (`region_thread`): the index lanes' writes of their coordinate pairs
(`access_region`, `index_wrUse`; lane `t` writes the bytes `8 (t % 32) … + 8` of each slot) and the
TMA thread's coordinate reads (`tma_rdUse`). By the per-use counts of these exports, a byte of slot
`s` of CTA `c` is a ring byte of `coordReady s` / `coordFree s` (`coordReady_handoff`,
`coordFree_handoff`) with the CTA's index lanes as producers and its consumers (warpgroup 0's
lanes and the TMA thread) as consumers; two writes of a byte are one lane's (the byte names the
lane). So `ring_ordered` orders the region (`tmaCoord_ordered`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The ring slot of a byte of `tmaCoord`. -/
@[expose]
def coordSlotOf (L : Launch) (l : Loc) : Fin 4 :=
  ⟨(l.addr - L.sharedBase - 221728) / 256 % 4, Nat.mod_lt _ (by decide)⟩

/-- The index lane writing a byte of `tmaCoord`, as its lane in the warp. -/
@[expose]
def coordLaneOf (L : Launch) (l : Loc) : Nat := (l.addr - L.sharedBase - 221728) % 256 / 8

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : CoordInputs L X)

include hp hX hFw hN in
/-- **The classes of an access of `tmaCoord`**: an index lane's write of the byte's slot with its
write counts, naming the lane by the byte; or a consumer's read of the byte's slot with its read
counts. -/
theorem coord_cls {c g k : Nat} {a : Acc} {w : Bool} {l : Loc}
    (hi : X.Access (g, k) a w) (hc : a.Covers l) (hl : MemRow.LocIn L c .tmaCoord l) :
    (w = true ∧ IdxOf L l.cta g ∧ g % L.block % 32 = coordLaneOf L l ∧
      (∃ pc bs, X.get (g, k) = some ⟨pc, .wr a bs⟩ ∧ MbarRow.IndexAt L g pc) ∧
      ∃ u, arrivals (mbarLoc L l.cta (.coordReady (coordSlotOf L l))) ((X.tr g).take k) = u ∧
        okPolls (mbarLoc L l.cta (.coordFree (coordSlotOf L l))) ((X.tr g).take k) = u + 1) ∨
    (w = false ∧ ConsOf L X l.cta g ∧
      ∃ u, okPolls (mbarLoc L l.cta (.coordReady (coordSlotOf L l))) ((X.tr g).take k) = u + 1 ∧
        arrivals (mbarLoc L l.cta (.coordFree (coordSlotOf L l))) ((X.tr g).take k) = u) := by
  obtain ⟨e, he, hr⟩ := access_region hp hX hFw hi hc hl.1
  have hg := V5.Frame.lt_of_get hX he
  have hl0 := hl
  obtain ⟨-, hlc, hl1, hl2⟩ := hl
  obtain ⟨-, hcc, hc1, hc2⟩ := hc
  simp only [Region.lo, Region.size] at hl1 hl2
  obtain ⟨ev, hev, -, hm⟩ := access_event hi
  rw [he] at hev
  cases hev
  rcases hr with ⟨-, h⟩ | ⟨-, (h | h | h) | h⟩ | ⟨hat, h⟩ | ⟨hat, h | h⟩ | ⟨-, b, h | h⟩
  rotate_left 5
  -- the TMA thread's read
  · have hcta : l.cta = g / L.block := hlc.trans (locIn_eq h hl0).1.symm
    rcases hi with ⟨bs, ⟨pc, h'⟩, rfl⟩ | ⟨bs, ⟨pc, h'⟩, rfl⟩ | ⟨o, n, pc, h'⟩ <;>
      rw [h'] at he <;> cases he
    · obtain ⟨hpc, s, ⟨q, hq, j, hj, hl', hsz⟩, u, h1, h2⟩ := tma_rdUse hp hX hFw h' hat
      have hs : coordSlotOf L l = s := by
        rw [hl'] at hc1 hc2
        rw [hsz] at hc2
        simp only [wsLoc, coordSlotOf, Fin.ext_iff] at hc1 hc2 ⊢
        omega
      rw [hs, hcta]
      refine .inr ⟨rfl, ⟨hg, ⟨128, by omega⟩, ?_⟩, u, h1, h2⟩
      simp only [coordCons, show ¬ (128 < 128) from by omega, ↓reduceIte]
      exact tma_thread_on hN.tmaOne h' (fun _ h => by cases h) ⟨hat, hpc⟩
    all_goals
      rcases memRow_tma hp hX hFw hg h' hat hm with ⟨_, _, hk⟩ | ⟨_, _, hk, -⟩ <;> cases hk
  -- an index lane's write
  · have hcta : l.cta = g / L.block := hlc.trans (locIn_eq h hl0).1.symm
    rcases hi with ⟨bs, ⟨pc, h'⟩, rfl⟩ | ⟨bs, ⟨pc, h'⟩, rfl⟩ | ⟨o, n, pc, h'⟩ <;>
      rw [h'] at he <;> cases he
    rotate_left
    · obtain ⟨s, hpl, u, h1, h2⟩ := index_wrUse hp hX hFw h' hat
      rw [tidOf_x_eq hp] at hpl
      rcases hpl with ⟨j, hj, hl', hsz⟩ | hl'
      · have hs : coordSlotOf L l = s ∧ g % L.block % 32 = coordLaneOf L l := by
          rw [hl'] at hc1 hc2
          rw [hsz] at hc2
          simp only [wsLoc, coordSlotOf, coordLaneOf, Fin.ext_iff, hp.block] at hc1 hc2 ⊢
          omega
        obtain ⟨hs, hln⟩ := hs
        rw [hs, hcta]
        exact .inl ⟨rfl, ⟨hg, idx_lane hp hat⟩, hln, ⟨pc, bs, h', hat⟩, u, h1, h2⟩
      · obtain ⟨⟨hl', hsz⟩, -⟩ := hl'
        rw [hl'] at hc1 hc2
        rw [hsz] at hc2
        simp only [wsLoc] at hc1 hc2
        omega
    all_goals
      rcases memRow_index hp hX hFw hg h' hat hm with ⟨_, _, hk⟩ | ⟨_, _, hk, -⟩ <;> cases hk
  all_goals exact absurd (locIn_eq h hl0).2 (by simp)

include hp hX hFw hN in
/-- Two writes of a byte of `tmaCoord` are one index lane's: the byte names the lane. -/
theorem coord_ww {c g k g' k' : Nat} {a b : Acc} {l : Loc} (hi : X.Access (g, k) a true)
    (hj : X.Access (g', k') b true) (ha : a.Covers l) (hb : b.Covers l)
    (hl : MemRow.LocIn L c .tmaCoord l) : g = g' := by
  rcases coord_cls hp hX hFw hN hi ha hl with ⟨-, ⟨-, a1, rfl⟩, h1, -⟩ | ⟨h, -⟩
  · rcases coord_cls hp hX hFw hN hj hb hl with ⟨-, ⟨-, a2, rfl⟩, h2, -⟩ | ⟨h, -⟩
    · have := a1.isLt
      have := a2.isLt
      simp only [idxLane, hp.block] at h1 h2 ⊢
      omega
    · cases h
  · cases h

include hp hX hFw hR hI hB hN in
/-- **The TMA coordinates are ordered.** -/
theorem tmaCoord_ordered : RegionOrdered L X .tmaCoord :=
  ring_ordered (F := fun l => mbarLoc L l.cta (.coordReady (coordSlotOf L l)))
    (E := fun l => mbarLoc L l.cta (.coordFree (coordSlotOf L l)))
    (prod := fun l => IdxOf L l.cta) (cons := fun l => ConsOf L X l.cta)
    (fun l _ => coordReady_handoff hp hX hFw hR hI hB hN l.cta _)
    (fun l _ => coordFree_handoff hp hX hFw hR hI hB hN l.cta _)
    (fun _ _ _ _ hi hc ⟨_, hl⟩ =>
      region_thread hp hX hFw (by simp) (by simp) (by simp) hi hc hl)
    (fun _ _ _ _ _ hi hc ⟨_, hl⟩ => (coord_cls hp hX hFw hN hi hc hl).imp
      (fun ⟨h1, h2, _, _, h3⟩ => ⟨h1, h2, h3⟩) id)
    (fun _ _ _ _ _ _ _ hi hj ha hb ⟨_, hl⟩ => coord_ww hp hX hFw hN hi hj ha hb hl)

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The score's progress row (`qk_done`, wait at 272)

Warpgroup 0's lanes wait at pc 272 on `qkDone j` of their CTA with the parity of their successful
polls. Block `r` of slot `j = r % 2` is completed by the MMA lane's commit at `qkCommit r` and
awaited by warpgroup 0 at `qkWait r` (`qk_lt`). The schedule (`qkDone_lag`, `VProgress.LagN`):
`τ u = qkCommit (2 u + j) + 1`, `δ = 0`, producers the CTA's MMA producer short of the CTA's uses
of the slot (`MmaProd`: before the election `electSlot` is below every frame, `elect_lt`; after
it `mma_qkEarly`, `mma_qkExit`), consumers the lanes whose next event is the wait
(`wg0_qkWait`), `U` the CTA's uses of the slot.

At a blocked poll (`qkDone_blk`) the notify blocker (`Notify.Obj.blocker`, reuse paths `qkReach`
from the score ring, `KRingOff.reachF`) gives an undelivered commit notification (an open
`.commit` obligation) or no more commits of the CTA's MMA lane than the waiter's polls. A lane
that committed to a score barrier is the CTA's MMA lane (`score_lane`), so the MMA producer is
short of the waited use and `LagN.blk` makes it a blocker. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The producer of `qkDone j` of CTA `c` while it lags: the CTA's MMA producer short of the uses
of the slot. -/
@[expose]
def QkProd (P : Params) (L : Launch) (X : Execution) (c : Nat) (j : Fin 2) (y : Nat) : Prop :=
  MmaProd P L X c y ∧
    (X.tr y).countP (commitsTo (mbarLoc L c (.qkDone j))) < ringUses 2 j.val (blocksOf P L c)

/-- Lane `g`'s next event is the wait at 272 on `qkDone j` of CTA `c`. -/
@[expose]
def QkCons (L : Launch) (m : Mem0) (X : Execution) (c : Nat) (j : Fin 2) (g : Nat) : Prop :=
  ∃ p ok acq sc, VProgress.NextEv L kernel Assumptions.all m X g
    ⟨272, .wait (mbarLoc L c (.qkDone j)) p ok acq sc⟩

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **The `qkDone` schedule** of slot `j` of CTA `c`. -/
theorem qkDone_lag (hub : ¬ HasUb X) (c : Nat) (j : Fin 2) :
    VProgress.LagN (timed P L) X (mbarLoc L c (.qkDone j)) 0 (QkProd P L X c j) (QkCons L m X c j)
      (fun u => qkCommit (2 * u + j.val) + 1) (ringUses 2 j.val (blocksOf P L c))
      (commitsTo (mbarLoc L c (.qkDone j))) := by
  refine ⟨fun a b h => ?_, fun g hg => ?_, fun y hy _ => ?_, fun y k pc hy hx => ?_,
    fun g hg => ?_⟩
  · simp only [qkCommit, frame, stride, loopBase, mmaOff, mmaQkc]
    omega
  · obtain ⟨p, ok, acq, sc, hn⟩ := hg
    obtain ⟨-, -, hw, -⟩ := wg0_qkWait hp hX hFw hn
    have := qk_lt (2 * okPolls (mbarLoc L c (.qkDone j)) (X.tr g) + j.val)
    omega
  · obtain ⟨⟨hyc, -, ⟨-, ht⟩ | ⟨k, e0, he0, hu0, hon⟩⟩, hlt⟩ := hy
    · have := elect_lt (2 * ((X.tr y).countP (commitsTo (mbarLoc L c (.qkDone j))) + 0) + j.val)
        (mmaOff + mmaQkc)
      simp only [qkCommit]
      omega
    · have := mma_qkEarly hp hX hFw hub he0 hu0 hon hyc hlt
      simp only [Nat.add_zero]
      omega
  · obtain ⟨⟨hyc, -, ⟨hnx, -⟩ | ⟨k0, e0, he0, hu0, hon⟩⟩, -⟩ := hy
    · exact (hnx k pc hx).elim
    · exact mma_qkExit hp hX hFw he0 hu0 hon hyc hx
  · obtain ⟨p, ok, acq, sc, hn⟩ := hg
    exact (wg0_qkWait hp hX hFw hn).2.1

/-- **A lane that committed to a score or PV barrier of CTA `c` is the CTA's MMA lane.** -/
theorem score_lane (hR : MbarRows P L X) {z c : Nat} {f : MbarFam}
    (hf : ∃ s, f = .qkDone s ∨ f = .svDone s)
    (hpos : 0 < (X.tr z).countP (commitsTo (mbarLoc L c f))) :
    z = mmaLane L X c ∧ z / L.block = c := by
  obtain ⟨e, hmem, hpe⟩ := List.countP_pos_iff.mp hpos
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  have he : X.get (z, k) = some e := hk
  obtain ⟨sp, hks, hsm⟩ := Notify.commit_of_commitsTo hpe
  obtain ⟨pce, kd⟩ := e
  simp only at hks
  subst hks
  obtain ⟨rank, ht⟩ := mma_commitHit hp hX he hsm
  have hm : MbarRow.Names ⟨pce, .tc (.commit sp)⟩ (mbarLoc L c f) := ⟨rank, ht⟩
  obtain ⟨s, hs⟩ := hf
  have hf' : ∃ s, f = .qkDone s ∨ f = .soReady s ∨ f = .svDone s := by
    rcases hs with rfl | rfl
    · exact ⟨s, .inl rfl⟩
    · exact ⟨s, .inr (.inr rfl)⟩
  rcases score_use hR hf' (V5.Frame.lt_of_get hX he) he hm with ⟨n, hk'⟩ | ⟨hzc, ⟨hat, -⟩ |
    ⟨-, ⟨-, ok', hk'⟩ | ⟨-, hk'⟩ | ⟨-, q, ok', hk'⟩⟩ | ⟨-, -, ok', hk'⟩⟩
  · cases hk'
  · refine ⟨?_, hzc⟩
    rw [← hzc]
    exact laneOn_eq (mmaOne hp hX hFw) he (fun _ h => by cases h) hat
  all_goals cases hk'

/-- **The reuse paths of `qkDone s`** as warpgroup-0 lane `b` polls it (`KRingOff.reachF`). -/
theorem qkReach (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (c : Nat)
    (s : Fin 2) (b : Fin 128) :
    Notify.Reach L kernel Assumptions.all X (mbarLoc L c (.qkDone s)) (mmaLane L X c)
      (mbarLoc L c (.qkDone s)) 0 (wg0Lane L c b) :=
  fun _ hx _ hj => (scoreSlot hp hX hFw hR hI hB c s).reachF hX hx b hj

/-- **Warpgroup 0's wait on `qkDone s` is blocked**, when the object's records do not fault: by
an undelivered commit notification, or by the CTA's MMA producer short of the waited use. -/
theorem qkDone_blk (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (hub : ¬ HasUb X) {g q : Nat} {s : Fin 2} {sc : MbarScope} (hw : MbarRow.Wg0At L g 272)
    (hff : ∀ r ∈ X.objects (MbarRow.loc L g (.qkDone s)), r.fault = none)
    (hq : q = okPolls (MbarRow.loc L g (.qkDone s)) (X.tr g) % 2)
    (hrel : Step.Released L X g)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨272, .wait (MbarRow.loc L g (.qkDone s)) q false true sc⟩) :
    VProgress.WaitBlk (timed P L) X g (MbarRow.loc L g (.qkDone s)) q := by
  simp only [MbarRow.loc] at hff hq hn ⊢
  have hg := hn.lt
  obtain ⟨-, -, -, hb0⟩ := wg0_qkWait hp hX hFw hn
  obtain ⟨b, hb⟩ := wg0_lane hp hw
  have hb0' : 0 < ((X.tr g).take (X.tr g).length).countP isBar0 := by
    rw [List.take_length]
    exact hb0
  have N := qkDone_obj hp hX hFw hR hI hB (mmaOne hp hX hFw) (g / L.block) s
  obtain ⟨st, hst⟩ := Unit.final_of_init hX N.init N.noInval
    (objects_ne hp hX hFw hI hg (.inr ⟨rfl, hrel⟩) hb0' (.qkDone s))
  refine ⟨st, hst, fun hpar => ?_⟩
  rw [hq, Nat.mod_mod] at hpar
  have hRch := qkReach hp hX hFw hR hI hB (g / L.block) s b
  rw [← hb] at hRch
  obtain ⟨hle, hb'⟩ := N.blocker hX hRch hff (fun he' hm' => mma_commitHit hp hX he' hm') hst
    (by rw [Nat.add_zero]; exact hpar) (Nat.zero_le _)
  rcases hb' with hb' | hb'
  · have hne : X.tr g ≠ [] := by
      intro h
      simp [h] at hb0
    obtain ⟨y, hyt, hyP, -⟩ := mma_producer hp hX hFw hub (c := g / L.block) (by
      have := hp.block
      have := Nat.div_mul_le_self g L.block
      omega)
    have hCy : (X.tr y).countP (commitsTo (mbarLoc L (g / L.block) (.qkDone s))) ≤
        okPolls (mbarLoc L (g / L.block) (.qkDone s)) (X.tr g) := by
      by_cases h0 : (X.tr y).countP (commitsTo (mbarLoc L (g / L.block) (.qkDone s))) = 0
      · omega
      · obtain ⟨hym, -⟩ := score_lane hp hX hFw hR (z := y) (c := g / L.block) ⟨s, .inl rfl⟩
          (by omega)
        rw [hym]
        omega
    have hlt := (wg0_qkWait hp hX hFw hn).2.1
    exact (qkDone_lag hp hX hFw hub (g / L.block) s).blk hX hub hg ⟨_, _, _, _, hn⟩ hne
      ⟨hyP, by omega⟩ hyt (by rw [hyP.1]) (by omega)
  · exact .inl ⟨.commit, .inl rfl, hb'⟩

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The raw tiles are ordered

The bytes of `raw b` (`131072 + 36864 b`, slot `b < 2` of the raw ring) are written by the TMA
lane's gathers (asynchronous tensor loads, gather `q` of use `u` of the tile covering 2304 bytes)
and read by the dequant lanes (`Protocol/Shared/RawCls.lean`). `ring_async_ordered` orders them
(`raw_ordered`):

* write before read: a dequant lane's poll of `rawReady b` of use `u` observes the completion of
  every gather of use `u` (`rawReady_observes`: the gather's own notification, found by its count
  `16 u + q`), so the gather is finished at the poll (`raw_finished`);
* read before the next write: the lane's proxy fence before its arrival on `rawFree b`
  (`dequant_freeFence`) is after the read, and the TMA lane's poll of `rawFree b` before the
  next gather's issue observes the arrival (`rawFree_handoff`);
* two gathers of one use at a byte are one (`raw_ww`: the byte names gather `q`, and the count
  `16 u + q` names the load).

The stores of warpgroup 0 never read a raw byte (`raw_wr`). -/

/-! # The accesses of a raw tile

A byte of `raw b` of CTA `c` is accessed by two kinds of events only:

* a thread's read (`raw_rd`): a dequant lane's raw read, after `v + 1` successful polls of
  `rawReady b` and `v` arrivals on `rawFree b` (`dequant_rdUse`);
* an asynchronous write (`raw_wr`): a gather of the CTA's TMA lane, gather `q` of use `u` of the
  tile (`tma_gatherUse`), whose box covers the byte, after `16 u + q` loads on `rawReady b` and
  `u + 1` successful polls of `rawFree b`. A warpgroup-0 tensor store never reads a raw byte: its
  warp is below 2 (`wg0_outIssue`), so its source lies below `raw 0`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)

include hp hX hFw in
/-- **The thread accesses of a raw tile**: a dequant lane's read with its counts. -/
theorem raw_rd {b : Fin 2} {c g k : Nat} {a : Acc} {w : Bool} {l : Loc}
    (hi : X.Access (g, k) a w) (hc : a.Covers l) (hl : MemRow.LocIn L c (.raw b) l) :
    w = false ∧ RawDeq L c g ∧ ∃ v, okPolls (mbarLoc L c (.rawReady b)) ((X.tr g).take k) = v + 1 ∧
      arrivals (mbarLoc L c (.rawFree b)) ((X.tr g).take k) = v := by
  obtain ⟨e, he, hr⟩ := access_region hp hX hFw hi hc hl.1
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨ev, hev, -, hm⟩ := access_event hi
  rw [he] at hev
  cases hev
  have hout : ∀ {r : Region} {c' : Nat}, MemRow.LocIn L c' r l → r ≠ .raw b → False :=
    fun h hne => hne (locIn_eq h hl).2
  rcases hr with ⟨-, h⟩ | ⟨-, (h | h | h) | h⟩ | ⟨-, h⟩ | ⟨-, h | h⟩ | ⟨hat, r, h | h⟩
  rotate_right 1
  · exact (hout h (by simp)).elim
  iterate 8 (exact (hout h (by simp)).elim)
  · have hcta : g / L.block = c := (locIn_eq h hl).1
    have hdl : RawDeq L c g := ⟨hg, hcta ▸ deq_lane hp hat⟩
    rcases hi with ⟨bs, ⟨pc, h'⟩, rfl⟩ | ⟨bs, ⟨pc, h'⟩, rfl⟩ | ⟨o, n, pc, h'⟩ <;>
      rw [h'] at he <;> cases he
    · obtain ⟨b', hb', v, h1, h2⟩ := dequant_rdUse hp hX hFw h' hat
      obtain ⟨-, hbb⟩ := locIn_eq (hb'.locIn hc) hl
      obtain rfl : b' = b := by simpa using hbb
      rw [hcta] at h1 h2
      exact ⟨rfl, hdl, v, h1, h2⟩
    · rcases memRow_dequant hp hX hFw hg h' hat hm with ⟨_, _, hk⟩ | ⟨_, _, _, hk, -⟩ |
        ⟨a', bs', b', q, s, hk, hws⟩
      · cases hk
      · cases hk
      · cases hk
        have hlt := MemRow.dqChunk_lt (i := g % 128) (Nat.mod_lt _ (by decide)) q.isLt s.isLt
        have hin := MemRow.wsAcc_in hws (Nat.le_add_right _ _)
          (by simp only [Region.size]; omega)
        exact (hout (hin.locIn hc) (by simp)).elim
    · rcases memRow_dequant hp hX hFw hg h' hat hm with ⟨_, _, hk⟩ | ⟨_, _, _, hk, -⟩ |
        ⟨a', bs', b', q, s, hk, hws⟩ <;> cases hk

include hp hX hFw in
/-- **The asynchronous accesses of a raw tile**: a gather of the CTA's TMA lane, writing its
box's bytes (gather `q` of use `u`, `tma_gatherUse`); a tensor store never reads the tile. -/
theorem raw_wr (hO : TmaOne L X) (hnu : NoUbInner L X) {b : Fin 2} {c g k : Nat}
    {p : AsyncCopy.Part}
    {a : Acc} {w : Bool} {l : Loc} (hi : X.Intent (.async (g, k) p) a w) (hc : a.Covers l)
    (hl : MemRow.LocIn L c (.raw b) l) :
    w = true ∧ RawTma L X c g ∧ k < (X.tr g).length ∧
      ∃ x y j s al pc, p = .write (.load x y j) ∧ X.get (g, k) = some ⟨pc, .tensorIssue al s⟩ ∧
        s.mbar = mbarLoc L c (.rawReady b) ∧ s.descriptor.swizzle = .none ∧
        TensorCopy.writeLoc s x y j = some l ∧ ∃ q < 16, ∃ u,
        L.sharedBase + (131072 + 36864 * b.val + 2304 * q) ≤ l.addr ∧
        l.addr < L.sharedBase + (131072 + 36864 * b.val + 2304 * q) + 2304 ∧
        ((X.tr g).take k).countP (issuesTo (mbarLoc L c (.rawReady b))) = 16 * u + q ∧
        okPolls (mbarLoc L c (.rawFree b)) ((X.tr g).take k) = u + 1 := by
  have hw : w = p.writes := hi.1
  rcases async_region hp hX hFw hi hc hl.1 with ⟨r, hr⟩ | hr | ⟨r, hr, x, y, j, e, addr, he, hcase⟩
  · exact absurd (locIn_eq hr hl).2 (by simp)
  · exact absurd (locIn_eq hr.1 hl).2 (by simp)
  obtain ⟨hcta, hrb⟩ := locIn_eq hr hl
  obtain rfl : b = r := by simpa using hrb.symm
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨pc, kd⟩ := e
  rcases hcase with ⟨s, hpp, hk, hat, hlw⟩ | ⟨s, hk, hat, hlr⟩
  · simp only at hk
    subst hk
    obtain ⟨hpc, b', q, hq, u, hmb, hsb, hsw, hsz, hcnt, hpoll⟩ :=
      tma_gatherUse hp hX hFw he hat rfl
    obtain ⟨-, -, h3, h4⟩ := TensorCopy.writeLoc_none hsw hlw
    rw [hsz, hsb] at h4
    rw [hsb] at h3
    obtain ⟨-, -, hl3, hl4⟩ := hl
    simp only [Region.lo, Region.size] at hl3 hl4
    simp only at h3 h4
    have hb' : b' = b := Fin.ext (by have := b.isLt; have := b'.isLt; omega)
    subst hb'
    have hon : TmaOn L g pc := ⟨hat, hpc⟩
    have hn : ∀ f, (Kind.tensorIssue addr s) ≠ .ub f := fun _ h => by cases h
    have hex : ∃ y k e, X.get (y, k) = some e ∧ (∀ f, e.kind ≠ .ub f) ∧ TmaOn L y e.pc ∧
        y / L.block = g / L.block := ⟨g, k, _, he, hn, hon, rfl⟩
    have hT : g = tmaThread L X (g / L.block) := by
      unfold tmaThread
      rw [ite_eq_left_of_eq_true _ _ (eq_true hex)]
      exact laneOn_eq hO he hn hon
    rw [← hcta]
    refine ⟨by rw [hw, hpp]; rfl, ⟨hg, hT⟩, (List.getElem?_eq_some_iff.mp he).1,
      x, y, j, s, addr, pc, hpp, he, ?_, hsw, hlw, q, hq, u, by omega, by omega, ?_, hpoll⟩
    · rw [hmb, hcta]
    · simpa [hcta] using hcnt
  · exfalso
    simp only at hk
    subst hk
    obtain ⟨hw2, -⟩ := wg0_outIssue hp hX hFw hnu ⟨pc, he⟩
    obtain ⟨c', hc4, -, -, -, h3, h4⟩ := wg0_store_read hp hX hFw he hat rfl hlr
    have ho : MemRow.wg0OutOff c' ≤ 40960 := by
      rcases (by omega : c' = 0 ∨ c' = 1 ∨ c' = 2 ∨ c' = 3) with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨-, -, hl3, -⟩ := hl
    simp only [Region.lo] at hl3
    omega

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing PTX.AsyncCopy MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : RawInputs L X)

include hp hX hFw in
/-- A thread access of a raw byte: a dequant lane's read with its counts. -/
private theorem rd_cls {b : Fin 2} {g k : Nat} {a : Acc} {w : Bool} {l : Loc}
    (hi : X.Access (g, k) a w) (hc : a.Covers l) (hl : ∃ c, MemRow.LocIn L c (.raw b) l) :
    w = false ∧ RawDeq L l.cta g ∧ ∃ v, okPolls (mbarLoc L l.cta (.rawReady b)) ((X.tr g).take k) =
      v + 1 ∧ arrivals (mbarLoc L l.cta (.rawFree b)) ((X.tr g).take k) = v := by
  obtain ⟨c, hl⟩ := hl
  obtain rfl : l.cta = c := hl.2.1
  exact raw_rd hp hX hFw hi hc hl

include hp hX hFw hR hI hB hN in
/-- The completion of a gather is observed by a poll of its use: the gather is finished there. -/
theorem raw_finished {b : Fin 2} {c g k pc al h j pc' par : Nat} {s : TensorCopy.Spec}
    {x y j' q u : Nat} {acq : Bool} {sc : MbarScope} (hq : q < 16) (hT : RawTma L X c g)
    (hh : RawDeq L c h) (he : X.get (g, k) = some ⟨pc, .tensorIssue al s⟩)
    (hmb : s.mbar = mbarLoc L c (.rawReady b))
    (hcnt : ((X.tr g).take k).countP (issuesTo (mbarLoc L c (.rawReady b))) = 16 * u + q)
    (hw : X.get (h, j) = some ⟨pc', .wait (mbarLoc L c (.rawReady b)) par true acq sc⟩)
    (hu : okPolls (mbarLoc L c (.rawReady b)) ((X.tr h).take j) = u) :
    AsyncFinished L X (g, k) (.write (.load x y j')) (h, j) := by
  obtain ⟨hacq, rfl⟩ := mbarWait_cta hX hR hw
  subst hacq
  obtain ⟨-, -, hall⟩ := rawReady_observes hp hX hFw hR hI hB hN hw
  obtain ⟨i, pc2, al2, sp2, hget2, hm2, -, hc2, hobs⟩ := hall ⟨q, hq⟩
  obtain ⟨hgl, hgT⟩ := hT
  subst hgT
  have hik : i = k := nthEv_unique (p := issuesTo (mbarLoc L c (.rawReady b))) hget2
    (by rw [issuesTo_tensorIssue]; simpa using hm2) he
    (by rw [issuesTo_tensorIssue]; simpa using hmb)
    (by rw [hc2, hcnt, hu])
  subst hik
  rw [he] at hget2
  obtain ⟨-, hsp⟩ := Event.mk.inj (Option.some.inj hget2)
  obtain ⟨-, rfl⟩ := Kind.tensorIssue.inj hsp
  obtain ⟨i1, j1, r, w1, ph, hr1, hid1, -⟩ := hobs.2
  have hrec : r ∈ X.objects (mbarLoc L c (.rawReady b)) := List.mem_of_getElem? hr1
  have hpres := object_record_present hX.tma hrec
  rw [hid1] at hpres
  obtain ⟨o, ho, hn⟩ := hpres
  obtain ⟨⟨a', pc3, hget3⟩, -, -⟩ := hX.tensor _ o ho
  have hg3 := hget3
  rw [he] at hg3
  obtain ⟨-, hsp3⟩ := Event.mk.inj (Option.some.inj hg3)
  obtain ⟨-, hs3⟩ := Kind.tensorIssue.inj hsp3
  refine .inr ⟨.cta, ⟨.async _ (.notify .load), mbarLoc L c (.rawReady b),
    ⟨rfl, o, a', ho, ⟨pc3, ?_⟩, ?_, hn⟩, hobs.1, hobs.2⟩, ?_⟩
  · exact hget3
  · rw [← hs3]
    exact hmb
  · exact Unit.Gate.scopesMeet (rawTma_sameCta hp ⟨hgl, rfl⟩ hh) _ _

include hp hX hFw hR hI hB hN in
/-- An asynchronous access of a raw byte: a gather of the TMA lane, finished at every poll of
its use. -/
private theorem wr_cls (hnu : NoUbInner L X) {b : Fin 2} {g k : Nat} {p : Part} {a : Acc} {w : Bool}
    {l : Loc} (hi : X.Intent (.async (g, k) p) a w) (hc : a.Covers l)
    (hl : ∃ c, MemRow.LocIn L c (.raw b) l) :
    w = true ∧ (∃ t, p = .write t) ∧ RawTma L X l.cta g ∧ k < (X.tr g).length ∧
      ∃ u, okPolls (mbarLoc L l.cta (.rawFree b)) ((X.tr g).take k) = u + 1 ∧
        ∀ h j pc par acq sc, RawDeq L l.cta h →
          X.get (h, j) = some ⟨pc, .wait (mbarLoc L l.cta (.rawReady b)) par true acq sc⟩ →
          okPolls (mbarLoc L l.cta (.rawReady b)) ((X.tr h).take j) = u →
          AsyncFinished L X (g, k) p (h, j) := by
  obtain ⟨c, hl⟩ := hl
  obtain rfl : l.cta = c := hl.2.1
  obtain ⟨hw, hT, hlen, x, y, j, s, al, pc, rfl, he, hmb, -, -, q, hq, u, -, -, hcnt, hpoll⟩ :=
    raw_wr hp hX hFw hN.tmaOne hnu hi hc hl
  exact ⟨hw, ⟨_, rfl⟩, hT, hlen, u, hpoll, fun h j' pc' par acq sc hh hw' hu =>
    raw_finished hp hX hFw hR hI hB hN hq hT hh he hmb hcnt hw' hu⟩

include hp hX hFw hN in
/-- Two gathers of one use covering a byte are one gather and one slot. -/
private theorem raw_ww (hnu : NoUbInner L X) {b : Fin 2} {g k g' k' : Nat} {p p' : Part}
    {a a' : Acc}
    {l : Loc} (hi : X.Intent (.async (g, k) p) a true) (hi' : X.Intent (.async (g', k') p') a' true)
    (hc : a.Covers l) (hc' : a'.Covers l) (hl : ∃ c, MemRow.LocIn L c (.raw b) l)
    (hpo : okPolls (mbarLoc L l.cta (.rawFree b)) ((X.tr g).take k) =
      okPolls (mbarLoc L l.cta (.rawFree b)) ((X.tr g').take k')) :
    g = g' ∧ k = k' ∧ p = p' := by
  obtain ⟨c, hl⟩ := hl
  obtain rfl : l.cta = c := hl.2.1
  obtain ⟨-, hT, -, x, y, j, s, al, pc, rfl, he, hmb, hsw, hlw, q, hq, u, h1, h2, hcnt, hpoll⟩ :=
    raw_wr hp hX hFw hN.tmaOne hnu hi hc hl
  obtain ⟨-, hT', -, x', y', j', s', al', pc', rfl, he', hmb', -, hlw', q', hq', u', h1', h2',
    hcnt', hpoll'⟩ := raw_wr hp hX hFw hN.tmaOne hnu hi' hc' hl
  obtain rfl : g = g' := hT.2.trans hT'.2.symm
  obtain rfl : u = u' := by omega
  obtain rfl : q = q' := by omega
  have hk : k = k' := nthEv_unique (p := issuesTo (mbarLoc L l.cta (.rawReady b))) he
    (by rw [issuesTo_tensorIssue]; simpa using hmb) he'
    (by rw [issuesTo_tensorIssue]; simpa using hmb') (hcnt.trans hcnt'.symm)
  subst hk
  rw [he] at he'
  obtain ⟨-, hsp⟩ := Event.mk.inj (Option.some.inj he')
  obtain ⟨-, rfl⟩ := Kind.tensorIssue.inj hsp
  obtain ⟨rfl, rfl, rfl⟩ := TensorCopy.writeLoc_none_inj hsw hlw hlw'
  exact ⟨rfl, rfl, rfl⟩

include hX hR hN in
/-- A dequant lane's arrival on `rawFree b` follows more polls of `rawReady b` than arrivals. -/
private theorem arr_cls {b : Fin 2} {h ia pc tx cnt : Nat} {sc : MbarScope} {l : Loc}
    (hh : RawDeq L l.cta h)
    (he : X.get (h, ia) = some ⟨pc, .arrive (mbarLoc L l.cta (.rawFree b)) tx cnt true sc⟩) :
    arrivals (mbarLoc L l.cta (.rawFree b)) ((X.tr h).take ia) <
      okPolls (mbarLoc L l.cta (.rawReady b)) ((X.tr h).take ia) := by
  obtain ⟨-, y, rfl⟩ := hh
  rcases rawFree_use hR (V5.Frame.lt_of_get hX he) he rfl with ⟨n, hk⟩ | ⟨-, -, -, ⟨_, hk⟩⟩ |
    ⟨-, -, hk⟩
  · cases hk
  · cases hk
  · simp only [MbarRow.Arrive, Kind.arrive.injEq] at hk
    obtain ⟨-, rfl, rfl, -, rfl⟩ := hk
    exact hN.deqArr he

include hp hX hFw in
/-- A dequant lane's read before its arrival on `rawFree b` is before its proxy fence. -/
private theorem fence_cls {b : Fin 2} {h j ia pc tx cnt : Nat} {a : Acc} {sc : MbarScope}
    {l : Loc} (hh : RawDeq L l.cta h) (hacc : X.Access (h, j) a false) (hj : j ≤ ia)
    (he : X.get (h, ia) = some ⟨pc, .arrive (mbarLoc L l.cta (.rawFree b)) tx cnt true sc⟩) :
    ∃ jf, j < jf ∧ jf < ia ∧ X.IsProxyFence (h, jf) (.async (some (.shared .cta))) none := by
  have hw : 8 ≤ warp L h ∧ warp L h < 12 := by
    obtain ⟨-, y, rfl⟩ := hh
    have := y.isLt
    simp only [warp, tidOf_x_eq hp, deqLane, hp.block]
    omega
  obtain ⟨jf, rfl, hfe, pc', l', tx', cnt', rel', sc', hjf⟩ :=
    dequant_freeFence hp hX hFw hw he
  rcases Nat.lt_or_ge j jf with hlt | hge
  · exact ⟨jf, hlt, by omega, hfe⟩
  exfalso
  obtain ⟨ev, hev, hk, -⟩ := access_event hacc
  have hj3 : j = jf ∨ j = jf + 1 ∨ j = jf + 2 := by omega
  rcases hj3 with rfl | rfl | rfl
  · obtain ⟨pcf, hf⟩ := hfe
    rw [hf] at hev
    cases hev
    rcases hk with ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, _, hk⟩ <;> cases hk
  · rw [hjf] at hev
    cases hev
    rcases hk with ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, _, hk⟩ <;> cases hk
  · rw [he] at hev
    cases hev
    rcases hk with ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, _, hk⟩ <;> cases hk

include hp hX hFw hR hI hB hN in
/-- **The raw tiles' ring facts**: the producers are the TMA lane's gathers, the consumers the
dequant lanes (`AsyncRing`). -/
theorem raw_ring (hnu : NoUbInner L X) (b : Fin 2) :
    AsyncRing L X (fun l => ∃ c, MemRow.LocIn L c (.raw b) l)
      (fun l => mbarLoc L l.cta (.rawReady b)) (fun l => mbarLoc L l.cta (.rawFree b))
      (fun l => RawTma L X l.cta) (fun l => RawDeq L l.cta) where
  hE := fun l ⟨c, hl⟩ => by
    obtain rfl : l.cta = c := hl.2.1
    exact rawFree_handoff hp hX hFw hR hI hB hN _ b
  hcta := fun l g ⟨c, hl⟩ h => by
    obtain rfl : l.cta = c := hl.2.1
    rcases h with h | h
    · exact ⟨h.1, hl.1, (rawTma_cta hp h).symm⟩
    · exact ⟨h.1, hl.1, (rawDeq_cta hp h).symm⟩
  hcons := fun l g ⟨c, hl⟩ h => by
    obtain rfl : l.cta = c := hl.2.1
    exact rawTma_deq hp h
  hrd := fun _ _ _ _ _ hi hc hl => rd_cls hp hX hFw hi hc hl
  hwr := fun _ _ _ _ _ _ hi hc hl => wr_cls hp hX hFw hR hI hB hN hnu hi hc hl
  hww := fun _ _ _ _ _ _ _ _ _ hi hi' hc hc' hl hpo => raw_ww hp hX hFw hN hnu hi hi' hc hc' hl hpo
  harr := fun l _ _ _ _ _ _ hl hh he => arr_cls hX hR hN hh he
  hfence := fun l _ _ _ _ _ _ _ _ hl hh hacc hj he => fence_cls hp hX hFw hh hacc hj he

include hp hX hFw hR hI hB hN in
/-- **The raw tiles are ordered.** -/
theorem raw_ordered (hnu : ¬ HasUb X) (b : Fin 2) : RegionOrdered L X (.raw b) :=
  ring_async_ordered (raw_ring hp hX hFw hR hI hB hN hnu b)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

section

public section

/-! # The dequantized buffer's ring: what its waits observe

Slot `s` of the dequantized buffer of CTA `c` is a slot of a one-CTA ring of kinds
(`MbarRing.KRing`, library pattern `KindRing`, as the K/V ring of `TmlFa4Fwd`): full barrier
`dequantReady s` (`dequantReady_obj`, 128 kinds: the dequant lanes' unit arrivals), empty barrier
`svDone s` (`svDone_obj`, a commit object: the notification of the MMA lane's commit), 128
producers (the dequant lanes, `deqLane`) and one consumer (the CTA's MMA lane). A dequant lane's
arrival of use `u` follows `u + 1` successful polls of `svDone s` (`dequant_readyArr`, proved by
lane D), the MMA lane's commit of use `u` follows `u + 1` successful polls of `dequantReady s`
(`DequantInputs.mmaSvArr`, lane B). Then:

* `dqReach`: the reuse paths of `dequantReady s` as the MMA lane polls it (`KRing.reachF`);
* `dequantReady_short`: when the final phase has the parity of the MMA lane's next poll, it is
  the lane's successful polls, and some dequant lane has made no more arrivals than that, when no
  record of the object faults (`Unit.Obj.reach_short`). -/

/-! # The dequantized buffer's ready barrier as an object

From `mbar_use` and the rows only. `dequantReady s` of CTA `c` is named by the startup's
initialization (count 128), the 128 dequant lanes' unit arrivals at pc 3597 and the MMA lane's
polls at pc 2012 with the parity of its earlier successful polls (`dequantReady_use`). It is a
`MbarRing.Unit.Obj` of the dequant lanes `deqLane L c b`, polled with offset 0
(`dequantReady_obj`; library pattern `UnitObject`).

**Observe / Lag** (not here): the reuse of slot `s` is gated not by a barrier of its own but by
`svDone s` (the dequant lanes wait at 2684 for the PV GEMM that read the buffer), so its observes
relation is a `Unit.Gate` (library `UnitGate`) whose `gate` field is the path from the MMA lane's
poll of use `u` through its commit to `svDone s` to the dequant lanes' poll at 2684 and their
arrival of use `u + 1`: inputs of lanes B (the MMA lane's commit to `svDone` of use `u` follows its
poll of `dequantReady` of use `u`) and D (the arrival of use `u + 1` follows the poll of `svDone`
of use `u`), with `svDone_obj`'s observes. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The uses of `dequantReady s` of CTA `c`**: the initialization, the MMA lane's poll with the
parity of its earlier successful polls, or a dequant lane's unit arrival. -/
theorem dequantReady_use (hR : MbarRows P L X) {c g k : Nat} {s : Fin 2} {e : Event}
    (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hm : MbarRow.Names e (mbarLoc L c (.dequantReady s))) :
    (∃ n, e.kind = .mbInit (mbarLoc L c (.dequantReady s)) n) ∨
      (MmaOn L g e.pc ∧ g / L.block = c ∧ MbarRow.Wait e (mbarLoc L c (.dequantReady s))
        (okPolls (mbarLoc L c (.dequantReady s)) ((X.tr g).take k) % 2)) ∨
      MbarRow.DequantAt L g e.pc ∧ g / L.block = c ∧
        MbarRow.Arrive e (mbarLoc L c (.dequantReady s)) 0 := by
  rcases mbar_use hR hg he hm with ⟨-, ⟨-, j, -, -, hk⟩⟩ | ⟨-, h⟩ | ⟨hw, h⟩ | ⟨-, h⟩ |
    ⟨-, h⟩ | ⟨hw, h⟩
  · exact .inl ⟨_, hk⟩
  · cases h with
    | lastStore _ hl _ | coordReady _ hl _ | qkDone _ hl _ | coordFree _ hl _ | soReady _ hl _
    | svDone _ hl _ => nomatch (fam_eq hl).2
  · cases h with
    | qLoad _ hl _ | qArrive _ hl _ | qWait _ hl _ _ | qCommit _ hl _ | qCopyWait _ hl _ _
    | qkCommit _ hl _ | soWait _ hl _ | svCommit _ hl _ => nomatch (fam_eq hl).2
    | kvWait hpc hl hk => exact .inr (.inl ⟨⟨hw, by omega⟩, (fam_eq hl).1.symm, hk⟩)
  · cases h with
    | qWait _ hl _ _ | lastWait _ hl _ _ | coordWait _ hl _ | freeWait _ hl _ | rawLoad _ hl _
    | rawArrive _ hl _ | coordFree _ hl _ => nomatch (fam_eq hl).2
  · cases h with
    | freeWait _ hl _ | readyArrive _ hl _ => nomatch (fam_eq hl).2
  · cases h with
    | qWait _ hl _ _ | rawWait _ hl _ | svWait _ hl _ | freeArrive _ hl _ =>
      nomatch (fam_eq hl).2
    | readyArrive _ hl hk => exact .inr (.inr ⟨hw, (fam_eq hl).1.symm, hk⟩)

/-- **`dequantReady s` of CTA `c` is a unit object of the CTA's 128 dequant lanes**, polled with
offset 0. -/
theorem dequantReady_obj (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (c : Nat) (s : Fin 2) :
    Unit.Obj X (mbarLoc L c (.dequantReady s)) 128 (deqLane L c) 0 :=
  unit_of_uses hX hR (by decide) (deqLane_inj L c) (Nat.zero_le _)
    (initFirst hp hX hFw hR hI hB c (.dequantReady s)) fun he hm => by
    rcases dequantReady_use hR (V5.Frame.lt_of_get hX he) he hm with hk | ⟨-, -, hk⟩ |
      ⟨hw, hc, hk⟩
    · exact .inl hk
    · exact .inr (.inl ⟨_, hk, by omega⟩)
    · obtain ⟨b, hb⟩ := deq_lane hp hw
      rw [hc] at hb
      exact .inr (.inr ⟨⟨b, hb⟩, hk⟩)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing PTX.AsyncCopy

noncomputable section
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The dequantized buffer ring's input** (lane B): the MMA lane's commit to `svDone s`
follows more successful polls of `dequantReady s` than its earlier commits to `svDone s`. -/
structure DequantInputs (L : Launch) (X : Execution) : Prop where
  /-- (lane B) The MMA lane's commit of use `u` to `svDone s` follows `u + 1` successful polls
  of `dequantReady s`. -/
  mmaSvArr : ∀ {c i pc : Nat} {s : Fin 2} {sp : TcCommit.Spec},
    X.get (mmaLane L X c, i) = some ⟨pc, .tc (.commit sp)⟩ →
    sp.mbar = mbarLoc L c (.svDone s) →
    ((X.tr (mmaLane L X c)).take i).countP (commitsTo (mbarLoc L c (.svDone s))) <
      okPolls (mbarLoc L c (.dequantReady s)) ((X.tr (mmaLane L X c)).take i)

/-- A dequant lane is in warps 8 to 11. -/
theorem deqLane_warp (hp : Pre P L m) (c : Nat) (a : Fin 128) :
    8 ≤ MbarRow.warp L (deqLane L c a) ∧ MbarRow.warp L (deqLane L c a) < 12 := by
  have ha := a.isLt
  simp only [MbarRow.warp, deqLane, tidOf_x_eq hp, hp.block]
  omega

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X)
include hp hX hFw hR hI hB hN

/-- **Slot `s` of the dequantized buffer ring of CTA `c`** as a ring of kinds. -/
@[expose]
def dqSlot (c : Nat) (s : Fin 2) : KRing L kernel X 128 1 128 :=
  have O := dequantReady_obj hp hX hFw hR hI hB c s
  have N := svDone_obj hp hX hFw hR hI hB (mmaOne hp hX hFw) c s
  { F := mbarLoc L c (.dequantReady s)
    E := mbarLoc L c (.svDone s)
    prod := deqLane L c
    cons := fun _ => mmaLane L X c
    ownF := id
    opF := Unit.it X (mbarLoc L c (.dequantReady s)) (deqLane L c)
    itF := Unit.itRef X (mbarLoc L c (.dequantReady s)) (deqLane L c)
    cm := fun _ t => (mmaLane L X c,
      Notify.cm X (mmaLane L X c) (mbarLoc L c (.svDone s)) t)
    note := fun _ t => Notify.it X (mbarLoc L c (.svDone s)) (mmaLane L X c)
      (mbarLoc L c (.svDone s)) t
    SF := Unit.S X (mbarLoc L c (.dequantReady s)) (deqLane L c)
    SE := Notify.S X (mbarLoc L c (.svDone s)) (mmaLane L X c) (mbarLoc L c (.svDone s))
    cover := fun a => ⟨a, rfl⟩
    cF := O.counted
    cE :=
      { record := fun x hx => by
          obtain ⟨⟨k, r, hk, hid, hf, ha⟩, -⟩ := N.S_rec hx
          exact ⟨k, r, hk, hid, hf, by rw [ha]; trivial⟩
        init := ⟨1, N.init⟩
        noInval := N.noInval }
    spins := fun _ _ _ _ _ _ he => poll_canonical hX he
    parF := fun _ _ _ _ _ _ he => O.parity he
    parE := fun a _ _ _ _ _ he => N.parityOf (by have := deqLane_warp hp c a; omega) he
    fullF := fun _ _ hj => O.card_phase hX (Nat.zero_le _) hj
    fullE := fun a _ hn hj => N.card_phase hX hn hj (by have := deqLane_warp hp c a; omega)
    polF := fun _ hx => O.pol (fun h => dequant_readyArr hp hX hFw (deqLane_warp hp c _) h) hx
    polE := fun y hy => by
      obtain ⟨-, pc, sp, hget, hb, -, hcnt⟩ := N.S_rec hy
      refine ⟨_, rfl, len_of_get hget, ?_⟩
      have h1 := hN.mmaSvArr hget hb
      rw [hcnt] at h1
      exact h1
    issueF := fun _ _ => .refl
    issueE := fun y hy => by
      obtain ⟨⟨k, r, hk, hid, -, -⟩, pc, sp, hget, -⟩ := N.S_rec hy
      obtain ⟨-, -, -, -, hr⟩ := Reach.notify_rec hX (List.mem_of_getElem? hk) hid
      exact .single (Reach.commit_notify hget hr) }

/-- **The reuse paths of `dequantReady s`** as the MMA lane polls it: a dequant lane's arrival of
use `t` follows the MMA lane's successful polls for the uses before `t`. -/
theorem dqReach (c : Nat) (s : Fin 2) :
    Unit.Reach L kernel Assumptions.all X (mbarLoc L c (.dequantReady s)) 128 (deqLane L c) 0
      (mmaLane L X c) :=
  fun _ hx _ hj => (dqSlot hp hX hFw hR hI hB hN c s).reachF hX hx 0 hj

/-- **A blocked MMA lane at `dequantReady s` is one use ahead and some dequant lane is short**:
when the final phase has the parity of the lane's successful polls, it is that count, and a dequant
lane has made no more arrivals than it, when no record of the object faults. -/
theorem dequantReady_short (c : Nat) (s : Fin 2)
    (hff : ∀ r ∈ X.objects (mbarLoc L c (.dequantReady s)), r.fault = none)
    {st : MBarrier.State}
    (hst : MBarrier.stateBefore (X.objects (mbarLoc L c (.dequantReady s)))
      (X.objects (mbarLoc L c (.dequantReady s))).length = some st)
    (hpar : st.phase % 2 =
      okPolls (mbarLoc L c (.dequantReady s)) (X.tr (mmaLane L X c)) % 2) :
    st.phase = okPolls (mbarLoc L c (.dequantReady s)) (X.tr (mmaLane L X c)) ∧
      ∃ a, arrivals (mbarLoc L c (.dequantReady s)) (X.tr (deqLane L c a)) ≤ st.phase := by
  obtain ⟨h1, h2⟩ := (dequantReady_obj hp hX hFw hR hI hB c s).reach_short hX
    (dqReach hp hX hFw hR hI hB hN c s) hff hst (Nat.zero_le _) (by simpa using hpar)
  exact ⟨by simpa using h1, h2⟩

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # What the dequantized buffer ring's waits observe

* `dequantReady_observes`: a successful poll of `dequantReady s` of CTA `c` with `u` earlier ones
  is the MMA lane's, and it observes every dequant lane's arrival of use `u` on it
  (`KRing.full_observes` of `dqSlot`, `Unit.Obj.wait_obs`);
* `svDone_observes`: a dequant lane's successful poll of `svDone s` with `u + 1` earlier ones
  observes the notification of the MMA lane's commit with `u` earlier commits to it
  (`Notify.Obj.observes`, the reuse paths from `KRing.reachE`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing PTX.AsyncCopy

noncomputable section
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X)
include hp hX hFw hR hI hB hN

/-- **The ready wait observes the block.** A successful poll of `dequantReady s` of CTA `c` with
`u` earlier ones is the MMA lane's, and it observes every dequant lane's arrival of use `u`. -/
theorem dequantReady_observes {c : Nat} {s : Fin 2} {h j pc p : Nat} {acq : Bool} {sc : MbarScope}
    (he : X.get (h, j) = some ⟨pc, .wait (mbarLoc L c (.dequantReady s)) p true acq sc⟩) :
    h = mmaLane L X c ∧ ∀ a : Fin 128, ∃ i pc' sc', X.get (deqLane L c a, i) =
        some ⟨pc', .arrive (mbarLoc L c (.dequantReady s)) 0 1 true sc'⟩ ∧
      arrivals (mbarLoc L c (.dequantReady s)) ((X.tr (deqLane L c a)).take i) =
        okPolls (mbarLoc L c (.dequantReady s)) ((X.tr h).take j) ∧
      WaitObserves X (.thread (deqLane L c a, i)) (h, j) (mbarLoc L c (.dequantReady s)) acq
        sc := by
  have hh : h = mmaLane L X c := by
    rcases dequantReady_use hR (V5.Frame.lt_of_get hX he) he rfl with ⟨n, hk⟩ | ⟨hon, hc, -⟩ |
      ⟨-, -, hk⟩
    · cases hk
    · have := laneOn_eq (mmaOne hp hX hFw) he (notUb_of_kind (mbar_kind hX hR he rfl)) hon
      rwa [hc] at this
    · cases hk
  subst hh
  have O := dequantReady_obj hp hX hFw hR hI hB c s
  have hu := PairTmaRing.okPolls_lt_of_get he
  refine ⟨rfl, fun a => ?_⟩
  obtain ⟨hS, hub⟩ := (dqSlot hp hX hFw hR hI hB hN c s).full_observes hX
    (b := 0) hu ⟨a.val, a.isLt⟩
  have hub' : MBarrier.UpdateBeforeWait (X.objects (mbarLoc L c (.dequantReady s)))
      (.thread (Unit.it X (mbarLoc L c (.dequantReady s)) (deqLane L c) a
        (okPolls (mbarLoc L c (.dequantReady s)) ((X.tr (mmaLane L X c)).take j))))
      (.thread (mmaLane L X c, Poll.nth X (mbarLoc L c (.dequantReady s)) (mmaLane L X c)
        (okPolls (mbarLoc L c (.dequantReady s)) ((X.tr (mmaLane L X c)).take j)))) := hub
  rw [Poll.nth_eq he] at hub'
  exact O.wait_obs hS he hub'

/-- **The reuse paths of `svDone s`** as dequant lane `a` polls it (`KRing.reachE`). -/
theorem svDone_reach (c : Nat) (s : Fin 2) (a : Fin 128) :
    Notify.Reach L kernel Assumptions.all X (mbarLoc L c (.svDone s)) (mmaLane L X c)
      (mbarLoc L c (.svDone s)) 1 (deqLane L c a) :=
  fun _ hx _ hj => (dqSlot hp hX hFw hR hI hB hN c s).reachE hX hx a (by omega) (by omega)

/-- **The free wait observes the commit.** A dequant lane's successful poll of `svDone s` with
`u + 1` earlier ones observes the notification of the MMA lane's commit with `u` earlier commits
to it. -/
theorem svDone_observes {c : Nat} {s : Fin 2} {a : Fin 128} {j pc p u : Nat} {acq : Bool}
    {sc : MbarScope}
    (he : X.get (deqLane L c a, j) = some ⟨pc, .wait (mbarLoc L c (.svDone s)) p true acq sc⟩)
    (hq : okPolls (mbarLoc L c (.svDone s)) ((X.tr (deqLane L c a)).take j) = u + 1) :
    ∃ i pc' sp rank, X.get (mmaLane L X c, i) = some ⟨pc', .tc (.commit sp)⟩ ∧
      sp.mbar = mbarLoc L c (.svDone s) ∧
      TcCommit.target sp rank = some (mbarLoc L c (.svDone s)) ∧
      ((X.tr (mmaLane L X c)).take i).countP (commitsTo (mbarLoc L c (.svDone s))) = u ∧
      rank ∈ X.tcNotified (mmaLane L X c, i) ∧
      WaitObserves X (.async (mmaLane L X c, i) (.tcNotify rank)) (deqLane L c a, j)
        (mbarLoc L c (.svDone s)) acq sc :=
  (svDone_obj hp hX hFw hR hI hB (mmaOne hp hX hFw) c s).observes hX
    (svDone_reach hp hX hFw hR hI hB hN c s a) he hq (by have := deqLane_warp hp c a; omega)

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Warpgroup 0's last wait on `svDone` observes the last commit

Warpgroup 0's one poll of `svDone s` after its last block has the parity of that block's use `u`
(`p % 2 = u % 2`); the parity alone leaves the alias of the commits `u - 2, u - 4, ...`. A path
of the dependency order excludes it: a dequant lane's poll of `svDone s` for use `u` (it observes
the commit `u - 1`) precedes its store and arrival on `dequantReady s`, the MMA lane's poll of
it, the block's QK commit (`mma_qkDq`), warpgroup 0's `qkDone s` poll and its `svDone s` poll.
So the poll's record is after the lane's in the object's history (`not_before_of_reach`), the
phase it observes is above the phase of the commit `u - 1`, and with at most `u + 1` commits it
is the phase of the commit `u` (`svDone_final`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing PTX.AsyncCopy

noncomputable section
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X)
include hp hX hFw hR hI hB hN

/-- **The last poll of `svDone s` observes the notification of the commit `u`**: a poll of
warpgroup-0 lane `b` with parity `u % 2` after `u + 1` polls of `qkDone s`, the MMA lane making at
most `u + 1` commits to `svDone s`. -/
theorem svDone_final {c jw pc p u : Nat} {s : Fin 2} {b : Fin 128} {acq : Bool} {sc : MbarScope}
    (hw : X.get (wg0Lane L c b, jw) =
      some ⟨pc, .wait (mbarLoc L c (.svDone s)) p true acq sc⟩)
    (hq : okPolls (mbarLoc L c (.qkDone s)) ((X.tr (wg0Lane L c b)).take jw) = u + 1)
    (hpar : p % 2 = u % 2)
    (hmax : (X.tr (mmaLane L X c)).countP (commitsTo (mbarLoc L c (.svDone s))) ≤ u + 1) :
    ∃ i pc' sp rank, X.get (mmaLane L X c, i) = some ⟨pc', .tc (.commit sp)⟩ ∧
      sp.mbar = mbarLoc L c (.svDone s) ∧
      TcCommit.target sp rank = some (mbarLoc L c (.svDone s)) ∧
      ((X.tr (mmaLane L X c)).take i).countP (commitsTo (mbarLoc L c (.svDone s))) = u ∧
      rank ∈ X.tcNotified (mmaLane L X c, i) ∧
      WaitObserves X (.async (mmaLane L X c, i) (.tcNotify rank)) (wg0Lane L c b, jw)
        (mbarLoc L c (.svDone s)) acq sc := by
  have O := svDone_obj hp hX hFw hR hI hB (mmaOne hp hX hFw) c s
  obtain ⟨k, r, st, hr, hid, -, hwt, hst, hpp, hcomp⟩ := O.wait_rec hX hw
  have hlen : k ≤ (X.objects (mbarLoc L c (.svDone s))).length :=
    (List.getElem?_eq_some_iff.mp hr).1.le
  -- the observed phase holds no commit below `u`
  have hlow : 0 < st.phase ∧ ∀ x ∈ Notify.S X (mbarLoc L c (.svDone s)) (mmaLane L X c)
      (mbarLoc L c (.svDone s)), Notify.ph X (mbarLoc L c (.svDone s)) (mmaLane L X c)
        (mbarLoc L c (.svDone s)) x = st.phase - 1 → u ≤ x.2 := by
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · exact ⟨by omega, fun _ _ _ => Nat.zero_le _⟩
    obtain ⟨jq, pcq, pq, acqq, scq, hjq, hgq, hqq⟩ := UnitHandoff.exists_poll (c := u) hq.ge
    obtain ⟨ic, pci, spq, rankq, hgc, hmq, htq, hcq, hWq⟩ :=
      (qkDone_obj hp hX hFw hR hI hB (mmaOne hp hX hFw) c s).observes_witness hX
        (qkReach hp hX hFw hR hI hB c s b) hgq (by simpa using hqq)
    have hlt := mma_qkDq hp hX hFw (mma_commit_warp hp hX hFw hgc) hgc hmq
    rw [hcq] at hlt
    let D := dqSlot hp hX hFw hR hI hB hN c s
    let RR := D.ring hX
    have hil : ic < (X.tr (mmaLane L X c)).length := (List.getElem?_eq_some_iff.mp hgc).1
    let a0 : Fin 128 := ⟨0, by decide⟩
    obtain ⟨hPres, hPath⟩ := RR.reach_consumer_op hX.depAcyclic a0 (b := (0 : Fin 1)) (t := u)
      (op := (mmaLane L X c, ic)) (fun j hj => Poll.guard D.spins hil (Nat.lt_of_le_of_lt hj hlt))
      hu le_rfl
    have hpd : u < okPolls (mbarLoc L c (.svDone s)) (X.tr (deqLane L c a0)) :=
      Poll.nth_present.mp hPres
    have hsel : 4 ≤ MbarRow.warp L (deqLane L c a0) := by have := deqLane_warp hp c a0; omega
    obtain ⟨kd, wd, std, hkd, hidd, -, -, hstd, hposd, -, hoo⟩ := O.poll_obs hX hu hpd hsel
    obtain ⟨pcd, pd, acqd, scd, hgd, hcd⟩ := Poll.nth_spec hpd
    obtain ⟨kd', rd, std', hkd', hidd', -, -, hstd', hppd, -⟩ := O.wait_rec hX hgd
    obtain rfl : kd = kd' := ObjectInit.checked_record_index_eq (X.objects_checked hX _) hkd hkd'
      (hidd.trans hidd'.symm)
    obtain rfl : std = std' := Option.some.inj (hstd.symm.trans hstd')
    have hpard := O.parityOf hsel hgd
    rw [hcd] at hpard
    have hIss : DepStep L kernel X (.thread (mmaLane L X c, ic), false)
        (.async (mmaLane L X c, ic) (.tcNotify rankq), false) :=
      DepStep.issue ⟨_, hgc⟩ (Witness.waitObserves_tcNotify hWq hgq).1 (fun _ h => by cases h)
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    have hjwl : jw < (X.tr (wg0Lane L c b)).length := (List.getElem?_eq_some_iff.mp hw).1
    have hRes : Resumes kernel X (wg0Lane L c b, jq) (wg0Lane L c b, jw) := by
      have h := Poll.guard (K := kernel) (X := X) (fun _ _ _ _ _ _ he => poll_canonical hX he)
        hjwl (n := u) (m := mbarLoc L c (.qkDone s)) (by omega)
      rwa [show Poll.nth X (mbarLoc L c (.qkDone s)) (wg0Lane L c b) u = jq by
        rw [← hqq]; exact Poll.nth_eq hgq] at h
    have hdep := ((hPath.tail hIss).tail (DepStep.of_witness L hWq)).tail
      (DepStep.of_resumes L hRes)
    have hBefore := MbarRing.Round.Slot.not_before_of_reach
      (m := mbarLoc L c (.svDone s)) hX hdep
    have hIdx : kd ≤ k := by
      by_contra hlt'
      exact hBefore ⟨k, kd, r, wd, hr, hid, hkd, hidd, Nat.lt_of_not_le hlt'⟩
    obtain ⟨adv, hAdv, hLe⟩ := (X.objects_checked hX _).phase_mono O.noInval hIdx hlen hstd
    obtain rfl : adv = st := (Option.some.inj (hAdv.symm.trans hst))
    have hlts : std.phase < adv.phase := by omega
    refine ⟨by omega, fun x hx hph => ?_⟩
    by_contra hlx
    have hlx : x.2 + 1 ≤ u := by omega
    obtain ⟨-, hphx⟩ := (RR.content_empty hX.depAcyclic (a := a0) (n := x.2)
      (by
        rcases Nat.lt_or_eq_of_le hlx with h | h
        · exact (RR.ltE a0 (x.2 + 1) u (by omega) h hPres).1
        · rw [h]; exact hPres)).2 (0 : Fin 1)
    have hoe : RR.oE a0 (x.2 + 1) ≤ RR.oE a0 u := by
      rcases Nat.lt_or_eq_of_le hlx with h | h
      · exact (RR.ltE a0 (x.2 + 1) u (by omega) h hPres).2.le
      · rw [h]
    have hxe : Notify.ph X (mbarLoc L c (.svDone s)) (mmaLane L X c) (mbarLoc L c (.svDone s)) x =
        RR.phE a0 (0, x.2) := rfl
    have hou : RR.oE a0 u = std.phase - 1 := hoo
    omega
  obtain ⟨hpos, hge⟩ := hlow
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (O.card_of_state hX hlen hst hpos)
  obtain ⟨hxS, hxp⟩ := Finset.mem_filter.mp hx
  obtain ⟨-, pcx, sp, hget, hm0, ht, hcnt⟩ := O.S_rec hxS
  have hle : x.2 ≤ u := by
    have h1 := V5.Core.countP_take_succ (p := commitsTo (mbarLoc L c (.svDone s))) hget
      (by simp [commitsTo, hm0])
    have h2 := (List.take_sublist (Notify.cm X (mmaLane L X c) (mbarLoc L c (.svDone s)) x.2 + 1)
      (X.tr (mmaLane L X c))).countP_le (p := commitsTo (mbarLoc L c (.svDone s)))
    omega
  have hxu : x.2 = u := le_antisymm hle (hge x hxS hxp)
  have hcomp' : r.reply.completed = some (st.phase - 1) := by
    simp only [hcomp, hpos, ↓reduceIte]
  have hWit := O.wait_witness hX hxS hr hid hwt hcomp' hxp
  obtain ⟨hrank, hwo⟩ := Witness.waitObserves_tcNotify hWit hw
  exact ⟨_, pcx, sp, _, hget, hm0, ht, hcnt.trans hxu, hrank, hwo⟩

/-- **A warpgroup-0 poll at pc 1184 observes the MMA lane's last commit**: the poll (of a lane
of warpgroup 0, pc 1184, on `svDone s` of CTA `c`) is on the slot of the CTA's last block and
observes the notification of the lane's commit with `(R - 1) / 2` earlier ones to it. -/
theorem svDone_last {c y jw p : Nat} {s : Fin 2} {acq : Bool} {sc : MbarScope}
    (hy : MbarRow.warp L y < 4)
    (he : X.get (y, jw) = some ⟨1184, .wait (mbarLoc L c (.svDone s)) p true acq sc⟩) :
    s = MbarRow.slot2 (blocksOf P L c - 1) ∧ ∃ ic pci spi rank,
      X.get (mmaLane L X c, ic) = some ⟨pci, .tc (.commit spi)⟩ ∧
      spi.mbar = mbarLoc L c (.svDone s) ∧
      TcCommit.target spi rank = some (mbarLoc L c (.svDone s)) ∧
      ((X.tr (mmaLane L X c)).take ic).countP (commitsTo (mbarLoc L c (.svDone s))) =
        (blocksOf P L c - 1) / 2 ∧
      rank ∈ X.tcNotified (mmaLane L X c, ic) ∧
      WaitObserves X (.async (mmaLane L X c, ic) (.tcNotify rank)) (y, jw)
        (mbarLoc L c (.svDone s)) acq sc := by
  obtain ⟨hc, hs, hpar, hq, -⟩ := wg0_svPoll hp hX hFw he
  obtain ⟨b, hb⟩ := wg0_lane hp (g := y) (pc := 1184) ⟨hy, by omega, by omega⟩
  rw [hc] at hb
  subst hb hs
  have hmax : (X.tr (mmaLane L X c)).countP
      (commitsTo (mbarLoc L c (.svDone (MbarRow.slot2 (blocksOf P L c - 1))))) ≤
        (blocksOf P L c - 1) / 2 + 1 := by
    refine (mma_svCommits_le hp hX hFw (y := mmaLane L X c) c _).trans ?_
    simp only [MbarRow.slot2, V5.ringUses]
    omega
  obtain ⟨ic, pci, spi, rank, hgc, hmi, hti, hci, hrk, hobs⟩ :=
    svDone_final hp hX hFw hR hI hB hN he hq hpar hmax
  exact ⟨rfl, ic, pci, spi, rank, hgc, hmi, hti, hci, hrk, hobs⟩

/-- **Every MMA and copy of the MMA lane is done at warpgroup 0's poll at pc 1184**: the poll
(of a lane of warpgroup 0, pc 1184, on `svDone s` of CTA `c`) observes the notification of the
lane's last commit to it, which tracks every MMA and copy before it (`mma_asyncSv`). -/
theorem svDone_done {c y jw pc0 i0 : Nat} {s : Fin 2} {p : Nat} {sc : MbarScope}
    {k : TcKind} (hy : MbarRow.warp L y < 4) (hmc : mmaLane L X c / L.block = c)
    (he : X.get (y, jw) = some ⟨1184, .wait (mbarLoc L c (.svDone s)) p true true sc⟩)
    (hg0 : X.get (mmaLane L X c, i0) = some ⟨pc0, .tc k⟩)
    (hat : MbarRow.MmaAt L (mmaLane L X c) pc0) (h1853 : 1853 < pc0)
    (hk : (∃ b sp acc mask, k = .mma b sp acc mask) ∨ ∃ cs, k = .cp cs) :
    AsyncObserved X (mmaLane L X c, i0) .mmaDone (y, jw) true sc ∧
      X.AsyncPresent (mmaLane L X c, i0) .mmaDone := by
  obtain ⟨hs, ic, pci, spi, rank, hgc, hmi, hti, hci, hrk, hobs⟩ :=
    svDone_last hp hX hFw hR hI hB hN hy he
  subst hs
  have hle := mma_asyncSv hp hX hFw (y := mmaLane L X c) hg0 hat h1853
    (by rcases hk with ⟨b', sp', a', m', h⟩ | ⟨cs, h⟩ <;> subst h <;> simp)
  rw [hmc] at hle
  have hlt : i0 < ic := by
    by_contra hge
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge) with h1 | rfl
    · have e1 := V5.Core.countP_take_succ (p := commitsTo (mbarLoc L c (.svDone
        (MbarRow.slot2 (blocksOf P L c - 1))))) hgc (by simp [commitsTo, hmi])
      have e2 := V5.Core.countP_take_mono (commitsTo (mbarLoc L c (.svDone
        (MbarRow.slot2 (blocksOf P L c - 1))))) (X.tr (mmaLane L X c)) (show ic + 1 ≤ i0 by omega)
      omega
    · rw [hg0] at hgc
      simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq] at hgc
      obtain ⟨-, rfl⟩ := hgc
      rcases hk with ⟨_, _, _, _, h⟩ | ⟨_, h⟩ <;> cases h
  have htr : TracksMma X (mmaLane L X c, i0) (mmaLane L X c, ic) := by
    refine ⟨rfl, hlt, ?_, spi, pci, hgc⟩
    rcases hk with ⟨b', sp', a', m', h⟩ | ⟨cs, h⟩ <;> subst h
    · exact .inl ⟨b', sp', a', m', pc0, hg0⟩
    · exact .inr (.inl ⟨cs, pc0, hg0⟩)
  exact ⟨⟨_, _, ⟨(mmaLane L X c, ic), spi, rank, rfl, htr, ⟨pci, hgc⟩, hti, hrk⟩, hobs⟩,
    (hX.tcCommit _ rank hrk).2 _ htr⟩

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The dequantized buffer's progress row (`dequant_ready`, wait at 2012)

The MMA lane waits at pc 2012 on `dequantReady j` of its CTA. On the glued time table (stride
128, `Lib/Slots.lean`) block `r` of slot `j = r % 2` is filled by the 128 dequant lanes' arrivals
at `drArr r` and awaited by the MMA lane at `drWait r` (`dr_lt`). The schedule
(`dequantReady_lag`, `VProgress.LagN`): `τ u = drArr (2 u + j) + 1`, `δ = 0`, producers the dequant
lanes short of the CTA's uses of the slot, consumers the lanes whose next event is the wait,
`U` the CTA's uses of the slot `ringUses 2 j R`, counted events the arrivals.

At a blocked poll the final phase is the MMA lane's successful polls and some dequant lane has
made no more arrivals (`dequantReady_short`); that lane is short of the uses the waiter still
needs, so `LagN.blk` makes it a blocker (`dequantReady_blk`).

**The time facts (`DrTime`, for the CTA's block count `blocksOf P L c`):** the MMA lane at its
wait has an event after barrier 0 at an MMA pc (so it is its CTA's MMA lane), polls a use below
`ringUses 2 j (blocksOf P L c)`, and is no earlier than `drWait` of the block it waits for
(`mmaWait`, `mma_drWait`); a dequant lane short of its uses of the slot is no later than `drArr`
of its next use (`deqEarly`, `deq_drEarly`), and one that exited has made all of them
(`deqExit`, `deq_drExit`). Discharged at the top (`Top.Inputs.drTime`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The time and count facts of the dequantized buffer ring** for the CTAs' block counts
`blocksOf P L c`. -/
structure DrTime (P : Params) (L : Launch) (m : Mem0) (X : Execution) : Prop where
  /-- The MMA lane at its wait on `dequantReady j` (pc 2012): it has an event at an
  MMA pc after barrier 0, waits for a use below the CTA's uses of the slot, and is no earlier
  than the wait's slot of that use's block. -/
  mmaWait : ∀ {g c p : Nat} {j : Fin 2} {ok acq : Bool} {sc : MbarScope},
    VProgress.NextEv L kernel Assumptions.all m X g
      ⟨2012, .wait (mbarLoc L c (.dequantReady j)) p ok acq sc⟩ →
    (∃ k e, X.get (g, k) = some e ∧ (∀ f, e.kind ≠ .ub f) ∧ MmaOn L g e.pc ∧
      0 < ((X.tr g).take k).countP isBar0) ∧
    okPolls (mbarLoc L c (.dequantReady j)) (X.tr g) < ringUses 2 j.val (blocksOf P L c) ∧
    drWait (2 * okPolls (mbarLoc L c (.dequantReady j)) (X.tr g) + j.val) ≤
      V5.Progress.threadTime (timed P L) X g
  /-- A dequant lane short of the CTA's uses of slot `j` is no later than the arrival slot of its
  next use, in an execution without undefined behaviour. -/
  deqEarly : ¬ HasUb X → ∀ {c : Nat} {a : Fin 128} {j : Fin 2}, deqLane L c a < L.threads →
    arrivals (mbarLoc L c (.dequantReady j)) (X.tr (deqLane L c a)) <
      ringUses 2 j.val (blocksOf P L c) →
    V5.Progress.threadTime (timed P L) X (deqLane L c a) ≤
      drArr (2 * arrivals (mbarLoc L c (.dequantReady j)) (X.tr (deqLane L c a)) + j.val)
  /-- A dequant lane that exited has made the CTA's uses of slot `j`. -/
  deqExit : ∀ {c k pc : Nat} {a : Fin 128} {j : Fin 2},
    X.get (deqLane L c a, k) = some ⟨pc, .exit⟩ →
    ringUses 2 j.val (blocksOf P L c) ≤
      arrivals (mbarLoc L c (.dequantReady j)) (X.tr (deqLane L c a))

/-- A dequant lane of CTA `c` is in CTA `c`. -/
theorem deqLane_cta (hp : Pre P L m) (c : Nat) (a : Fin 128) : deqLane L c a / L.block = c := by
  have := a.isLt
  simp only [deqLane, hp.block]
  omega

/-- The producers of `dequantReady j` of CTA `c` while they lag: its dequant lanes short of the
uses of the slot. -/
@[expose]
def DrProd (L : Launch) (X : Execution) (R : Nat → Nat) (c : Nat) (j : Fin 2) (y : Nat) :
    Prop :=
  (∃ a, y = deqLane L c a) ∧
    arrivals (mbarLoc L c (.dequantReady j)) (X.tr y) < ringUses 2 j.val (R c)

/-- Lane `g`'s next event is the wait at 2012 on `dequantReady j` of CTA `c`. -/
@[expose]
def DrCons (L : Launch) (m : Mem0) (X : Execution) (c : Nat) (j : Fin 2) (g : Nat) : Prop :=
  ∃ p ok acq sc, VProgress.NextEv L kernel Assumptions.all m X g
    ⟨2012, .wait (mbarLoc L c (.dequantReady j)) p ok acq sc⟩

/-- **The `dequantReady` schedule** of slot `j` of CTA `c`. -/
theorem dequantReady_lag (hT : DrTime P L m X) (hub : ¬ HasUb X) (c : Nat) (j : Fin 2) :
    VProgress.LagN (timed P L) X (mbarLoc L c (.dequantReady j)) 0 (DrProd L X (blocksOf P L) c j)
      (DrCons L m X c j) (fun u => drArr (2 * u + j.val) + 1) (ringUses 2 j.val (blocksOf P L c))
      (arrivesOn (mbarLoc L c (.dequantReady j))) := by
  refine ⟨fun a b h => ?_, fun g hg => ?_, fun y hy hyt => ?_, fun y k pc hy hx => ?_,
    fun g hg => ?_⟩
  · simp only [drArr, frame, stride, loopBase, deqOff, deqArrD]
    omega
  · obtain ⟨p, ok, acq, sc, hn⟩ := hg
    obtain ⟨-, -, hw⟩ := hT.mmaWait hn
    have := dr_lt (2 * okPolls (mbarLoc L c (.dequantReady j)) (X.tr g) + j.val)
    omega
  · obtain ⟨⟨a, rfl⟩, hlt⟩ := hy
    have := hT.deqEarly hub hyt hlt
    simp only [arrivals, Nat.add_zero] at this ⊢
    omega
  · obtain ⟨⟨a, rfl⟩, -⟩ := hy
    exact hT.deqExit hx
  · obtain ⟨p, ok, acq, sc, hn⟩ := hg
    exact (hT.mmaWait hn).2.1

/-- **The MMA lane's wait on `dequantReady j` is blocked** by a lagging dequant lane, when the
object's records do not fault. -/
theorem dequantReady_blk (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (hN : DequantInputs L X) (hT : DrTime P L m X) (hub : ¬ HasUb X)
    {g q : Nat} {j : Fin 2} {sc : MbarScope}
    (hff : ∀ r ∈ X.objects (MbarRow.loc L g (.dequantReady j)), r.fault = none)
    (hq : q = okPolls (MbarRow.loc L g (.dequantReady j)) (X.tr g) % 2)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨2012, .wait (MbarRow.loc L g (.dequantReady j)) q false true sc⟩) :
    VProgress.WaitBlk (timed P L) X g (MbarRow.loc L g (.dequantReady j)) q := by
  simp only [MbarRow.loc] at hff hq hn ⊢
  obtain ⟨⟨k, e, he, hu, hon, hb0⟩, hlt, -⟩ := hT.mmaWait hn
  have hg := hn.lt
  have hy : g = mmaLane L X (g / L.block) := laneOn_eq (mmaOne hp hX hFw) he hu hon
  -- the object has its initialization record, hence a final state
  have hne := objects_ne hp hX hFw hI hg (.inl (List.getElem?_eq_some_iff.mp he).1) hb0
    (.dequantReady j)
  have O := dequantReady_obj hp hX hFw hR hI hB (g / L.block) j
  obtain ⟨st, hst⟩ := Unit.final_of_init hX O.init O.noInval hne
  refine ⟨st, hst, fun hpar => ?_⟩
  rw [hq, Nat.mod_mod] at hpar
  have hpar' : st.phase % 2 = okPolls (mbarLoc L (g / L.block) (.dequantReady j))
      (X.tr (mmaLane L X (g / L.block))) % 2 := by
    rw [← hy]
    exact hpar
  obtain ⟨hph, a, ha⟩ := dequantReady_short hp hX hFw hR hI hB hN (g / L.block) j hff hst hpar'
  rw [← hy] at hph
  have hcy := deqLane_cta hp (g / L.block) a
  have hyl : deqLane L (g / L.block) a < L.threads := by
    have := a.isLt
    have h := NamedBar.cta_thread_lt (NamedBar.cta_lt hg) (g := 256 + a.val)
      (by rw [hp.block]; omega)
    simp only [deqLane]
    omega
  have hne' : X.tr g ≠ [] := by
    intro h
    simp [Execution.get, h] at he
  exact (dequantReady_lag hT hub (g / L.block) j).blk hX hub hg ⟨_, _, _, _, hn⟩ hne'
    ⟨⟨a, rfl⟩, by omega⟩ hyl (by rw [hcy]) (by simp only [arrivals] at ha; omega)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end

section

section
-- domain: consistent
public section

/-! # The read-back of the allocation word reads `0`

`allocRead` (row `AllocRead`, from `Follow`): every launched lane's read at pc 92 reads the bytes
of `b32 0`. It sits below `Top/` so that `Top/Safe/NoUb.lean` imports it (the trap at pcs 93–95
is not reached, `Safe.noTrap`).

* A store of the CTA's word precedes the read at each of its bytes: lane 0's own store in program
  order (`rd_after_wr`), the leader's result store for another lane (`alloc_word_order` after the
  lane's request, `rd_alloc`). So the read reads no byte of the initial memory (`Hidden`).
* The byte's source is a startup store of the word (`word_intent`), whose bytes are the column of
  its allocation's record (Core's `ResultOk`, the allocation being the event before the store,
  `wr_after_alloc`), and that column is `0` (`Tmem.One.alloc_zero`: warp 0 makes every paired
  operation, `tmemOps_warp0`, and the record is the CTA's first, `first_recorded`). -/

/-! # The allocation word is ordered

The only accesses of a CTA's allocation word (`Region.tmemWord`) are the startup's
(`access_region`, `async_region`, `startup_mem`): the store of the allocated column at pc 91 and
the read-back at pc 92, both in warp 0. Given the startup's facts on the word
(`AllocWordRows`: a startup store is lane 0's and the CTA's only one, and a read-back follows its
thread's allocation request), every conflict is ordered (`tmemWord_ordered_of`):

* two stores are one (`wr_unique`);
* a store and a read of one thread are in program order (`same_thread`); a read of lane 0 is the
  storing thread's (`sameWarp_leader_eq`);
* the store and a read of another lane: Core's allocation-result order (`alloc_word_order`): the
  leader's result store, which is the CTA's store, precedes the read. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The startup's facts on the allocation word**: a startup store is lane 0's and the only one
of its CTA, and a read-back at pc 92 follows its thread's allocation request, a startup event
naming the word. -/
structure AllocWordRows (L : Launch) (X : Execution) : Prop where
  wr_lane : ∀ {h i pc : Nat} {a : Acc} {bs : List Byte}, h < L.threads →
    X.get (h, i) = some ⟨pc, .wr a bs⟩ → StartupAt pc → PTX.laneOf L h = 0
  wr_unique : ∀ {h h' i i' pc pc' : Nat} {a a' : Acc} {bs bs' : List Byte}, h < L.threads →
    h' < L.threads → h / L.block = h' / L.block → X.get (h, i) = some ⟨pc, .wr a bs⟩ →
    X.get (h', i') = some ⟨pc', .wr a' bs'⟩ → StartupAt pc → StartupAt pc' → h = h' ∧ i = i'
  rd_alloc : ∀ {g k : Nat} {a : Acc} {bs : List (Option Byte)}, g < L.threads →
    X.get (g, k) = some ⟨92, .rd a bs⟩ → ∃ k' < k, ∃ pc grp n, StartupAt pc ∧
      X.get (g, k') = some ⟨pc, .tc (.resource grp (some (wsLoc L (g / L.block)
        Region.tmemWord.lo)) (.alloc n))⟩

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **An access of the allocation word** is a startup store or a read-back at pc 92 of the
word, by a thread of the byte's CTA. -/
theorem word_intent {r} {c : Acc} {w : Bool} {l : Loc} {cta : Nat}
    (hi : X.Intent r c w) (hc : c.Covers l) (hl : MemRow.LocIn L cta .tmemWord l) :
    ∃ g k pc, r = .thread (g, k) ∧ g < L.threads ∧ l.cta = g / L.block ∧ StartupAt pc ∧
      ((w = true ∧ ∃ bs, X.get (g, k) = some ⟨pc, .wr c bs⟩) ∨
        (w = false ∧ pc = 92 ∧ ∃ bs, X.get (g, k) = some ⟨pc, .rd c bs⟩ ∧
          MemRow.WsAcc L (g / L.block) Region.tmemWord.lo 4 c)) := by
  have hs : l.space = .shared := hl.1
  cases r with
  | async i p =>
    obtain ⟨g, k⟩ := i
    exfalso
    rcases async_region hp hX hFw hi hc hs with ⟨b, h⟩ | ⟨h, -⟩ | ⟨b, h, -⟩ <;>
      exact absurd (locIn_eq h hl).2 (by simp)
  | thread i =>
    obtain ⟨g, k⟩ := i
    obtain ⟨e, he, hr⟩ := access_region hp hX hFw hi hc hs
    have hg := V5.Frame.lt_of_get hX he
    have hst : StartupAt e.pc ∧ l.cta = g / L.block := by
      rcases hr with ⟨h1, h⟩ | ⟨-, ((h | h | h) | h)⟩ | ⟨-, h⟩ | ⟨-, h | h⟩ | ⟨-, b, h | h⟩
      · exact ⟨h1, h.2.1⟩
      all_goals exact absurd (locIn_eq h hl).2 (by simp)
    obtain ⟨pc, kd⟩ := e
    refine ⟨g, k, pc, rfl, hg, hst.2, hst.1, ?_⟩
    obtain ⟨hwr, hrd, -, -⟩ := startup_mem hp hX hFw he hst.1
    rcases hi with ⟨bs, ⟨pc', h⟩, rfl⟩ | ⟨bs, ⟨pc', h⟩, rfl⟩ | ⟨o, n, pc', h⟩
    · rw [he] at h
      cases h
      obtain ⟨-, h92, hws⟩ := hrd c bs rfl
      exact .inr ⟨rfl, h92, bs, he, hws⟩
    · rw [he] at h
      cases h
      exact .inl ⟨rfl, bs, he⟩
    · rw [he] at h
      cases h
      exact absurd rfl (mem_use (mem_rows hp hX hFw) hg he)

/-- **The store precedes a read-back of the word** at its bytes, given the startup's facts. -/
theorem word_wr_rd (hA : AllocWordRows L X) {h g i j pc : Nat} {a c : Acc} {bs : List Byte}
    {bs' : List (Option Byte)} {l : Loc} (hh : h < L.threads) (hg : g < L.threads)
    (hcta : h / L.block = g / L.block) (hw : X.get (h, i) = some ⟨pc, .wr a bs⟩)
    (hpc : StartupAt pc) (hr : X.get (g, j) = some ⟨92, .rd c bs'⟩)
    (hws : MemRow.WsAcc L (g / L.block) Region.tmemWord.lo 4 c) (ha : a.Covers l)
    (hc : c.Covers l) (hne : (h, i) ≠ (g, j)) :
    ByteCausality L X l (.thread (h, i)) (.thread (g, j)) ∨
      ByteCausality L X l (.thread (g, j)) (.thread (h, i)) := by
  have hw0 : warpOf L g = 0 := (startup_mem hp hX hFw hr (by simp)).2.1 c bs' rfl |>.1
  have hwh : warpOf L h = 0 :=
    ((startup_mem hp hX hFw hw hpc).1 a bs rfl).1
  have hsw : SameWarp L h g := by
    refine ⟨⟨hh, hg, hcta⟩, ?_⟩
    have hb := hp.block
    simp only [warpOf, tidOf_eq hp] at hw0 hwh
    rw [hb] at hcta ⊢
    omega
  by_cases hl0 : PTX.laneOf L g = 0
  · obtain rfl := Tmem.Pair.sameWarp_leader_eq hsw (hA.wr_lane hh hw hpc) hl0
    have hij : i ≠ j := fun h => hne (by rw [h])
    exact same_thread (.inr (.inl ⟨bs, ⟨pc, hw⟩, rfl⟩)) (.inl ⟨bs', ⟨92, hr⟩, rfl⟩) hij
      ⟨l, ha, hc⟩ l
  · obtain ⟨k', hk', pca, grp, n, hpca, hall⟩ := hA.rd_alloc hg hr
    obtain ⟨s, hss, hs0, ⟨bs0, hs⟩, hord⟩ :=
      alloc_word_order hX hall hk' (List.getElem?_eq_some_iff.mp hr).1 hl0
    obtain ⟨⟨hs1, -, hsc⟩, -⟩ := hss
    obtain ⟨rfl, rfl⟩ := hA.wr_unique hh hs1 (hcta.trans hsc.symm) hw hs hpc hpca
    refine .inl (.direct (hord hr hc ?_))
    obtain ⟨hl, hsz⟩ := hws
    obtain ⟨h1, h2, h3, h4⟩ := hc
    rw [hl] at h1 h2 h3 h4
    rw [hsz] at h4
    exact ⟨h1, h2, h3, h4⟩

/-- **The allocation word is ordered**, given the startup's facts on it. -/
theorem tmemWord_ordered_of (hA : AllocWordRows L X) : RegionOrdered L X .tmemWord := by
  intro e f a b l hcon ha hb ⟨cta, hl⟩ _
  obtain ⟨hne, we, wf, he, hf, hw, -⟩ := hcon
  obtain ⟨g, i, pc, rfl, hg, hgc, hpc, ⟨rfl, bs, hge⟩ | ⟨rfl, rfl, bs, hge, hgw⟩⟩ :=
    word_intent hp hX hFw he ha hl <;>
  obtain ⟨h, j, pc', rfl, hh, hhc, hpc', ⟨rfl, bs', hhe⟩ | ⟨rfl, rfl, bs', hhe, hhw⟩⟩ :=
    word_intent hp hX hFw hf hb hl
  · obtain ⟨rfl, rfl⟩ := hA.wr_unique hg hh (hgc.symm.trans hhc) hge hhe hpc hpc'
    exact (hne rfl).elim
  · exact word_wr_rd hp hX hFw hA hg hh (hgc.symm.trans hhc) hge hpc hhe hhw ha hb
      (fun h => hne (by rw [h]))
  · exact (word_wr_rd hp hX hFw hA hh hg (hhc.symm.trans hgc) hhe hpc' hge hgw hb ha
      (fun h => hne (by rw [h]))).symm
  · rcases hw with h | h <;> cases h

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow Tmem.Pair

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- Warp 0 of the rows is warp 0 of the CTA (`g % L.block / 32`). -/
theorem warp0_iff (hp : Pre P L m) {g : Nat} : MbarRow.warp L g = 0 ↔ g % L.block / 32 = 0 := by
  simp only [MbarRow.warp, tidOf_x_eq hp, hp.block]

/-- An operation bumps the thread's count of paired operations. -/
private theorem ops_succ {g x : Nat} {e : Event} (he : X.get (g, x) = some e)
    (hop : isTmemOp e = true) :
    tmemOps ((X.tr g).take (x + 1)) = tmemOps ((X.tr g).take x) + 1 := by
  unfold tmemOps
  rw [List.take_add_one, show (X.tr g)[x]? = some e from he, Option.toList_some,
    List.countP_append]
  simp [hop]

/-- Two operations of a thread with no operation before either are one. -/
private theorem first_op_eq {g x y : Nat} {ex ey : Event} (hx : X.get (g, x) = some ex)
    (hy : X.get (g, y) = some ey) (hex : isTmemOp ex = true) (hey : isTmemOp ey = true)
    (h0x : tmemOps ((X.tr g).take x) = 0) (h0y : tmemOps ((X.tr g).take y) = 0) : x = y := by
  rcases Nat.lt_trichotomy x y with h | h | h
  · have := V5.Core.countP_take_mono isTmemOp (X.tr g) (Nat.succ_le_of_lt h)
    unfold tmemOps at h0x h0y
    rw [show ((X.tr g).take (x + 1)).countP isTmemOp = _ from ops_succ hx hex] at this
    unfold tmemOps at this
    omega
  · exact h
  · have := V5.Core.countP_take_mono isTmemOp (X.tr g) (Nat.succ_le_of_lt h)
    unfold tmemOps at h0x h0y
    rw [show ((X.tr g).take (y + 1)).countP isTmemOp = _ from ops_succ hy hey] at this
    unfold tmemOps at this
    omega

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **Warp 0 makes every paired Tensor Memory operation**, in group 1, its thread's `n`-th of
shape `n`. -/
theorem tmemOps_warp0 : Tmem.One.Tmem1Ops L X 0 := by
  have hR := tmem_rows hp hX hFw
  refine { warp_lt := by rw [hp.block]; decide, event := ?_ }
  intro g k pc grp dst act hg he
  obtain ⟨rfl, ⟨hS, hw, -⟩ | ⟨hA, -⟩⟩ := tmem_res hR hg he rfl
  · exact ⟨(warp0_iff hp).1 hw, rfl, startup_tmemShape hp hX hFw he hS rfl⟩
  · obtain ⟨hw, rfl, hc⟩ := wg0_deallocOps hp hX hFw he hA rfl
    refine ⟨(warp0_iff hp).1 hw, rfl, ?_⟩
    rw [hc]
    exact ⟨0, rfl⟩

/-- **The startup's facts on the allocation word** (`Startup/Export/Alloc.lean`). -/
theorem allocWordRows : AllocWordRows L X :=
  ⟨wr_lane hp hX hFw, wr_unique hp hX hFw, fun hg he => rd_alloc hp hX hFw hg he⟩

/-- **A startup store of the allocation word writes column `0`**: the column of its allocation's
record, the CTA's first allocation. -/
theorem wr_zero {h i pc : Nat} {a : Acc} {bs : List Byte} (hh : h < L.threads)
    (he : X.get (h, i) = some ⟨pc, .wr a bs⟩) (hpc : StartupAt pc) : bs = (b32 0).toBytes := by
  obtain ⟨i0, rfl, hal⟩ := wr_after_alloc hp hX hFw he hpc
  have hl0 := wr_lane hp hX hFw hh he hpc
  have hw0 := ((startup_mem hp hX hFw he hpc).1 a bs rfl).1
  have ht := tmemOps_warp0 hp hX hFw
  have hhc : h = h / L.block * L.block + 0 * 32 := by
    have hb := hp.block
    simp only [warpOf, tidOf_eq hp] at hw0
    simp only [PTX.laneOf, hb] at hl0
    rw [hb]
    omega
  have hlen : i0 + 1 < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
  have hsh := (ht.event hh hal).2.2
  have hz : tmemOps ((X.tr h).take i0) = 0 := by
    rcases hn : tmemOps ((X.tr h).take i0) with _ | _ | _ | n <;> rw [hn] at hsh <;>
      simp [TmemShape] at hsh ⊢
  have hone := ops_succ hal rfl
  rw [hz] at hone
  rw [hhc] at hlen hone hz hal
  obtain ⟨r, hr, hr0⟩ := Tmem.One.first_recorded hX ht hlen (by simp only [opsAt, hone]; omega)
  obtain ⟨hrc, hrw, -, hreq, hrget, -⟩ := Tmem.One.record_info hX ht hr
  have hidx : r.own.indices 0 = i0 := first_op_eq hrget hal rfl rfl hr0 hz
  rw [hidx, hal] at hrget
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.resource.injEq] at hrget
  obtain ⟨-, -, -, hrq⟩ := hrget
  obtain ⟨base, hact⟩ : ∃ base, r.action = .alloc 512 base := by
    rcases hra : r.action with ⟨n, base⟩ | ⟨b, n⟩ | _ <;>
      rw [hra, ← hrq] at hreq <;> simp [Tmem.Action.request] at hreq
    exact ⟨base, by rw [hreq]⟩
  have hb0 := (Tmem.One.alloc_zero hX ht hr 512 base hact).2
  have hres := hX.tmemPairResult _ _ _ _ _ hal _ r base hr
    (by simp [WarpRequest.event, hrc, hrw, hidx]) hact pc a bs (by rw [← hhc]; exact he)
  rw [hres, hb0]
  rfl

/-- **Row `AllocRead`**: the read-back at pc 92 of every launched lane reads the bytes of
`b32 0`. -/
theorem allocRead : AllocRead P L X := by
  intro g k a bs hg he
  have hrd : X.MemReads (.thread (g, k)) a bs := Or.inl ⟨92, he⟩
  obtain ⟨-, -, hal, has⟩ := (startup_mem hp hX hFw he (by simp)).2.1 a bs rfl
  have hws : ∀ {l}, a.Covers l → (wsLoc L (g / L.block) Region.tmemWord.lo).InRange 4 l := by
    intro l hl
    obtain ⟨h1, h2, h3, h4⟩ := hl
    rw [hal] at h1 h2 h3 h4
    rw [has] at h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨s, c, v, pcs, hs, hcov, hcaus⟩ : ∃ (s : EvId) (c : Acc) (v : List Byte) (pcs : Nat),
      X.get s = some ⟨pcs, .wr c v⟩ ∧ (∀ l, a.Covers l → c.Covers l) ∧
      ∀ l, a.Covers l → ByteCausality L X l (.thread s) (.thread (g, k)) := by
    by_cases hl0 : PTX.laneOf L g = 0
    · obtain ⟨i, hik, c, v, hs⟩ := rd_after_wr hp hX hFw he hl0
      obtain ⟨-, -, hc, -⟩ := (startup_mem hp hX hFw hs (by simp)).1 c v rfl
      have hcov : ∀ l, a.Covers l → c.Covers l := fun l hl => by rw [hc]; exact hws hl
      refine ⟨(g, i), c, v, 91, hs, hcov, fun l hl => ?_⟩
      exact .direct (.of_base L (.single (.inl (po_of_overlap (Or.inr (Or.inl ⟨v, ⟨91, hs⟩, rfl⟩))
        (Or.inl ⟨bs, ⟨92, he⟩, rfl⟩) rfl hik ⟨l, hcov l hl, hl⟩))))
    · obtain ⟨k', hk', pca, grp, n, -, hall⟩ := rd_alloc hp hX hFw hg he
      obtain ⟨s, -, -, ⟨bs0, hs⟩, hord⟩ :=
        alloc_word_order hX hall hk' (List.getElem?_eq_some_iff.mp he).1 hl0
      exact ⟨s, _, bs0, pca, hs, fun l hl => hws hl, fun l hl => .direct (hord he hl (hws hl))⟩
  have hlen : bs.length = a.size := (hX.rf _ a bs hrd).1
  have h4 : (b32 0).toBytes.length = 4 := rfl
  apply List.ext_getElem?
  intro j
  by_cases hj : j < a.size
  swap
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_map]; omega)]
  have hrf := (hX.rf _ a bs hrd).2 j hj
  have hH := hX.hidden _ a bs j (.thread s) c v hrd hj (Or.inl ⟨pcs, hs⟩)
    (hcov _ (Acc.covers_at hj)) (hcaus _ (Acc.covers_at hj))
  rcases hsrc : X.rf (.thread (g, k)) j with _ | src
  · rw [hsrc] at hH
    exact hH.elim
  rw [hsrc] at hrf
  obtain ⟨a', bs', hmw, hcv, hval⟩ := hrf
  have hin := hws (Acc.covers_at hj)
  have hlocin : MemRow.LocIn L (g / L.block) .tmemWord (a.loc.at j) := by
    obtain ⟨h1, h2, h3, h4⟩ := hin
    refine ⟨h1, h2, ?_, ?_⟩ <;> simp only [wsLoc, Region.lo, Region.size] at h3 h4 ⊢ <;> omega
  obtain ⟨h', i', pc', rfl, hh', -, hpc', hcase⟩ := word_intent hp hX hFw hmw.intent hcv hlocin
  rcases hcase with ⟨-, bs'', hget⟩ | ⟨h, -⟩
  swap
  · cases h
  obtain rfl : bs' = bs'' := by
    rcases hmw with ⟨pc0, h0⟩ | ⟨old, pc0, h0⟩ <;> rw [hget] at h0 <;> cases h0
    rfl
  obtain ⟨-, -, rfl, -⟩ := (startup_mem hp hX hFw hget hpc').1 a' bs' rfl
  rw [wr_zero hp hX hFw hh' hget hpc'] at hval
  rw [hval, List.getElem?_map, List.getElem?_eq_getElem (by rw [h4]; omega)]
  obtain ⟨-, -, h3, -⟩ := hin
  simp only [wbyte, Loc.at, hal, wsLoc, Option.map_some] at h3 ⊢
  rw [show L.sharedBase + Region.tmemWord.lo + j - (L.sharedBase + Region.tmemWord.lo) = j by omega,
    List.getElem?_eq_getElem]

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # The query tile: the tensor loads of the MMA lane are finished at its `qTma` poll

The MMA lane's eight tensor loads of the query write the dequantized tile 0 of its CTA. Its one
successful poll of `qTma` (pc 1931) observes each of them (`qTma_observes`), so each load is
finished at that poll (`q_tload_finished`): the load is found by its count of earlier loads to
`qTma`, which names its 8192 bytes (`mma_qLoad_range`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing PTX.AsyncCopy MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
include hp hX hFw hR hI hB

/-- **A query tensor load is finished at the lane's successful poll of `qTma`.** -/
theorem q_tload_finished {g iT jw pc pcw al p x yy j : Nat} {s : TensorCopy.Spec} {acq : Bool}
    {sc : MbarScope}
    (hT : X.get (g, iT) = some ⟨pc, .tensorIssue al s⟩) (hat : MmaAt L g pc)
    (hpoll : X.get (g, jw) = some ⟨pcw, .wait (mbarLoc L (g / L.block) .qTma) p true acq sc⟩) :
    AsyncFinished L X (g, iT) (.write (.load x yy j)) (g, jw) := by
  obtain ⟨hacq, rfl⟩ := mbarWait_cta hX hR hpoll
  subst hacq
  have hg : g < L.threads := V5.Frame.lt_of_get hX hT
  obtain ⟨hpc, hmb, a, ha, hcnt, -⟩ := mma_qLoad_range hp hX hFw hat.1 hT
  have hlane : g = mmaLane L X (g / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) hT (fun _ h => by cases h) ⟨hat, hpc⟩
  generalize hc : g / L.block = c at *
  subst hlane
  have hw4 : warp L (mmaLane L X c) = 4 := hat.1
  simp only [loc, hc] at hmb hcnt
  obtain ⟨-, -, -, hall⟩ := qTma_observes hp hX hFw hR hI hB (mmaOne hp hX hFw) (c := c)
    (by simpa only [loc, hc] using mma_issues_le hp hX hFw hw4)
    (by simpa only [loc, hc] using mma_arrivals_le hp hX hFw hw4 (mbarLoc L c .qTma)) hpoll
  obtain ⟨i, pc2, al2, sp2, hget2, hm2, hc2, hobs⟩ := hall ⟨a, ha⟩
  have hik : i = iT := nthEv_unique (p := issuesTo (mbarLoc L c .qTma)) hget2
    (by rw [issuesTo_tensorIssue]; simpa using hm2) hT
    (by rw [issuesTo_tensorIssue]; simpa using hmb) (by rw [hc2, hcnt])
  subst hik
  rw [hT] at hget2
  obtain ⟨-, hsp⟩ := Event.mk.inj (Option.some.inj hget2)
  obtain ⟨-, rfl⟩ := Kind.tensorIssue.inj hsp
  obtain ⟨i1, j1, r, w1, ph, hr1, hid1, -⟩ := hobs.2
  have hrec : r ∈ X.objects (mbarLoc L c .qTma) := List.mem_of_getElem? hr1
  have hpres := object_record_present hX.tma hrec
  rw [hid1] at hpres
  obtain ⟨o, ho, hn⟩ := hpres
  obtain ⟨⟨a', pc3, hget3⟩, -, -⟩ := hX.tensor _ o ho
  have hg3 := hget3
  rw [hT] at hg3
  obtain ⟨-, hsp3⟩ := Event.mk.inj (Option.some.inj hg3)
  obtain ⟨-, hs3⟩ := Kind.tensorIssue.inj hsp3
  refine .inr ⟨.cta, ⟨.async _ (.notify .load), mbarLoc L c .qTma,
    ⟨rfl, o, a', ho, ⟨pc3, ?_⟩, ?_, hn⟩, hobs.1, hobs.2⟩, ?_⟩
  · exact hget3
  · rw [← hs3]
    exact hmb
  · exact Unit.Gate.scopesMeet ⟨hg, hg, rfl⟩ _ _

/-- **A tensor load is before everything the lane does after its `qTma` poll**: an asynchronous
access of the MMA lane after the lane's one successful poll of `qTma` follows each query load
(`modelCausality`, the chain `AsyncBefore`). -/
theorem q_tload_after {g iT i2 pc al : Nat} {s : TensorCopy.Spec} {x yy j : Nat}
    {q : Part} {l : Loc} {e2 : Event}
    (hT : X.get (g, iT) = some ⟨pc, .tensorIssue al s⟩) (hat : MmaAt L g pc)
    (he2 : X.get (g, i2) = some e2)
    (hq : okPolls (mbarLoc L (g / L.block) .qTma) ((X.tr g).take i2) = 1)
    (hcT : AsyncCovers X (g, iT) (.write (.load x yy j)) l) (hc2 : AsyncCovers X (g, i2) q l) :
    modelCausality L X l (.async (g, iT) (.write (.load x yy j))) (.async (g, i2) q) := by
  have h1 : 0 + 1 ≤ okPolls (mbarLoc L (g / L.block) .qTma) ((X.tr g).take i2) := by omega
  obtain ⟨jw, pcp, p, acq, sc, hjw, hpoll, -⟩ := UnitHandoff.exists_poll h1
  have hg : g < L.threads := V5.Frame.lt_of_get hX hT
  have hil : i2 < (X.tr g).length := (List.getElem?_eq_some_iff.mp he2).1
  refine ⟨.inl ⟨hg, hg, rfl⟩, .direct ⟨hcT, hc2, .inl ⟨(g, jw),
    q_tload_finished hp hX hFw hR hI hB hT hat hpoll, ?_⟩⟩⟩
  exact .single (.inl (po_of_source_not_access rfl hjw hil (by rw [hpoll]; rfl)))

/-- **A dequant lane's poll of `qUtccp` observes the completion of every copy**: the poll at
pc 2644 observes the notification of the MMA lane's commit at pc 1982, which tracks every copy
before it (`AsyncObserved` of the copy's completion), and the copy has completed. -/
theorem q_utccp_done {h jq c : Nat}
    (hpoll : X.get (h, jq) = some ⟨2644, .wait (mbarLoc L c .qUtccp) 0 true true .cta⟩)
    (hmc : mmaLane L X c / L.block = c) (hw4 : warp L (mmaLane L X c) = 4) :
    ∃ ic sp, X.get (mmaLane L X c, ic) = some ⟨1982, .tc (.commit sp)⟩ ∧ h / L.block = c ∧
      ∀ {jc pc : Nat} {cs : TcCopy.Spec},
        X.get (mmaLane L X c, jc) = some ⟨pc, .tc (.cp cs)⟩ → jc < ic →
          AsyncObserved X (mmaLane L X c, jc) .mmaDone (h, jq) true .cta ∧
            X.AsyncPresent (mmaLane L X c, jc) .mmaDone := by
  have hC1 : (X.tr (mmaLane L X c)).countP (V5.Domain.commitsTo (mbarLoc L c .qUtccp)) ≤ 1 := by
    have := mma_commits_le hp hX hFw hw4
    simpa only [loc, hmc] using this
  obtain ⟨-, hc, ic, sp, rank, hget, hm, ht, hrank, hobs⟩ :=
    qUtccp_observes hp hX hFw hR hI hB (mmaOne hp hX hFw) (c := c) hC1 hpoll
  refine ⟨ic, sp, hget, hc, fun {jc pc cs} hcp hjc => ?_⟩
  have htr : TracksMma X (mmaLane L X c, jc) (mmaLane L X c, ic) :=
    ⟨rfl, hjc, .inr (.inl ⟨cs, pc, hcp⟩), sp, 1982, hget⟩
  exact ⟨⟨_, _, ⟨(mmaLane L X c, ic), sp, rank, rfl, htr, ⟨1982, hget⟩, ht, hrank⟩, hobs⟩,
    (hX.tcCommit _ rank hrank).2 _ htr⟩

omit hp hX hFw hR hI hB in
/-- The asynchronous read footprint of a copy covers its byte. -/
private theorem cp_covers {i : EvId} {idx : Nat} {l : Loc} (hf : X.MmaFootprint i false idx l) :
    AsyncCovers X i (.mmaRead false idx) l :=
  ⟨{ loc := l, size := 1 }, false, ⟨rfl, rfl, hf⟩, Acc.covers_at (k := 0) (show 0 < 1 by decide)⟩

/-- **A copy's read of a query byte is before a dequant lane's store of it**: the copy is done at
the lane's poll of `qUtccp` (pc 2644), which precedes the store. -/
theorem q_cp_dq {g iC pcC h k pcw idx : Nat} {c : TcCopy.Spec} {ac : Acc} {bs : List Byte}
    {l : Loc}
    (hC : X.get (g, iC) = some ⟨pcC, .tc (.cp c)⟩) (hatC : MmaAt L g pcC)
    (hf : X.MmaFootprint (g, iC) false idx l) (hls : l.space = .shared)
    (hW : X.get (h, k) = some ⟨pcw, .wr ac bs⟩) (hat : DequantAt L h pcw) (hcov : ac.Covers l)
    (hcg : h / L.block = g / L.block) :
    modelCausality L X l (.async (g, iC) (.mmaRead false idx)) (.thread (h, k)) := by
  have hlane : g = mmaLane L X (g / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) hC (fun _ h => by cases h) ⟨hatC, mma_cp_on hp hX hFw hC hatC⟩
  obtain ⟨jq, hjq, hpoll⟩ := dequant_qPoll hp hX hFw hW hat
  have hg : g < L.threads := V5.Frame.lt_of_get hX hC
  have hh : h < L.threads := V5.Frame.lt_of_get hX hW
  have hkl : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp hW).1
  rw [hcg] at hpoll
  generalize hc : g / L.block = c' at *
  subst hlane
  obtain ⟨ic, sp, hcm, -, hall⟩ := q_utccp_done hp hX hFw hR hI hB hpoll hc hatC.1
  have hjc := mma_cp_before_commit hp hX hFw hC ⟨hatC.2.1, hatC.2.2⟩ hcm (by decide)
  obtain ⟨hobs, -⟩ := hall hC hjc
  refine ⟨cp_covers hf, (h, jq), .inr ⟨.cta, hobs, ?_⟩, .inr ⟨hls, .inl ⟨rfl, c, pcC, hC⟩, ?_,
    ac, bs, ⟨pcw, hW⟩, hcov⟩⟩
  · exact ⟨⟨hg, hh, by simp only [hc, hcg]⟩, hh, hg, hcg.trans hc.symm⟩
  · exact .single (.inl (po_of_source_not_access rfl hjq hkl (by rw [hpoll]; rfl)))

/-- **A query tensor load's write is before a dequant lane's store of the byte** (byte
causality): the load is before a copy covering the byte (`q_tload_after`, the copy covers every
byte of the tile: `mma_cp_cover`), the copy is done at the lane's poll of `qUtccp`, and the
observed copy handoff carries the order to the store (`ByteCausality.commitOperand`). -/
theorem q_tload_dq {g iT pcT al x yy j h k pcw : Nat} {s : TensorCopy.Spec} {aT ac : Acc}
    {bs : List Byte} {l : Loc}
    (hT : X.get (g, iT) = some ⟨pcT, .tensorIssue al s⟩) (hatT : MmaAt L g pcT)
    (hiT : X.Intent (.async (g, iT) (.write (.load x yy j))) aT true) (hcvT : aT.Covers l)
    (hl : MemRow.LocIn L (g / L.block) (.dequant 0) l)
    (hW : X.get (h, k) = some ⟨pcw, .wr ac bs⟩) (hat : DequantAt L h pcw) (hcov : ac.Covers l)
    (hcg : h / L.block = g / L.block) :
    ByteCausality L X l (.async (g, iT) (.write (.load x yy j))) (.thread (h, k)) := by
  obtain ⟨hpc, -⟩ := mma_qLoad_range hp hX hFw hatT.1 hT
  have hlane : g = mmaLane L X (g / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) hT (fun _ h => by cases h) ⟨hatT, hpc⟩
  obtain ⟨jq, hjq, hpoll⟩ := dequant_qPoll hp hX hFw hW hat
  have hg : g < L.threads := V5.Frame.lt_of_get hX hT
  have hh : h < L.threads := V5.Frame.lt_of_get hX hW
  have hkl : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp hW).1
  rw [hcg] at hpoll
  have hl1 := hl.1
  generalize hc : g / L.block = c' at *
  subst hlane
  obtain ⟨ic, sp, hcm, -, hall⟩ := q_utccp_done hp hX hFw hR hI hB hpoll hc hatT.1
  obtain ⟨jc, hjc, pc', cs, idx', hcp, hatC, hf⟩ := mma_cp_cover hp hX hFw hcm
    (by decide) (by rw [hc]; exact hl)
  obtain ⟨hobs, hdone⟩ := hall hcp hjc
  have hprior := q_tload_after hp hX hFw hR hI hB hT hatT hcp
    (mma_cp_qWait hp hX hFw hcp hatC) ⟨aT, true, hiT, hcvT⟩ (cp_covers hf)
  have hwr : X.MemWrites (.thread (h, k)) ac bs := .inl ⟨pcw, hW⟩
  exact .commitOperand hl1 ⟨aT, hiT, hcvT⟩
    (.inr ⟨rfl, rfl, ⟨cs, pc', hcp⟩, ac, bs, ⟨pcw, hW⟩, hcov⟩)
    (hX.tma.2.1.cp_read_of_complete ⟨pc', hcp⟩ hdone hf) (.direct hprior)
    ⟨.cta, hobs, ⟨hg, hh, by simp only [hc, hcg]⟩, hh, hg, hcg.trans hc.symm⟩
    (po_of_source_not_access rfl hjq hkl (by rw [hpoll]; rfl))
    ⟨ac, .inl ⟨true, hwr.intent⟩, hcov⟩

omit hR hI hB in
/-- **Two query tensor-load write parts covering one byte are one part**: the byte names the
load (its 8192 bytes, `mma_qLoad_range`) and the slot (`writeLoc_inj`). -/
theorem q_tload_ww {g iT pc al x yy j g' iT' pc' al' x' y' j' : Nat} {s s' : TensorCopy.Spec}
    {l : Loc}
    (hT : X.get (g, iT) = some ⟨pc, .tensorIssue al s⟩) (hat : MmaAt L g pc)
    (hl : TensorCopy.writeLoc s x yy j = some l)
    (hT' : X.get (g', iT') = some ⟨pc', .tensorIssue al' s'⟩) (hat' : MmaAt L g' pc')
    (hl' : TensorCopy.writeLoc s' x' y' j' = some l) (hcg : g / L.block = g' / L.block) :
    g = g' ∧ iT = iT' ∧ x = x' ∧ yy = y' ∧ j = j' := by
  obtain ⟨hpc, hmb, a, ha, hcnt, hrng⟩ := mma_qLoad_range hp hX hFw hat.1 hT
  obtain ⟨hpc', hmb', a', ha', hcnt', hrng'⟩ := mma_qLoad_range hp hX hFw hat'.1 hT'
  have e1 : g = mmaLane L X (g / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) hT (fun _ h => by cases h) ⟨hat, hpc⟩
  have e2 : g' = mmaLane L X (g' / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) hT' (fun _ h => by cases h) ⟨hat', hpc'⟩
  obtain rfl : g = g' := by rw [e1, e2, hcg]
  obtain ⟨-, -, h1, h2⟩ := hrng hl
  obtain ⟨-, -, h3, h4⟩ := hrng' hl'
  obtain rfl : a = a' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h <;> omega
  have hik : iT = iT' := nthEv_unique (p := issuesTo (loc L g .qTma)) hT
    (by rw [issuesTo_tensorIssue]; simpa using hmb) hT'
    (by rw [issuesTo_tensorIssue]; simpa using hmb') (by rw [hcnt, hcnt'])
  subst hik
  rw [hT] at hT'
  obtain ⟨-, hsp⟩ := Event.mk.inj (Option.some.inj hT')
  obtain ⟨-, rfl⟩ := Kind.tensorIssue.inj hsp
  obtain ⟨rfl, rfl, rfl⟩ := TensorCopy.writeLoc_inj hl hl'
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # The row-maximum exchange is ordered

The bytes of `rowMax` are accessed by threads of warpgroup 0 only (`region_thread`, the rows of
`access_region`): a store at pc 566 or 1155 after `2 r + 1` barrier-9 events of its lane, a load at
572 or 1157 after `2 r + 2` (`wg0_rmaxUse`), `r` at most the block count. The counts of a store
and a load differ in parity, so one is below the other, and barrier 9 orders the event after
fewer barrier-9 events before the other (`bar9_order`): the store before the load of the same
round (the block's last barrier 9 between them) and the load before the next round's store.
Two stores of a byte are one thread's (the byte names the thread). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)

include hp hX hFw in
/-- **The classes of an access of `rowMax`**: warpgroup 0's, with its barrier-9 count. -/
theorem rmax_cls {c g k : Nat} {a : Acc} {w : Bool} {l : Loc}
    (hi : X.Access (g, k) a w) (hc : a.Covers l) (hl : MemRow.LocIn L c .rowMax l) :
    ∃ e, X.get (g, k) = some e ∧ MbarRow.warp L g < 4 ∧ Execution.isBarId 9 e = false ∧
      l.cta = g / L.block ∧ ∃ r ≤ blocksOf P L (g / L.block),
      ((X.tr g).take k).countP (Execution.isBarId 9) = (if w then 2 * r + 1 else 2 * r + 2) ∧
      (w = true → g % L.block = (l.addr - L.sharedBase - 221184) / 4) ∧
      (if w then e.pc = 566 ∨ e.pc = 1155 else e.pc = 572 ∨ e.pc = 1157) := by
  obtain ⟨e, he, hr⟩ := access_region hp hX hFw hi hc hl.1
  have hrow : MbarRow.Wg0At L g e.pc ∧ MemRow.LocIn L (g / L.block) .rowMax l := by
    rcases hr with ⟨-, h⟩ | ⟨hat, (h | h | h) | h⟩ | ⟨-, h⟩ | ⟨-, h | h⟩ | ⟨-, r, h | h⟩ <;>
      first
      | exact ⟨hat, h⟩
      | exact absurd (locIn_eq h hl).2 (by simp)
  obtain ⟨hat, hl'⟩ := hrow
  obtain ⟨hw, hnb, r, hr, hcnt, hidx, hpc⟩ := wg0_rmaxUse hp hX hFw he hat hi hc hl'
  exact ⟨e, he, hw, hnb, hl'.2.1, r, hr, hcnt, hidx, hpc⟩

include hp hX hFw in
/-- A store and a load of a byte of `rowMax` are ordered, the one after fewer barrier-9 events
first. -/
theorem rmax_wr_rd (hR : BarRows P L X) {c g k h j : Nat} {a b : Acc} {l : Loc}
    (hi : X.Access (g, k) a true) (hj : X.Access (h, j) b false) (ha : a.Covers l)
    (hb : b.Covers l) (hl : MemRow.LocIn L c .rowMax l) :
    baseCausality L X (g, k) (h, j) ∨ baseCausality L X (h, j) (g, k) := by
  obtain ⟨e, he, hwg, hng, hcg, r, hr, hcnt, -, -⟩ := rmax_cls hp hX hFw hi ha hl
  obtain ⟨f, hf, hwh, hnh, hch, s, hs, hcnt', -, -⟩ := rmax_cls hp hX hFw hj hb hl
  have hs2 : SameCta L g h :=
    ⟨V5.Frame.lt_of_get hX he, V5.Frame.lt_of_get hX hf, by rw [← hcg, ← hch]⟩
  have hc1 : ((X.tr g).take k).countP (Execution.isBarId 9) = 2 * r + 1 := by simpa using hcnt
  have hc2 : ((X.tr h).take j).countP (Execution.isBarId 9) = 2 * s + 2 := by
    simpa using hcnt'
  have hcta : h / L.block = g / L.block := hs2.2.2.symm
  by_cases hlt : 2 * r + 1 < 2 * s + 2
  · refine .inl (bar9_order hp hX hFw hR hs2 hwg he hng hj.lt (by omega) (by omega))
  · refine .inr (bar9_order hp hX hFw hR ⟨hs2.2.1, hs2.1, hcta⟩ hwh hf hnh hi.lt (by omega) ?_)
    rw [hcta] at hs ⊢
    omega

include hp hX hFw in
/-- Two stores of a byte of `rowMax` are one thread's. -/
private theorem rmax_ww {c g k h j : Nat} {a b : Acc} {l : Loc} (hi : X.Access (g, k) a true)
    (hj : X.Access (h, j) b true) (ha : a.Covers l) (hb : b.Covers l)
    (hl : MemRow.LocIn L c .rowMax l) : g = h := by
  obtain ⟨-, -, -, -, hcg, -, -, -, hg, -⟩ := rmax_cls hp hX hFw hi ha hl
  obtain ⟨-, -, -, -, hch, -, -, -, hh, -⟩ := rmax_cls hp hX hFw hj hb hl
  have h1 := hg rfl
  have h2 := hh rfl
  have hb0 : 0 < L.block := by rw [hp.block]; omega
  rw [← Nat.div_add_mod g L.block, ← Nat.div_add_mod h L.block, h1, h2, ← hcg, ← hch]

include hp hX hFw in
/-- **The row-maximum exchange is ordered**, by barrier 9. -/
theorem rowMax_ordered (hR : BarRows P L X) : RegionOrdered L X .rowMax := by
  intro e f a b l hcon ha hb hl _
  obtain ⟨hne, we, wf, he, hf, hw, hov⟩ := hcon
  obtain ⟨c, hlc⟩ := hl
  obtain ⟨⟨g, k⟩, rfl⟩ := region_thread hp hX hFw (by simp) (by simp) (by simp) he ha hlc
  obtain ⟨⟨h, j⟩, rfl⟩ := region_thread hp hX hFw (by simp) (by simp) (by simp) hf hb hlc
  have he' : X.Access (g, k) a we := he
  have hf' : X.Access (h, j) b wf := hf
  have lift : ∀ {x y : EvId}, baseCausality L X x y →
      ByteCausality L X l (.thread x) (.thread y) := fun h => .direct (.of_base L h)
  cases we <;> cases wf
  · rcases hw with h | h <;> cases h
  · exact (rmax_wr_rd hp hX hFw hR hf' he' hb ha hlc).symm.imp lift lift
  · exact (rmax_wr_rd hp hX hFw hR he' hf' ha hb hlc).imp lift lift
  · obtain rfl := rmax_ww hp hX hFw he' hf' ha hb hlc
    exact same_thread he' hf' (fun h' => hne (by rw [h'])) hov l

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # The token-validity bytes are ordered

The bytes of `tokenValid` (`221696 + 8 s + o`, `o < 8`, slot `s < 4` of the index ring) are
accessed only by threads (`region_thread`): the index lanes' validity stores (`index_wrUse`: lane
`t` with `t % 4 = 0` writes the byte `(t % 32) / 4` of each slot) and warpgroup 0's validity reads
at pc 289 (`wg0_vmUse`; the other reads and writes of warpgroup 0 lie in `pExchange`, `rowMax`,
`dequant 1` or global memory). As for `tmaCoord` (`Protocol/Shared/TmaCoord.lean`), a byte of slot
`s` of CTA `c` is a ring byte of `coordReady s` / `coordFree s`, and two writes of a byte are one
lane's (the byte names the lane `4 o`), so `ring_ordered` orders the region
(`tokenValid_ordered`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The ring slot of a byte of `tokenValid`. -/
@[expose]
def validSlotOf (L : Launch) (l : Loc) : Fin 4 :=
  ⟨(l.addr - L.sharedBase - 221696) / 8 % 4, Nat.mod_lt _ (by decide)⟩

/-- The index lane writing a byte of `tokenValid`, as its lane in the warp. -/
@[expose]
def validLaneOf (L : Launch) (l : Loc) : Nat := 4 * ((l.addr - L.sharedBase - 221696) % 8)

/-- A read of warpgroup 0 covering a validity byte is the validity read at 289. -/
private theorem rd_vm {g pc c : Nat} {a : Acc} {l : Loc} (hw : MbarRow.warp L g < 4)
    (h : MemRow.Wg0Rd L g pc a) (hc : a.Covers l) (hl : MemRow.LocIn L c .tokenValid l) :
    pc = 289 := by
  have ht := MemRow.wg0_tid hw
  obtain ⟨-, -, hl1, hl2⟩ := hl
  obtain ⟨-, -, hc1, hc2⟩ := hc
  simp only [Region.lo, Region.size] at hl1 hl2
  rcases h with ⟨h, -⟩ | ⟨k, hk, el, hel, -, hl', hsz⟩ | ⟨-, hl', hsz⟩
  · exact h
  · rw [hl'] at hc1 hc2
    rw [hsz] at hc2
    simp only [wsLoc] at hc1 hc2
    omega
  · have hx : 4 * (L.tidOf g).x ^^^ 256 < 512 :=
      Nat.xor_lt_two_pow (n := 9) (by omega) (by omega)
    have h4 : (4 * (L.tidOf g).x ^^^ 256) % 2 ^ 2 = 0 := by
      rw [Nat.xor_mod_two_pow]
      simp only [Nat.reducePow, Nat.reduceMod, Nat.mul_mod_right, Nat.xor_self]
    rw [hl'] at hc1 hc2
    rw [hsz] at hc2
    simp only [wsLoc] at hc1 hc2
    omega

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : CoordInputs L X)

include hp hX hFw hN in
/-- **The classes of an access of `tokenValid`**: an index lane's write of the byte's slot with
its write counts, naming the lane by the byte; or a consumer's read of the byte's slot with its
read counts. -/
theorem valid_cls {c g k : Nat} {a : Acc} {w : Bool} {l : Loc}
    (hi : X.Access (g, k) a w) (hc : a.Covers l) (hl : MemRow.LocIn L c .tokenValid l) :
    (w = true ∧ IdxOf L l.cta g ∧ g % L.block % 32 = validLaneOf L l ∧
      (∃ pc bs, X.get (g, k) = some ⟨pc, .wr a bs⟩ ∧ MbarRow.IndexAt L g pc) ∧ ∃ u,
        arrivals (mbarLoc L l.cta (.coordReady (validSlotOf L l))) ((X.tr g).take k) = u ∧
        okPolls (mbarLoc L l.cta (.coordFree (validSlotOf L l))) ((X.tr g).take k) = u + 1) ∨
    (w = false ∧ ConsOf L X l.cta g ∧
      ∃ u, okPolls (mbarLoc L l.cta (.coordReady (validSlotOf L l))) ((X.tr g).take k) = u + 1 ∧
        arrivals (mbarLoc L l.cta (.coordFree (validSlotOf L l))) ((X.tr g).take k) = u) := by
  obtain ⟨e, he, hr⟩ := access_region hp hX hFw hi hc hl.1
  have hg := V5.Frame.lt_of_get hX he
  have hl0 := hl
  have hc0 := hc
  obtain ⟨hls, hlc, hl1, hl2⟩ := hl
  obtain ⟨hcs, hcc, hc1, hc2⟩ := hc
  simp only [Region.lo, Region.size] at hl1 hl2
  obtain ⟨ev, hev, -, hm⟩ := access_event hi
  rw [he] at hev
  cases hev
  have hout : ∀ {r : Region} {a' : Acc}, r ≠ .tokenValid →
      MemRow.SharedIn L (g / L.block) r a' → a'.Covers l → False := fun hne h hc' =>
    hne (locIn_eq (h.locIn hc') hl0).2
  rcases hr with ⟨-, h⟩ | ⟨hat, (h | h | h) | h⟩ | ⟨hat, h⟩ | ⟨hat, h | h⟩ | ⟨-, b, h | h⟩
  rotate_left
  -- warpgroup 0's read
  · have hcta : l.cta = g / L.block := hlc.trans (locIn_eq h hl0).1.symm
    rcases hi with ⟨bs, ⟨pc, h'⟩, rfl⟩ | ⟨bs, ⟨pc, h'⟩, rfl⟩ | ⟨o, n, pc, h'⟩ <;>
      rw [h'] at he <;> cases he <;>
      rcases memRow_wg0 hp hX hFw hg h' hat hm with ⟨_, _, hk⟩ | ⟨_, _, hk, hrd⟩ |
        ⟨_, _, hk, hwr⟩ | ⟨_, _, hk, hlse | hst⟩ <;> cases hk
    · obtain ⟨s, hws, u, h1, h2⟩ := wg0_vmUse hp hX hFw h' hat (rd_vm hat.1 hrd hc0 hl0)
      obtain ⟨hl', hsz⟩ := hws
      have hs : validSlotOf L l = s := by
        rw [hl'] at hc1 hc2
        rw [hsz] at hc2
        have ht := MemRow.wg0_tid hat.1
        simp only [wsLoc, validSlotOf, Fin.ext_iff] at hc1 hc2 ⊢
        omega
      obtain ⟨b, hb⟩ := coord_cons (l := l) hp hN.tmaOne h' (fun _ h => by cases h) (.inl hat)
      rw [hs, hcta]
      exact .inr ⟨rfl, ⟨hg, b, hb⟩, u, h1, h2⟩
    · rcases MemRow.wg0Wr_in hat.1 hwr with h1 | h1 <;> exact (hout (by simp) h1 hc0).elim
    · obtain ⟨-, hl', -⟩ := hlse
      rw [hl'] at hcs
      simp only at hcs
      rw [hcs] at hls
      cases hls
    · exact (hout (by simp) (MemRow.wg0Stage_in hat.1 hst) hc0).elim
  rotate_left 5
  -- an index lane's write
  · have hcta : l.cta = g / L.block := hlc.trans (locIn_eq h hl0).1.symm
    rcases hi with ⟨bs, ⟨pc, h'⟩, rfl⟩ | ⟨bs, ⟨pc, h'⟩, rfl⟩ | ⟨o, n, pc, h'⟩ <;>
      rw [h'] at he <;> cases he
    rotate_left
    · obtain ⟨s, hpl, u, h1, h2⟩ := index_wrUse hp hX hFw h' hat
      rw [tidOf_x_eq hp] at hpl
      rcases hpl with ⟨j, hj, hl', hsz⟩ | ⟨⟨hl', hsz⟩, h4⟩
      · rw [hl'] at hc1 hc2
        rw [hsz] at hc2
        simp only [wsLoc] at hc1 hc2
        omega
      · have hs : validSlotOf L l = s ∧ g % L.block % 32 = validLaneOf L l := by
          rw [hl'] at hc1 hc2
          rw [hsz] at hc2
          simp only [wsLoc, validSlotOf, validLaneOf, Fin.ext_iff, hp.block] at hc1 hc2 ⊢
          omega
        obtain ⟨hs, hln⟩ := hs
        rw [hs, hcta]
        exact .inl ⟨rfl, ⟨hg, idx_lane hp hat⟩, hln, ⟨pc, bs, h', hat⟩, u, h1, h2⟩
    all_goals
      rcases memRow_index hp hX hFw hg h' hat hm with ⟨_, _, hk⟩ | ⟨_, _, hk, -⟩ <;> cases hk
  all_goals exact absurd (locIn_eq h hl0).2 (by simp)

include hp hX hFw hN in
/-- Two writes of a validity byte are one index lane's: the byte names the lane. -/
theorem valid_ww {c g k g' k' : Nat} {a b : Acc} {l : Loc} (hi : X.Access (g, k) a true)
    (hj : X.Access (g', k') b true) (ha : a.Covers l) (hb : b.Covers l)
    (hl : MemRow.LocIn L c .tokenValid l) : g = g' := by
  rcases valid_cls hp hX hFw hN hi ha hl with ⟨-, ⟨-, a1, rfl⟩, h1, -⟩ | ⟨h, -⟩
  · rcases valid_cls hp hX hFw hN hj hb hl with ⟨-, ⟨-, a2, rfl⟩, h2, -⟩ | ⟨h, -⟩
    · have := a1.isLt
      have := a2.isLt
      simp only [idxLane, hp.block] at h1 h2 ⊢
      omega
    · cases h
  · cases h

include hp hX hFw hR hI hB hN in
/-- **The token-validity bytes are ordered.** -/
theorem tokenValid_ordered : RegionOrdered L X .tokenValid :=
  ring_ordered (F := fun l => mbarLoc L l.cta (.coordReady (validSlotOf L l)))
    (E := fun l => mbarLoc L l.cta (.coordFree (validSlotOf L l)))
    (prod := fun l => IdxOf L l.cta) (cons := fun l => ConsOf L X l.cta)
    (fun l _ => coordReady_handoff hp hX hFw hR hI hB hN l.cta _)
    (fun l _ => coordFree_handoff hp hX hFw hR hI hB hN l.cta _)
    (fun _ _ _ _ hi hc ⟨_, hl⟩ =>
      region_thread hp hX hFw (by simp) (by simp) (by simp) hi hc hl)
    (fun _ _ _ _ _ hi hc ⟨_, hl⟩ => (valid_cls hp hX hFw hN hi hc hl).imp
      (fun ⟨h1, h2, _, _, h3⟩ => ⟨h1, h2, h3⟩) id)
    (fun _ _ _ _ _ _ _ hi hj ha hb ⟨_, hl⟩ => valid_ww hp hX hFw hN hi hj ha hb hl)

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

end

end
