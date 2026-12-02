-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Lemmas.Protocol.UnitNotify
public import Lemmas.Protocol.ObjectSource
public import Lemmas.Protocol.TmaUnits
public import Lemmas.Protocol.UnitObject
public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Export
public import Lemmas.Protocol.NamedBarSources
public import Lemmas.Kernel.Safety.Handoff
public import Lemmas.Protocol.CountNth
public import Lemmas.Kernel.ElectSource
public import Lemmas.V5.Domain.Ops
import Lemmas.V5.Step.Matrix
public import Lemmas.Protocol.InitFirst
public import Lemmas.Protocol.UnitReachBlocker
import Lemmas.Hw.MBarrier.MBarrierInitOrder
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.TcSteps
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Lemmas.Hw.Tcgen05.TcReadFinishMma
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
public import Lemmas.Protocol.RegionByte
import Lemmas.Exec.Order.Order
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Collective
public import Lemmas.Hw.Tmem.AccessCp
import Lemmas.Arith.MixedRadix
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView
import Lemmas.Protocol.NamedBarMemberDone
import Lemmas.Exec.Order.DependencyWitness
import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Export
public import Lemmas.Hw.Tcgen05.TcProgramOrder
import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.CollWg1
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Rescale
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.MiscA
public import Lemmas.Protocol.UnitHandoff
import Lemmas.Protocol.UnitGate
import Lemmas.Protocol.NoIncRingOrder
public import Lemmas.Exec.Order.WaitOrderEnables
public import Lemmas.Protocol.KindRing
public import Lemmas.Protocol.UnitCounted
public import Lemmas.Protocol.UnitItems
public import Lemmas.Protocol.PairTmaRing.Order
public import Lemmas.Protocol.TmaUnitsReach
import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Export
public import Lemmas.Hw.TensorStore.TensorStoreCompleteConsistentReadSource
import Lemmas.Protocol.ClusterTrace
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Out

section

section

public section

/-! # The kinds of the kernel's mbarrier events

From `mbar_use` only: an event that names an mbarrier is an initialization, an arrival, a poll,
a `tcgen05.commit` or a tensor load (`use_kind`). So no event invalidates an mbarrier, none is a
`cp.async` arrival, a linear copy completing on one or a cluster launch control request
(`no_inval`, `no_asyncArrive`, `no_copy`, `no_clc`), and `fam_eq` reads the family and the CTA
off an object's location. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {P : Params} {L : Launch} {X : Execution}

/-- The five kinds of an mbarrier event. -/
@[expose]
def MbarKind (e : Event) (l : Loc) : Prop :=
  (∃ c, e.kind = .mbInit l c) ∨ (∃ tx, MbarRow.Arrive e l tx) ∨ (∃ q, MbarRow.Wait e l q) ∨
    MbarRow.Commit e l ∨ ∃ n, MbarRow.Issue e l n

/-- **The kind of a use.** -/
theorem use_kind {g k : Nat} {e : Event} {l : Loc} (hu : MbarUse L X g k e l) :
    MbarKind e l := by
  rcases hu with ⟨-, ⟨-, j, -, -, hk⟩⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · exact .inl ⟨_, hk⟩
  · cases h with
    | lastStore _ _ hk => exact .inr (.inl ⟨_, hk⟩)
    | coordReady _ _ hk => exact .inr (.inr (.inl ⟨_, hk⟩))
    | qkDone _ _ hk => exact .inr (.inr (.inl ⟨_, hk⟩))
    | coordFree _ _ hk => exact .inr (.inl ⟨_, hk⟩)
    | soReady _ _ hk => exact .inr (.inl ⟨_, hk⟩)
    | svDone _ _ hk => exact .inr (.inr (.inl ⟨_, hk⟩))
  · cases h with
    | qLoad _ _ hk => exact .inr (.inr (.inr (.inr ⟨_, hk⟩)))
    | qArrive _ _ hk => exact .inr (.inl ⟨_, hk⟩)
    | qWait _ _ hk _ => exact .inr (.inr (.inl ⟨_, hk⟩))
    | qCommit _ _ hk => exact .inr (.inr (.inr (.inl hk)))
    | qCopyWait _ _ hk _ => exact .inr (.inr (.inl ⟨_, hk⟩))
    | kvWait _ _ hk => exact .inr (.inr (.inl ⟨_, hk⟩))
    | qkCommit _ _ hk => exact .inr (.inr (.inr (.inl hk)))
    | soWait _ _ hk => exact .inr (.inr (.inl ⟨_, hk⟩))
    | svCommit _ _ hk => exact .inr (.inr (.inr (.inl hk)))
  · cases h with
    | qWait _ _ hk _ => exact .inr (.inr (.inl ⟨_, hk⟩))
    | lastWait _ _ hk _ => exact .inr (.inr (.inl ⟨_, hk⟩))
    | coordWait _ _ hk => exact .inr (.inr (.inl ⟨_, hk⟩))
    | freeWait _ _ hk => exact .inr (.inr (.inl ⟨_, hk⟩))
    | rawLoad _ _ hk => exact .inr (.inr (.inr (.inr ⟨_, hk⟩)))
    | rawArrive _ _ hk => exact .inr (.inl ⟨_, hk⟩)
    | coordFree _ _ hk => exact .inr (.inl ⟨_, hk⟩)
  · cases h with
    | freeWait _ _ hk => exact .inr (.inr (.inl ⟨_, hk⟩))
    | readyArrive _ _ hk => exact .inr (.inl ⟨_, hk⟩)
  · cases h with
    | qWait _ _ hk _ => exact .inr (.inr (.inl ⟨_, hk⟩))
    | rawWait _ _ hk => exact .inr (.inr (.inl ⟨_, hk⟩))
    | svWait _ _ hk => exact .inr (.inr (.inl ⟨_, hk⟩))
    | readyArrive _ _ hk => exact .inr (.inl ⟨_, hk⟩)
    | freeArrive _ _ hk => exact .inr (.inl ⟨_, hk⟩)

variable {m : Mem0}

/-- An mbarrier event of a launched thread is of one of the five kinds. -/
theorem mbar_kind (hX : Consistent L kernel Assumptions.all m X) (hR : MbarRows P L X)
    {i : EvId} {e : Event} {l : Loc} (he : X.get i = some e) (hm : MbarRow.Names e l) :
    MbarKind e l :=
  use_kind (mbar_use hR (V5.Frame.lt_of_get hX he) he hm)

/-- An mbarrier event is not undefined behaviour. -/
theorem notUb_of_kind {e : Event} {l : Loc} (h : MbarKind e l) : ∀ f, e.kind ≠ .ub f := by
  intro f hf
  rcases h with ⟨c, hc⟩ | ⟨tx, hc⟩ | ⟨q, ok, hc⟩ | ⟨s, hc, -⟩ | ⟨n, a, s, hc, -⟩
  · rw [hf] at hc; exact Kind.noConfusion hc
  · unfold MbarRow.Arrive at hc; rw [hf] at hc; exact Kind.noConfusion hc
  all_goals rw [hf] at hc; exact Kind.noConfusion hc

/-- **No event invalidates an mbarrier.** -/
theorem no_inval (hX : Consistent L kernel Assumptions.all m X) (hR : MbarRows P L X)
    (i : EvId) (l : Loc) : ¬ X.MbInval i l := by
  rintro ⟨pc, he⟩
  rcases mbar_kind hX hR he rfl with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩ | ⟨_, hc, -⟩ |
    ⟨_, _, _, hc, -⟩ <;> cases hc

/-- **No event is a `cp.async` arrival.** -/
theorem no_asyncArrive (hX : Consistent L kernel Assumptions.all m X) (hR : MbarRows P L X)
    {i : EvId} {pc : Nat} {l : Loc} {noinc : Bool}
    (he : X.get i = some ⟨pc, .asyncArrive l noinc⟩) : False := by
  rcases mbar_kind hX hR he rfl with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩ | ⟨_, hc, -⟩ |
    ⟨_, _, _, hc, -⟩ <;> cases hc

/-- **No linear copy completes on an mbarrier.** -/
theorem no_copy (hX : Consistent L kernel Assumptions.all m X) (hR : MbarRows P L X)
    {i : EvId} {pc : Nat} {s : AsyncCopy.Spec} {l : Loc} (he : X.get i = some ⟨pc, .copy s⟩)
    (hc : s.completion = .mbarrier l) : False := by
  rcases mbar_kind hX hR he hc with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩ | ⟨_, hc, -⟩ |
    ⟨_, _, _, hc, -⟩ <;> cases hc

/-- **No cluster launch control request targets an mbarrier.** -/
theorem no_clc (hX : Consistent L kernel Assumptions.all m X) (hR : MbarRows P L X)
    {i : EvId} {pc : Nat} {sp : Clc.Spec} {tg : List Nat} {c : Nat}
    (he : X.get i = some ⟨pc, .clcIssue sp tg⟩) (hc : c ∈ tg) : False := by
  rcases mbar_kind hX hR he (l := { sp.mbar with cta := c }) ⟨c, hc, rfl⟩ with
    ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩ | ⟨_, hc, -⟩ |
    ⟨_, _, _, hc, -⟩ <;> cases hc

/-- **An object's location names its family and CTA.** -/
theorem fam_eq {c c' : Nat} {f f' : MbarFam} (h : mbarLoc L c f = mbarLoc L c' f') :
    c = c' ∧ f = f' := by
  simp only [mbarLoc, Loc.mk.injEq, true_and] at h
  exact ⟨h.1, MbarFam.off_inj (by omega)⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # A barrier whose updates are one lane's commits

From the uses of an object alone: when every event naming `l` is an initialization, a poll (with
the parity of its thread's earlier successful polls plus `δ` when the thread is `selected`), or
lane `y`'s `tcgen05.commit` addressing `l`, and the history starts with the initialization of
count 1, `l` is a commit object `MbarRing.Notify.Obj` of `y` (`notify_of_uses`). The main loop's
`qkDone` and `svDone` are such objects. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A barrier of one lane's commits is a commit object.** -/
theorem notify_of_uses (hX : Consistent L kernel Assumptions.all m X) (hR : MbarRows P L X)
    {l : Loc} {y δ : Nat} {sel : Nat → Prop} (hδ : δ ≤ 1) (hinit : PairTmaRing.InitFirst X l 1)
    (hu : ∀ {g k : Nat} {e : Event}, X.get (g, k) = some e → MbarRow.Names e l →
      (∃ c, e.kind = .mbInit l c) ∨
        (∃ q, MbarRow.Wait e l q ∧ (sel g → q % 2 = (okPolls l ((X.tr g).take k) + δ) % 2)) ∨
        g = y ∧ MbarRow.Commit e l) :
    Notify.Obj X l y l δ sel := by
  have ho := hX.tma.2.2.1
  refine ⟨?_, hinit, AsyncCopy.objects_noInval ho (no_inval hX hR) _, ?_, hδ⟩
  · intro r hr
    cases AsyncCopy.record_source ho hr with
    | init _ _ ha => exact .init ha
    | wait hid he ha => exact .poll hid he ha
    | inval hid he _ => exact (no_inval hX hR _ _ ⟨_, he⟩).elim
    | increment _ he _ | arriveOn _ he _ _ _ => exact (no_asyncArrive hX hR he).elim
    | bulk _ he hc _ _ => exact (no_copy hX hR he hc).elim
    | clc _ he _ htg _ => exact (no_clc hX hR he htg).elim
    | @tensor i pc a sp hid he hm ha =>
      obtain ⟨h, j⟩ := i
      rcases hu he hm with ⟨_, hk⟩ | ⟨_, ⟨ok, hk⟩, -⟩ | ⟨-, _, hk, -⟩ <;> cases hk
    | @arrive h j pc tx cnt rel sc hid he ha =>
      rcases hu he rfl with ⟨_, hk⟩ | ⟨_, ⟨ok, hk⟩, -⟩ | ⟨-, _, hk, -⟩ <;> cases hk
    | @commit i pc sp rank hid he ht ha =>
      obtain ⟨h, j⟩ := i
      rcases hu he ⟨rank, ht⟩ with ⟨_, hk⟩ | ⟨_, ⟨ok, hk⟩, -⟩ | ⟨rfl, s, hk, hs, -⟩
      · cases hk
      · cases hk
      · simp only [Kind.tc.injEq, TcKind.commit.injEq] at hk
        subst hk
        exact .commit hid he hs ht ha
  · intro g k pc p acq sc hs he
    rcases hu he rfl with ⟨_, hk⟩ | ⟨q, ⟨ok, hk⟩, hq⟩ | ⟨-, _, hk, -⟩
    · cases hk
    · simp only [Kind.wait.injEq] at hk
      obtain ⟨-, rfl, -⟩ := hk
      exact hq hs
    · cases hk

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # A barrier whose updates are one lane's TMA arrivals and loads

From the uses of an object alone: when every event naming `l` is an initialization, a poll, or
lane `y`'s tensor load of `bytes` bytes or its unit arrival expecting `n · bytes` bytes, and the
history starts with the initialization of count 1, `l` is a `MbarRing.TmaUnits.Obj` of `y`
(`tmaUnits_of_uses`). The query barrier `qTma` (`Protocol/Query/Obj.lean`) and the raw ring's
`rawReady` (`Protocol/Raw/Obj.lean`) are such objects. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A barrier of one lane's tensor loads and expecting arrivals is a `TmaUnits` object.** -/
theorem tmaUnits_of_uses (hX : Consistent L kernel Assumptions.all m X) (hR : MbarRows P L X)
    {l : Loc} {y n bytes : Nat} (hinit : PairTmaRing.InitFirst X l 1)
    (hu : ∀ {g k : Nat} {e : Event}, X.get (g, k) = some e → MbarRow.Names e l →
      (∃ c, e.kind = .mbInit l c) ∨ (∃ q, MbarRow.Wait e l q) ∨
        g = y ∧ (MbarRow.Issue e l bytes ∨ MbarRow.Arrive e l (n * bytes))) :
    TmaUnits.Obj X l y n bytes := by
  have ho := hX.tma.2.2.1
  refine ⟨hinit, AsyncCopy.objects_noInval ho (no_inval hX hR) _, ?_, ?_, ?_⟩
  · intro r hr ha
    cases AsyncCopy.record_source ho hr with
    | init _ _ ha' | inval _ _ ha' | wait _ _ ha' | arrive _ _ ha' | tensor _ _ _ ha'
    | arriveOn _ _ _ _ ha' | bulk _ _ _ _ ha' | commit _ _ _ ha' | clc _ _ _ _ ha' =>
      rw [ha] at ha'; cases ha'
    | increment _ he _ => exact no_asyncArrive hX hR he
  · intro k cnt tx r hr ha
    cases AsyncCopy.record_source ho (List.mem_of_getElem? hr) with
    | init _ _ ha' | inval _ _ ha' | wait _ _ ha' | tensor _ _ _ ha' | increment _ _ ha'
    | bulk _ _ _ _ ha' | clc _ _ _ _ ha' => rw [ha] at ha'; cases ha'
    | arriveOn _ he _ _ _ => exact (no_asyncArrive hX hR he).elim
    | @commit i pc sp rank _ he ht _ =>
      obtain ⟨h, j⟩ := i
      rcases hu he ⟨rank, ht⟩ with ⟨_, hk⟩ | ⟨_, ok, hk⟩ | ⟨-, ⟨_, _, hk, -⟩ | hk⟩ <;> cases hk
    | @arrive h j pc tx' cnt' rel sc hid he ha' =>
      rw [ha] at ha'
      simp only [MBarrier.Action.arrive.injEq] at ha'
      obtain ⟨rfl, rfl⟩ := ha'
      rcases hu he rfl with ⟨_, hk⟩ | ⟨_, ok, hk⟩ | ⟨rfl, ⟨_, _, hk, -⟩ | hk⟩
      · cases hk
      · cases hk
      · cases hk
      · simp only [MbarRow.Arrive, Kind.arrive.injEq] at hk
        obtain ⟨-, rfl, rfl, -, -⟩ := hk
        exact ⟨rfl, rfl, j, pc, rel, sc, hid, he⟩
  · intro k b r hr ha
    cases AsyncCopy.record_source ho (List.mem_of_getElem? hr) with
    | init _ _ ha' | inval _ _ ha' | wait _ _ ha' | arrive _ _ ha' | increment _ _ ha'
    | arriveOn _ _ _ _ ha' | commit _ _ _ ha' => rw [ha] at ha'; cases ha'
    | bulk _ he hc _ _ => exact (no_copy hX hR he hc).elim
    | clc _ he _ htg _ => exact (no_clc hX hR he htg).elim
    | @tensor i pc a sp hid he hm ha' =>
      rw [ha] at ha'
      simp only [MBarrier.Action.completeTx.injEq] at ha'
      obtain ⟨h, j⟩ := i
      rcases hu he hm with ⟨_, hk⟩ | ⟨_, ok, hk⟩ | ⟨rfl, ⟨a', sp', hk, -, hb⟩ | hk⟩
      · cases hk
      · cases hk
      · simp only [Kind.tensorIssue.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        exact ⟨ha'.trans hb, j, pc, _, _, hid, he, hm⟩
      · cases hk

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # A barrier whose updates are its producers' unit arrivals

From the uses of an object alone: when every event naming `l` is an initialization, a poll with
the parity of its thread's earlier successful polls plus `δ`, or a producer's unit arrival without
bytes, and the history starts with the initialization of count `N`, `l` is a `MbarRing.Unit.Obj`
of the producers (`unit_of_uses`). The raw ring's `rawFree` and the index ring's `coordReady` and
`coordFree` are such objects. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A barrier of its producers' unit arrivals is a unit object.** -/
theorem unit_of_uses (hX : Consistent L kernel Assumptions.all m X) (hR : MbarRows P L X)
    {l : Loc} {N δ : Nat} {prod : Fin N → Nat} (hN : 0 < N) (hinj : Function.Injective prod)
    (hδ : δ ≤ 1) (hinit : PairTmaRing.InitFirst X l N)
    (hu : ∀ {g k : Nat} {e : Event}, X.get (g, k) = some e → MbarRow.Names e l →
      (∃ c, e.kind = .mbInit l c) ∨
        (∃ q, MbarRow.Wait e l q ∧ q % 2 = (okPolls l ((X.tr g).take k) + δ) % 2) ∨
        (∃ a, g = prod a) ∧ MbarRow.Arrive e l 0) :
    Unit.Obj X l N prod δ := by
  have ho := hX.tma.2.2.1
  refine ⟨hN, hinj, ?_, hinit, AsyncCopy.objects_noInval ho (no_inval hX hR) _, ?_, hδ⟩
  · intro r hr
    cases AsyncCopy.record_source ho hr with
    | init _ _ ha => exact .init ha
    | wait hid he ha => exact .poll hid he ha
    | inval hid he _ => exact (no_inval hX hR _ _ ⟨_, he⟩).elim
    | increment _ he _ | arriveOn _ he _ _ _ => exact (no_asyncArrive hX hR he).elim
    | bulk _ he hc _ _ => exact (no_copy hX hR he hc).elim
    | clc _ he _ htg _ => exact (no_clc hX hR he htg).elim
    | @tensor i pc a sp hid he hm ha =>
      obtain ⟨h, j⟩ := i
      rcases hu he hm with ⟨_, hk⟩ | ⟨_, ⟨ok, hk⟩, -⟩ | ⟨-, hk⟩ <;> cases hk
    | @commit i pc sp rank hid he ht ha =>
      obtain ⟨h, j⟩ := i
      rcases hu he ⟨rank, ht⟩ with ⟨_, hk⟩ | ⟨_, ⟨ok, hk⟩, -⟩ | ⟨-, hk⟩ <;> cases hk
    | @arrive h j pc tx cnt rel sc hid he ha =>
      rcases hu he rfl with ⟨_, hk⟩ | ⟨_, ⟨ok, hk⟩, -⟩ | ⟨hp, hk⟩
      · cases hk
      · cases hk
      · simp only [MbarRow.Arrive, Kind.arrive.injEq] at hk
        obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hk
        exact .arrive hid hp he ha
  · intro g k pc p acq sc he
    rcases hu he rfl with ⟨_, hk⟩ | ⟨q, ⟨ok, hk⟩, hq⟩ | ⟨-, hk⟩
    · cases hk
    · simp only [Kind.wait.injEq] at hk
      obtain ⟨-, rfl, -⟩ := hk
      exact hq
    · cases hk

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end

section

section

section
public section

/-! # N3: barrier 0 publishes what a thread did before it

The CTA barrier 0 orders an event of a thread `g` before its first barrier-0 event before every
event of a thread `h` of the CTA after its first barrier-0 event (`bar0_pub`, base causality).
Each thread's first barrier-0 event is `bar.sync 0` of the whole CTA (`startup_bar0`).

**Input (`Bar0Rows`, not an export yet).** The handoff needs two facts of every thread's whole
trace, not only its startup part:

* `count`: every arrival on barrier 0 of a launched thread passes no thread count (the roles after
  the startup use named barriers whose ids are registers, so this is a row of each role: its
  barrier events name a barrier other than 0, or barrier 0 without a count; owed by every role
  lane, through a `Common/Export` bar row);
* `exit`: a thread's `exit` follows a barrier-0 event of it (the startup has no `exit` before its
  `bar.sync 0`; owed by lane A, from `startup_view`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The barrier-0 rows the publication needs** (proposed exports; see the header). -/
structure Bar0Rows (L : Launch) (X : Execution) : Prop where
  count : ∀ {e : EvId} {pc : Nat} {cnt : Option Nat}, X.IsBarArrival e 0 cnt pc →
    e.1 < L.threads → cnt = none
  exit : ∀ {g j pc : Nat}, g < L.threads → X.get (g, j) = some ⟨pc, .exit⟩ →
    0 < ((X.tr g).take j).countP isBar0

theorem isBar0_eq : isBar0 = Execution.isBarId 0 := by
  funext e
  obtain ⟨pc, k⟩ := e
  cases k <;> try rfl
  rename_i id _ _
  cases id <;> rfl

/-- Barrier 0's arrivals: every launched thread of the CTA's 12 warps, without a count. -/
theorem bar0_sources (hp : Pre P L m) (hB : Bar0Rows L X) :
    NamedBar.Sources L X none (Finset.range 12) 0 := fun e pc cnt ha hlt => by
  have hb := hp.block
  refine ⟨Finset.mem_range.mpr ?_, hB.count ha hlt⟩
  rw [hb]
  omega

/-- Barrier 0's shape: the 12 warps of the CTA. -/
theorem bar0_shape (hp : Pre P L m) : NamedBar.Shape L none (Finset.range 12) 0 :=
  have hb := hp.block
  { pos := by simp
    target := by rw [hb]; rfl
    bound := fun w hw => by rw [hb]; simpa using hw
    id_lt := by decide }

private theorem first_bar0 {events : List Event}
    (h : 0 < events.countP (Execution.isBarId 0)) :
    ∃ i pc cnt mode, events[i]? = some ⟨pc, .bar 0 cnt mode⟩ ∧
      (events.take i).countP (Execution.isBarId 0) = 0 := by
  obtain ⟨i, ⟨pc, kind⟩, hi, hk, ho⟩ :=
    MbarRing.Slot.exists_nth_countP (Execution.isBarId 0) (c := 0) h
  cases kind <;> simp only [Execution.isBarId, Bool.false_eq_true, beq_iff_eq] at hk
  obtain rfl := hk
  exact ⟨i, pc, _, _, hi, ho⟩

/-- **N3: barrier 0's publication.** An event of `g` before its first barrier-0 event happens
before every event of a thread `h` of its CTA after `h`'s first barrier-0 event. -/
theorem bar0_pub (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hB : Bar0Rows L X) {g h e f : Nat} (hcta : SameCta L g h)
    (he0 : ((X.tr g).take (e + 1)).countP isBar0 = 0) (hf : f < (X.tr h).length)
    (hf0 : 0 < ((X.tr h).take f).countP isBar0) :
    baseCausality L X (g, e) (h, f) := by
  have hb := hp.block
  have hS := bar0_sources hp hB
  have hG := bar0_shape (L := L) hp
  rw [isBar0_eq] at he0 hf0
  obtain ⟨j, pc, cnt, mode, hj, hord⟩ := first_bar0 hf0
  have hjf : j < f := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take] at this
    omega
  have hget : X.get (h, j) = some ⟨pc, .bar 0 cnt mode⟩ := by
    change (X.tr h)[j]? = _
    rw [List.getElem?_take, ite_eq_left hjf] at hj
    exact hj
  rw [List.take_take, Nat.min_eq_left hjf.le] at hord
  have hm := (startup_bar0 hp hX hFw hget rfl (by rwa [isBar0_eq])).2.1
  subst mode
  have hw : (g % L.block) / 32 ∈ Finset.range 12 := by
    have := Nat.mod_lt g (show 0 < L.block by omega)
    rw [Finset.mem_range]
    omega
  have hsync : X.IsBarrier (h, j) 0 cnt pc := hget
  have hpassed : j + 1 < (X.tr h).length := by omega
  obtain ⟨i, pci, mi, hi, hoi⟩ :=
    hS.member_arrival_any hX hG hsync hpassed hcta.2.2 hw (by
      rintro ⟨k, pck, hex⟩
      have hcount := hB.exit hcta.1 hex
      rw [isBar0_eq] at hcount
      have hle := (List.take_sublist k (X.tr g)).countP_le (p := Execution.isBarId 0)
      obtain ⟨i, pci, cnti, mi, hi, hoi⟩ :=
        first_bar0 (show 0 < (X.tr g).countP (Execution.isBarId 0) by omega)
      have hcnt := hB.count (e := (g, i)) ⟨mi, hi⟩ hcta.1
      subst cnti
      exact ⟨i, pci, mi, hi, hoi.trans hord.symm⟩)
  simp only at hoi
  have hei : e < i := by
    by_contra! hle
    have := Frame.Handoff.countP_take_succ_ge (P := Execution.isBarId 0) (es := X.tr g)
      hi (by simp [Execution.isBarId]) hle
    omega
  exact hS.arrive_sync_baseCausality hX hG hcta hi hsync hpassed hoi hei hjf hf

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # The startup's side of the mbarrier channel: initialization before barrier 0

From the startup's export rows only (`Startup/Export/{Mbar,Coll}.lean`), over a launched thread
`g` of a consistent, followed execution and its events before its first barrier-0 event:

* `init_once`: the thread initializes an object at most once (the order `MbarFam.ofInit` is
  injective and the thread's initialization count rises at each);
* `won_inits`: a thread that won the election at pc 31 and passes barrier 0 initializes every one
  of the 23 objects of its CTA, with the object's count, before its barrier-0 event;
* `use_after_bar0`: an event that names an mbarrier and is no initialization follows a
  barrier-0 event of its thread.

What `noUninit.whole` still needs beyond these (see the report of lane A): (N1) every other role's
Mbar row: no initialization after barrier 0; (N2) the shuffle row: only warp 0 of a CTA reaches
the elections (the warp word lane 0 sends), so by `elect_leader` one thread of the CTA
initializes; (N3) the CTA barrier's publication (`Frame.Handoff.of_bar`): barrier 0's sources are
the 384 threads of the CTA by `bar.sync`, so an initialization before the initializer's barrier
is published to every event after the user's barrier. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The prefix count before a later position is at least the count before an earlier one plus
the earlier event's. -/
private theorem count_lt {p : Event → Bool} {i k : Nat} {e : Event} (he : X.get (g, i) = some e)
    (hp : p e = true) (hik : i < k) :
    ((X.tr g).take i).countP p + 1 ≤ ((X.tr g).take k).countP p := by
  have h := Frame.Handoff.countP_take_succ_ge (es := X.tr g) (e := k - 1) he hp (by omega)
  rwa [show k - 1 + 1 = k by omega] at h

private theorem count_mono {p : Event → Bool} {i k : Nat} (hik : i ≤ k) :
    ((X.tr g).take i).countP p ≤ ((X.tr g).take k).countP p :=
  (List.take_sublist_take_left (l := X.tr g) hik).countP_le

/-- The object's offset names the family. -/
private theorem loc_inj {c : Nat} {f f' : MbarFam} (h : mbarLoc L c f = mbarLoc L c f') :
    f = f' := by
  simp only [mbarLoc, Loc.mk.injEq, true_and] at h
  exact MbarFam.off_inj (by omega)

/-- **The startup initializes an object at most once per thread.** -/
theorem init_once (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {i k pci pck : Nat} {l : Loc} {ci ck : Nat}
    (hi : X.get (g, i) = some ⟨pci, .mbInit l ci⟩) (hk : X.get (g, k) = some ⟨pck, .mbInit l ck⟩)
    (h0i : ((X.tr g).take i).countP isBar0 = 0) (h0k : ((X.tr g).take k).countP isBar0 = 0) :
    i = k := by
  obtain ⟨j1, hl1, -, hc1⟩ := startup_mbInit hp hX hFw hi rfl h0i
  obtain ⟨j2, hl2, -, hc2⟩ := startup_mbInit hp hX hFw hk rfl h0k
  have hf := loc_inj (hl1.symm.trans hl2)
  obtain ⟨j, -, huniq⟩ := MbarFam.ofInit_bij (MbarFam.ofInit j1)
  have hj : j1 = j2 := (huniq j1 rfl).trans (huniq j2 hf.symm).symm
  subst hj
  rcases Nat.lt_trichotomy i k with h | h | h
  · have := count_lt (p := isMbInit) hi rfl h
    omega
  · exact h
  · have := count_lt (p := isMbInit) hk rfl h
    omega

/-- **A thread that won the election at pc 31 initializes every object of its CTA before its
barrier-0 event.** -/
theorem won_inits (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {j kb pcj pcb mk inst : Nat} {cnt : Option Nat} {mode : BarMode}
    (hj : X.get (g, j) = some ⟨pcj, .elect mk inst (PTX.laneOf L g)⟩) (hpc : pcj = 31)
    (hb : X.get (g, kb) = some ⟨pcb, .bar 0 cnt mode⟩)
    (h0j : ((X.tr g).take j).countP isBar0 = 0) (h0 : ((X.tr g).take kb).countP isBar0 = 0)
    (f : MbarFam) :
    ∃ i < kb, ∃ pc, X.get (g, i) = some ⟨pc, .mbInit (mbarLoc L (g / L.block) f) f.count⟩ := by
  -- the election is before the barrier
  have hjb : j < kb := by
    rcases Nat.lt_or_ge j kb with h | h
    · exact h
    · rcases Nat.eq_or_lt_of_le h with h | h
      · subst h; rw [hb] at hj; cases hj
      · have := count_lt (p := isBar0) hb rfl h
        omega
  -- the event after the election is an initialization, so the barrier's count is 23
  have hlen : j + 1 < (X.tr g).length := by
    have hb' : (X.tr g)[kb]? = some ⟨pcb, .bar 0 cnt mode⟩ := hb
    have := (List.getElem?_eq_some_iff.mp hb').1
    omega
  obtain ⟨e', he'⟩ : ∃ e', X.get (g, j + 1) = some e' :=
    ⟨_, List.getElem?_eq_getElem hlen⟩
  have h23 : ((X.tr g).take kb).countP isMbInit = 23 := by
    rcases startup_won hp hX hFw hj rfl hpc h0j he' with hk' | ⟨fl, hk'⟩
    · obtain ⟨-, -, hn⟩ := startup_bar0 hp hX hFw hb rfl h0
      rcases Nat.eq_or_lt_of_le (show j + 1 ≤ kb by omega) with h | h
      · subst h; rw [hb] at he'; cases he'; cases hk'
      · have := count_lt (p := isMbInit) he' (by simp [isMbInit, hk']) h
        omega
    · obtain ⟨pc', kd⟩ := e'
      simp only at hk'
      subst hk'
      have := ubLast hX he' hb
      have hk : kb = j + 1 := by omega
      subst hk
      rw [hb] at he'
      cases he'
  -- the initialization of `f` is the one with its index in the order
  obtain ⟨jf, hjf, -⟩ := MbarFam.ofInit_bij f
  obtain ⟨i, ev, hiev, hpi, hci⟩ := MbarRing.Slot.exists_nth_countP isMbInit
    (xs := (X.tr g).take kb) (c := jf.val) (by omega)
  have hikb : i < kb := by
    have := (List.getElem?_eq_some_iff.mp hiev).1
    simp only [List.length_take] at this
    omega
  rw [List.take_take, Nat.min_eq_left hikb.le] at hci
  have hget : X.get (g, i) = some ev := by
    change (X.tr g)[i]? = some ev
    rw [← hiev, List.getElem?_take_of_lt hikb]
  obtain ⟨pc, kd⟩ := ev
  cases kd <;> simp [isMbInit] at hpi
  rename_i l c
  have h0i : ((X.tr g).take i).countP isBar0 = 0 :=
    Nat.eq_zero_of_le_zero (h0 ▸ count_mono hikb.le)
  obtain ⟨j', hl, hc, hcount⟩ := startup_mbInit hp hX hFw hget rfl h0i
  have : j' = jf := Fin.ext (hcount.symm.trans hci)
  subst this
  subst hjf
  exact ⟨i, hikb, pc, by rw [hget, hl, hc]⟩

/-- **A use of an mbarrier follows its thread's barrier-0 event.** -/
theorem use_after_bar0 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k : Nat} {e : Event} {l : Loc} (he : X.get (g, k) = some e)
    (hm : MbarRow.Names e l) (hni : ∀ c, e.kind ≠ .mbInit l c) :
    0 < ((X.tr g).take k).countP isBar0 := by
  rcases Nat.eq_zero_or_pos (((X.tr g).take k).countP isBar0) with h | h
  · obtain ⟨c, hc⟩ := startup_mbarOf hp hX hFw he hm h
    exact absurd hc (hni c)
  · exact h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # Every object is initialized first

* **N1** (`init_startup`, from `MbarRows`): an initialization by a launched thread is a startup
  use: the thread is in warp 0 and initializes the family `MbarFam.ofInit j` of its CTA with its
  count (the rows of the other roles have no initialization). Every use names an object of the
  thread's CTA (`use_cta`).
* Two threads of a CTA that won the election at pc 31 (full mask, `startup_elect`) are one thread
  (`won_unique`: warp 0 by N1, `elect_winner`); a thread initializes an object once before its
  barrier 0 (`init_once`), so an object has one initialization (`init_unique`).
* With barrier 0's publication (N3, `bar0_pub`) every other use of the object follows it
  (`use_after_bar0`), and the initialization exists (`won_inits` of the CTA's winner): the object's
  first record is its one initialization, `PairTmaRing.InitFirst X (mbarLoc L c f) f.count`
  (`initFirst`).

**Inputs not exported yet** (`InitRows`, lane A, from `startup_view`): an initialization is
before its thread's first barrier-0 event and after the thread's won election at pc 31 (`won`;
`startup_won` is the converse direction), and a thread past barrier 0 has a winner of the pc-31
election in its CTA that reaches barrier 0 (`winner`: barrier 0 needs warp 0, whose lanes elect
at pc 31). N3's inputs are `Bar0Rows` (`Protocol/Mbar/Bar0.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The startup facts the objects need beyond lane A's exports** (proposed exports). -/
structure InitRows (L : Launch) (X : Execution) : Prop where
  won : ∀ {g k n : Nat} {e : Event} {l : Loc}, g < L.threads → X.get (g, k) = some e →
    e.kind = .mbInit l n → ((X.tr g).take k).countP isBar0 = 0 ∧
      ∃ j < k, ∃ mk inst, X.get (g, j) = some ⟨31, .elect mk inst (PTX.laneOf L g)⟩
  winner : ∀ {h f : Nat}, h < L.threads →
    (f < (X.tr h).length ∨ (f = (X.tr h).length ∧ Step.Released L X h)) →
    0 < ((X.tr h).take f).countP isBar0 →
    ∃ g j kb mk inst pcb cnt mode, g / L.block = h / L.block ∧
      X.get (g, j) = some ⟨31, .elect mk inst (PTX.laneOf L g)⟩ ∧
      X.get (g, kb) = some ⟨pcb, .bar 0 cnt mode⟩ ∧ ((X.tr g).take j).countP isBar0 = 0 ∧
      ((X.tr g).take kb).countP isBar0 = 0

/-- **Every use names an object of its thread's CTA.** -/
theorem use_cta {g k : Nat} {e : Event} {l : Loc} (hu : MbarUse L X g k e l) :
    ∃ f, l = MbarRow.loc L g f := by
  rcases hu with ⟨-, ⟨-, j, -, hl, -⟩⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · exact ⟨_, hl⟩
  all_goals cases h <;> exact ⟨_, ‹l = MbarRow.loc L g _›⟩

/-- **N1: only the startup initializes.** -/
theorem init_startup (hR : MbarRows P L X) {g k n : Nat} {e : Event} {l : Loc}
    (hg : g < L.threads) (he : X.get (g, k) = some e) (hk : e.kind = .mbInit l n) :
    MbarRow.warp L g = 0 ∧ ∃ j : Fin 23, l = MbarRow.loc L g (MbarFam.ofInit j) ∧
      n = (MbarFam.ofInit j).count := by
  have hm : MbarRow.Names e l := by
    obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    rfl
  rcases mbar_use hR hg he hm with ⟨-, ⟨hw, j, -, hl, hk'⟩⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ |
    ⟨-, h⟩ | ⟨-, h⟩
  · rw [hk] at hk'
    simp only [Kind.mbInit.injEq] at hk'
    exact ⟨hw, j, hl, hk'.2⟩
  all_goals
    cases h <;> simp_all [MbarRow.Wait, MbarRow.Arrive, MbarRow.Commit, MbarRow.Issue]

/-- The issuer of a record of `l` names `l`, and initializes it only for an initialization. -/
theorem record_issuer (hX : Consistent L kernel Assumptions.all m X) {l : Loc}
    {r} (hr : r ∈ X.objects l) :
    ∃ ev, X.get r.id.issuer = some ev ∧ MbarRow.Names ev l ∧
      ((∃ c, ev.kind = .mbInit l c) → ∃ n, r.action = .init n) := by
  have hn : ∀ {k : Kind}, (∀ c, k ≠ .mbInit l c) →
      (∃ c, k = .mbInit l c) → ∃ n, r.action = .init n := fun hk ⟨c, h⟩ => (hk c h).elim
  cases AsyncCopy.record_source hX.tma.2.2.1 hr with
  | init hid he ha => rw [hid]; exact ⟨_, he, rfl, fun _ => ⟨_, ha⟩⟩
  | inval hid he _ => rw [hid]; exact ⟨_, he, rfl, hn nofun⟩
  | arrive hid he _ => rw [hid]; exact ⟨_, he, rfl, hn nofun⟩
  | wait hid he _ => rw [hid]; exact ⟨_, he, rfl, hn nofun⟩
  | increment hid he _ => rw [hid]; exact ⟨_, he, rfl, hn nofun⟩
  | tensor hid he hm _ => rw [hid]; exact ⟨_, he, hm, hn nofun⟩
  | arriveOn hid he hm _ _ => rw [hid]; exact ⟨_, he, hm.symm, hn nofun⟩
  | bulk hid he hc _ _ => rw [hid]; exact ⟨_, he, hc, hn nofun⟩
  | commit hid he ht _ => rw [hid]; exact ⟨_, he, ⟨_, ht⟩, hn nofun⟩
  | clc hid he hm htg _ => rw [hid]; exact ⟨_, he, ⟨_, htg, hm⟩, hn nofun⟩

/-- A family's count is a valid arrival count. -/
theorem count_valid (f : MbarFam) : MBarrier.validCount f.count := by
  cases f <;> simp only [MbarFam.count, MBarrier.validCount, MBarrier.limit] <;> omega

/-- No barrier-0 event before a later position leaves none before an earlier one. -/
theorem bar0_none {g k k' : Nat} (hkk : k ≤ k') (h : ((X.tr g).take k').countP isBar0 = 0) :
    ((X.tr g).take k).countP isBar0 = 0 :=
  Nat.eq_zero_of_le_zero (h ▸ (List.take_sublist_take_left (l := X.tr g) hkk).countP_le)

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X)
include hp hX hFw hR

omit hR in
/-- **Two initializing threads of one CTA that won the election at pc 31 are one thread.** -/
theorem won_unique {g g' j j' mk mk' inst inst' : Nat} (hc : g / L.block = g' / L.block)
    (hg : g < L.threads) (hg' : g' < L.threads) (hw : MbarRow.warp L g = 0)
    (hw' : MbarRow.warp L g' = 0)
    (hj : X.get (g, j) = some ⟨31, .elect mk inst (PTX.laneOf L g)⟩)
    (hj' : X.get (g', j') = some ⟨31, .elect mk' inst' (PTX.laneOf L g')⟩)
    (h0 : ((X.tr g).take j).countP isBar0 = 0) (h0' : ((X.tr g').take j').countP isBar0 = 0) :
    g = g' := by
  obtain ⟨hm, -⟩ := startup_elect hp hX hFw hj rfl h0
  obtain ⟨hm', -⟩ := startup_elect hp hX hFw hj' rfl h0'
  subst hm hm'
  have hb := hp.block
  have hx := tidOf_x_eq hp g
  have hx' := tidOf_x_eq hp g'
  simp only [MbarRow.warp] at hw hw'
  have hs : SameWarp L g g' := ⟨⟨hg, hg', hc⟩, by rw [hb]; omega⟩
  exact sameWarp_eq_of_lane_eq hs (elect_winner hX (e := (g, j)) (f := (g', j')) hj hj' hs)

/-- **An object has one initialization**, with the family's count. -/
theorem init_unique (hI : InitRows L X) {c : Nat} {f : MbarFam} {i i' : EvId}
    {pc pc' n n' : Nat} (hi : X.get i = some ⟨pc, .mbInit (mbarLoc L c f) n⟩)
    (hi' : X.get i' = some ⟨pc', .mbInit (mbarLoc L c f) n'⟩) :
    i = i' ∧ n = f.count := by
  obtain ⟨g, k⟩ := i
  obtain ⟨g', k'⟩ := i'
  have hg := V5.Frame.lt_of_get hX hi
  have hg' := V5.Frame.lt_of_get hX hi'
  obtain ⟨hw, j, hl, hn⟩ := init_startup hR hg hi rfl
  obtain ⟨hw', j', hl', -⟩ := init_startup hR hg' hi' rfl
  obtain ⟨hc, hf⟩ := fam_eq hl
  obtain ⟨hc', -⟩ := fam_eq hl'
  obtain ⟨h0, a, ha, mk, inst, hja⟩ := hI.won hg hi rfl
  obtain ⟨h0', a', ha', mk', inst', hja'⟩ := hI.won hg' hi' rfl
  have hgg := won_unique hp hX hFw (hc.symm.trans hc') hg hg' hw hw' hja hja'
    (bar0_none ha.le h0) (bar0_none ha'.le h0')
  subst hgg
  refine ⟨by rw [init_once hp hX hFw hi hi' h0 h0'], ?_⟩
  rw [hn, hf]

/-- **Every object is initialized first**: the first record of `mbarLoc L c f` is its one
initialization, with the family's count, by the CTA's winner of the pc-31 election. -/
theorem initFirst (hI : InitRows L X) (hB : Bar0Rows L X) (c : Nat) (f : MbarFam) :
    PairTmaRing.InitFirst X (mbarLoc L c f) f.count := by
  intro r hr
  obtain ⟨ev, hget, hm, -⟩ := record_issuer hX hr
  generalize r.id.issuer = u at hget
  obtain ⟨h, k⟩ := u
  have hh := V5.Frame.lt_of_get hX hget
  obtain ⟨f', hl⟩ := use_cta (mbar_use hR hh hget hm)
  obtain ⟨hch, -⟩ := fam_eq hl
  -- an initialization of the object before its thread's first barrier-0 event
  obtain ⟨g0, i0, pc0, he0, h00⟩ : ∃ g0 i0 pc0,
      X.get (g0, i0) = some ⟨pc0, .mbInit (mbarLoc L c f) f.count⟩ ∧
        ((X.tr g0).take (i0 + 1)).countP isBar0 = 0 := by
    by_cases hi : ∃ n, ev.kind = .mbInit (mbarLoc L c f) n
    · obtain ⟨n, hn⟩ := hi
      obtain ⟨pce, kd⟩ := ev
      simp only at hn
      subst hn
      obtain ⟨-, hn'⟩ := init_unique hp hX hFw hR hI hget hget
      subst hn'
      obtain ⟨h0, -⟩ := hI.won hh hget rfl
      refine ⟨h, k, pce, hget, ?_⟩
      have hEvent := hget
      change (X.tr h)[k]? = _ at hEvent
      simpa [List.take_add_one, hEvent, isBar0] using h0
    · have hpos := use_after_bar0 hp hX hFw hget hm (fun c' hc => hi ⟨c', hc⟩)
      have hlen : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp hget).1
      obtain ⟨g, j, kb, mk, inst, pcb, cnt, mode, hcg, hj, hb, h0j, h0b⟩ :=
        hI.winner hh (.inl hlen) hpos
      obtain ⟨i, hikb, pc, hgi⟩ := won_inits hp hX hFw hj rfl hb h0j h0b f
      rw [hcg, ← hch] at hgi
      exact ⟨g, i, pc, hgi, bar0_none hikb h0b⟩
  have hg0 := V5.Frame.lt_of_get hX he0
  obtain ⟨-, j0, hl0, -⟩ := init_startup hR hg0 he0 rfl
  obtain ⟨hc0, -⟩ := fam_eq hl0
  refine initFirst_of_published hX ⟨pc0, he0⟩ (count_valid f)
    (fun i pc n hi => init_unique hp hX hFw hR hI hi he0) (fun s hs hn => ?_) _ hr
  obtain ⟨ev', hget', hm', hnot⟩ := record_issuer hX hs
  generalize s.id.issuer = u' at hget' ⊢
  obtain ⟨h', k'⟩ := u'
  have hh' := V5.Frame.lt_of_get hX hget'
  have hpos := use_after_bar0 hp hX hFw hget' hm' (fun c' hc => by
    obtain ⟨n, hn'⟩ := hnot ⟨c', hc⟩
    exact hn n hn')
  obtain ⟨f'', hl'⟩ := use_cta (mbar_use hR hh' hget' hm')
  obtain ⟨hch', -⟩ := fam_eq hl'
  refine .inl (bar0_pub hp hX hFw hB ⟨hg0, hh', hc0.symm.trans hch'⟩ h00
    (List.getElem?_eq_some_iff.mp (show (X.tr h')[k']? = some ev' from hget')).1 hpos)
end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

end

section

public section

/-! # An mbarrier of a lane past barrier 0 has records

A lane past barrier 0 has a lane of its CTA that won the startup's election and reached
barrier 0 (`InitRows.winner`); that lane initialized every mbarrier of the CTA (`won_inits`), so
each object has its initialization record (`objects_ne`). A blocked poll's object then has a
final state (`Unit.final_of_init`, `Notify.Obj.final`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The CTA's mbarriers have records** once a lane of the CTA is past barrier 0. -/
theorem objects_ne (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hI : InitRows L X) {g k : Nat} (hg : g < L.threads)
    (hpass : k < (X.tr g).length ∨ (k = (X.tr g).length ∧ Step.Released L X g))
    (hb0 : 0 < ((X.tr g).take k).countP isBar0) (f : MbarFam) :
    X.objects (mbarLoc L (g / L.block) f) ≠ [] := by
  obtain ⟨g0, j0, kb, mk, inst, pcb, cnt, mode, hcg, hj, hb, h0j, h0b⟩ := hI.winner hg hpass hb0
  obtain ⟨i, -, pci, hgi⟩ := won_inits hp hX hFw hj rfl hb h0j h0b f
  rw [hcg] at hgi
  obtain ⟨_, r, hr0, -⟩ := init_record_of_actual_get hX hgi
  intro hnil
  rw [hnil] at hr0
  simp at hr0

/-- **An mbarrier of the CTA of a lane past barrier 0 has a final state**: its history starts
with its one initialization and holds no invalidation. -/
theorem objects_final (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    {g k : Nat} (hg : g < L.threads)
    (hpass : k < (X.tr g).length ∨ (k = (X.tr g).length ∧ Step.Released L X g))
    (hb0 : 0 < ((X.tr g).take k).countP isBar0) (f : MbarFam) :
    ∃ st, MBarrier.stateBefore (X.objects (mbarLoc L (g / L.block) f))
      (X.objects (mbarLoc L (g / L.block) f)).length = some st := by
  obtain ⟨-, -, ho, -⟩ := hX.tma
  exact MbarRing.Unit.final_of_init hX (initFirst hp hX hFw hR hI hB _ f)
    (AsyncCopy.objects_noInval ho (no_inval hX hR) _) (objects_ne hp hX hFw hI hg hpass hb0 f)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The writers of a Tensor Memory cell, by column class

From the Tensor Memory rows only (`TmemRows`), a write of a cell (`TcMma.TmemWrite`) is one of
(`writer_cases`), in the writer's own CTA:

* a QK MMA (`QkW`: D at 400, A at `256 + 8 k`), the cell in columns `[400, 464)`;
* a PV MMA (`PvW b`: D at `b = 128 (k % 2)`), the cell in columns `[b, b + 128)`;
* copy `k` (`CpW k`), the cell in columns `[256 + 8 k, 264 + 8 k)`;
* a store of warpgroup 0 (`StW`), the cell in columns `[0, 256)` and in the writer's lane
  `x.1 % 384`.

The kernel fires no shift (`no_shift_of_code`). An MMA of the rows writes every cell it may
read: an accumulator read is a write of the same MMA (`acc_write`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

namespace TmRace

/-- A QK MMA of the MMA lane. -/
@[expose]
def QkW (L : Launch) (X : Execution) (x : EvId) (k : Nat) : Prop :=
  ∃ pc s, k < 16 ∧ X.get x = some ⟨pc, .tc (.mma 400 s (k != 0) [0, 0, 0, 0])⟩ ∧
    MmaOn L x.1 pc ∧ TmemRow.MmaOps L x.1 s (some (256 + 8 * k)) TmemRow.qkIdesc

/-- A PV MMA of the MMA lane with D at column `b`. -/
@[expose]
def PvW (L : Launch) (X : Execution) (x : EvId) (b : Nat) : Prop :=
  ∃ pc s acc, X.get x = some ⟨pc, .tc (.mma b s acc [0, 0, 0, 0])⟩ ∧ MmaOn L x.1 pc ∧
    TmemRow.MmaOps L x.1 s none TmemRow.pvIdesc

/-- Copy `k` of the MMA lane. -/
@[expose]
def CpW (L : Launch) (X : Execution) (x : EvId) (k : Nat) : Prop :=
  ∃ pc c, k < 16 ∧ X.get x = some ⟨pc, .tc (.cp c)⟩ ∧ MmaOn L x.1 pc ∧
    c.address = 256 + 8 * k ∧ c.shape = .s128x256b

/-- A `32x32b` store of warpgroup 0. -/
@[expose]
def StW (L : Launch) (X : Execution) (x : EvId) : Prop :=
  ∃ pc a vals, X.get x = some ⟨pc, .tc (.st a vals .s32x32b)⟩ ∧ warp L x.1 < 4

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A `tcgen05` event of a launched lane: warpgroup 0's, the MMA warp's, or a paired
resource operation. -/
theorem tc_role (hR : TmemRows P L X) {g k : Nat} {e : Event} {c : TcKind} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hk : e.kind = .tc c) :
    (Wg0At L g e.pc ∧ TmemRow.Wg0Tc e) ∨ (MmaAt L g e.pc ∧ TmemRow.MmaTc L g e) ∨
      ∃ grp dst act, c = .resource grp dst act := by
  rcases hR.place hg he hk with h | h | h | h | h | h | h
  · obtain ⟨-, ⟨d, hk'⟩ | hk'⟩ := hR.startup hg he h hk <;> rw [hk] at hk' <;> cases hk' <;>
      exact .inr (.inr ⟨_, _, _, rfl⟩)
  · exact .inl ⟨h, hR.wg0 hg he h hk⟩
  · exact (hR.wg1 hg he h hk).elim
  · exact .inr (.inl ⟨h, hR.mma hg he h hk⟩)
  · exact (hR.tma hg he h hk).elim
  · exact (hR.index hg he h hk).elim
  · exact (hR.dequant hg he h hk).elim

/-- The descriptor of either MMA word has group one. -/
theorem ops_group {g : Nat} {s : TcMma.OperandSpec} {aT : Option Nat} {i : Nat}
    (hi : i = TmemRow.qkIdesc ∨ i = TmemRow.pvIdesc) (hs : TmemRow.MmaOps L g s aT i) :
    s.descriptor.group = .one := by
  obtain ⟨-, hd, -⟩ := hs
  rcases hi with rfl | rfl
  · have h := TmemRow.qk_desc
    rw [hd] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, hz, -⟩ := h
    cases hgr : s.descriptor.group <;> simp_all [CtaGroup.size]
  · have h := TmemRow.pv_desc
    rw [hd] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, hz, -⟩ := h
    cases hgr : s.descriptor.group <;> simp_all [CtaGroup.size]

/-- The descriptor of either MMA word has M 64. -/
theorem ops_m64 {g : Nat} {s : TcMma.OperandSpec} {aT : Option Nat} {i : Nat}
    (hi : i = TmemRow.qkIdesc ∨ i = TmemRow.pvIdesc) (hs : TmemRow.MmaOps L g s aT i) :
    s.descriptor.m = 64 := by
  obtain ⟨-, hd, -⟩ := hs
  rcases hi with rfl | rfl
  · have h := TmemRow.qk_desc
    rw [hd] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hm, -⟩ := h
    exact hm
  · have h := TmemRow.pv_desc
    rw [hd] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hm, -⟩ := h
    exact hm

/-- **The CTAs of an MMA of the rows are the issuing CTA.** -/
theorem ops_cta (hp : Pre P L m) {g : Nat} (hg : g < L.threads) {s : TcMma.OperandSpec}
    {aT : Option Nat} {i : Nat} (hi : i = TmemRow.qkIdesc ∨ i = TmemRow.pvIdesc)
    (hs : TmemRow.MmaOps L g s aT i) : s.lowCta = g / L.block ∧ s.highCta = g / L.block := by
  have hgr := ops_group hi hs
  obtain ⟨-, -, ctas, hc, hlo, hhi⟩ := hs
  have hb : 0 < L.block := by rw [hp.block]; decide
  have hlt : g / L.block < L.grid := (Nat.div_lt_iff_lt_mul hb).2 hg
  rw [hgr, ctaGroup_self hp hlt] at hc
  cases hc
  simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hlo hhi
  exact ⟨hlo.symm, hhi.symm⟩

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hR : TmemRows P L X)
include hp hX hR

/-- **The writers of a cell, by column class**, in the writer's CTA. -/
theorem writer_cases {x : EvId} {cell : TcMma.Cell} (hw : TcMma.TmemWrite L X x cell) :
    cell.cta = x.1 / L.block ∧
      ((∃ k, QkW L X x k ∧ 400 ≤ cell.column ∧ cell.column < 464) ∨
        (∃ b, PvW L X x b ∧ b ≤ 128 ∧ b % 128 = 0 ∧ b ≤ cell.column ∧ cell.column < b + 128) ∨
        (∃ k, CpW L X x k ∧ 256 + 8 * k ≤ cell.column ∧ cell.column < 264 + 8 * k) ∨
        (StW L X x ∧ cell.column < 256 ∧ cell.lane = x.1 % 384)) := by
  obtain ⟨g, i⟩ := x
  rcases hw with ⟨d, s, acc, mask, row, col, ⟨pc, he⟩, hc⟩ |
    ⟨a, vals, sh, j, ⟨pc, he⟩, hj, rfl⟩ | ⟨c, cta, index, lane, ⟨pc, he⟩, hcta, -, -, rfl⟩ |
    ⟨sp, ⟨pc, he⟩, -⟩
  · have hg := V5.Frame.lt_of_get hX he
    rcases tc_role hR hg he rfl with ⟨-, hW⟩ | ⟨hat, hM⟩ | ⟨_, _, _, hc'⟩
    · rcases hW with h | h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨-, _, _, h⟩ <;> cases h
    · rcases hM with h | ⟨_, _, -, -, h, -⟩ | ⟨_, h, -⟩ | ⟨s', k, hk, hpc, h, hops⟩ |
        ⟨s', acc', k, hk, hpc, h, -, hops⟩ <;> cases h
      · obtain ⟨hlo, -⟩ := ops_cta hp hg (.inl rfl) hops
        obtain ⟨hcc, h1, h2⟩ := TmemRow.qk_resultCell hops (TmemRow.writeCell_result hc)
        refine ⟨hcc.trans hlo, .inl ⟨k, ⟨pc, _, hk, he, ⟨hat, ?_⟩, hops⟩, h1, h2⟩⟩
        simp only [TmemRow.qkPc] at hpc
        split at hpc <;> omega
      · obtain ⟨hlo, -⟩ := ops_cta hp hg (.inr rfl) hops
        have hb : 128 * (k % 2) ≤ 128 := by omega
        obtain ⟨hcc, h1, h2⟩ := TmemRow.pv_resultCell hops hb (TmemRow.writeCell_result hc)
        refine ⟨hcc.trans hlo, .inr (.inl ⟨_, ⟨pc, _, _, he, ⟨hat, ?_⟩, hops⟩, hb,
          by omega, h1, h2⟩)⟩
        simp only [TmemRow.pvPc] at hpc
        split at hpc <;> omega
    · cases hc'
  · have hg := V5.Frame.lt_of_get hX he
    rcases tc_role hR hg he rfl with ⟨hat, hW⟩ | ⟨-, hM⟩ | ⟨_, _, _, hc'⟩
    · rcases hW with h | h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨cc, _, h⟩ | ⟨-, _, _, h⟩ <;> cases h
      rcases V5.Core.get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, -, hc, hf⟩
      · cases hf
      obtain ⟨ta, ss, shape, hop, hreads⟩ := tcStoreReads hc hf rfl
      have hl := (V5.Step.mapM_ok_iff.mp hreads).length_eq
      have h64 := stLen_of_code hc hop
      obtain ⟨hcc, hln, hcol⟩ := stCell hp hat.1 cc.isLt (j := j)
      refine ⟨hcc, .inr (.inr (.inr ⟨⟨pc, _, _, he, hat.1⟩, ?_, hln⟩))⟩
      have := cc.isLt
      dsimp only
      omega
    · rcases hM with h | ⟨_, _, -, -, h, -⟩ | ⟨_, h, -⟩ | ⟨_, _, -, -, h, -⟩ |
        ⟨_, _, _, -, -, h, -⟩ <;> cases h
    · cases hc'
  · have hg := V5.Frame.lt_of_get hX he
    rcases tc_role hR hg he rfl with ⟨-, hW⟩ | ⟨hat, hM⟩ | ⟨_, _, _, hc'⟩
    · rcases hW with h | h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨-, _, _, h⟩ <;> cases h
    · rcases hM with h | ⟨s', k, hk, hpc, h, hsh, -, ha, hctas⟩ | ⟨_, h, -⟩ |
        ⟨_, _, -, -, h, -⟩ | ⟨_, _, _, -, -, h, -⟩ <;> cases h
      have hb : 0 < L.block := by rw [hp.block]; decide
      rw [ctaGroup_self hp ((Nat.div_lt_iff_lt_mul hb).2 hg)] at hctas
      have hct : c.ctas = [g / L.block] := (Option.some.inj hctas).symm
      rw [hct, List.mem_singleton] at hcta
      subst hcta
      obtain ⟨h1, h2⟩ := TmemRow.cp_cell (cta := g / L.block) (lane := lane) (index := index) hk
      rw [hsh, ha]
      refine ⟨rfl, .inr (.inr (.inl ⟨k, ⟨pc, _, hk, he, ⟨hat, ?_⟩, ha, hsh⟩, h1, h2⟩))⟩
      simp only [TmemRow.cpPc] at hpc
      split at hpc <;> omega
    · cases hc'
  · exact absurd rfl (V5.Cert.no_shift_of_code hX code_noShift he sp)

omit hp in
/-- **An accumulator read is a write of the same MMA**: every MMA of the rows has zero output
masks, group one and M 64. -/
theorem acc_write {r : EvId} {cell : TcMma.Cell} (hr : X.MmaReadCell r cell) :
    TcMma.TmemWrite L X r cell := by
  obtain ⟨d, s, mask, row, col, ⟨pc, he⟩, hc⟩ := hr
  have hg := V5.Frame.lt_of_get hX he
  rcases tc_role hR hg he rfl with ⟨-, hW⟩ | ⟨-, hM⟩ | ⟨_, _, _, hc'⟩
  · rcases hW with h | h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨-, _, _, h⟩ <;> cases h
  · rcases hM with h | ⟨_, _, -, -, h, -⟩ | ⟨_, h, -⟩ | ⟨_, k, -, -, h, hops⟩ |
      ⟨_, _, k, -, -, h, -, hops⟩
    · cases h
    · cases h
    · cases h
    · simp only [Kind.tc.injEq, TcKind.mma.injEq] at h
      obtain ⟨rfl, rfl, -, rfl⟩ := h
      exact .inl ⟨_, _, _, _, _, _, ⟨pc, he⟩,
        writeCell_zeroMask (ops_group (.inl rfl) hops) (ops_m64 (.inl rfl) hops) hc⟩
    · simp only [Kind.tc.injEq, TcKind.mma.injEq] at h
      obtain ⟨rfl, rfl, -, rfl⟩ := h
      exact .inl ⟨_, _, _, _, _, _, ⟨pc, he⟩,
        writeCell_zeroMask (ops_group (.inr rfl) hops) (ops_m64 (.inr rfl) hops) hc⟩
  · cases hc'

end

end TmRace

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Every MMA is the MMA lane's, with a valid descriptor

From the Tensor Memory rows only (`TmemRows`): an MMA event of a launched thread is a QK or PV MMA
of the MMA warp after its election (`MmaOn`), with the descriptor its idesc word decodes to, which
is valid (`MmaFoot.qkD_valid`, `pvD_valid`). So two MMA issuers of one warp are one thread
(`MmaOne`): the premise `TcMma.WarpIssuerUnique` of the MMA completions. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

namespace TmRace

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **An MMA event is the MMA lane's after the election, with a valid descriptor.** -/
theorem mma_on (hX : Consistent L kernel Assumptions.all m X) (hR : TmemRows P L X)
    {g k pc d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (he : X.get (g, k) = some ⟨pc, .tc (.mma d s acc mask)⟩) :
    g < L.threads ∧ MmaOn L g pc ∧ TcMma.Valid s.descriptor := by
  have hg := V5.Frame.lt_of_get hX he
  refine ⟨hg, ?_⟩
  rcases tc_role hR hg he rfl with ⟨-, hW⟩ | ⟨hat, hM⟩ | ⟨_, _, _, hc'⟩
  · rcases hW with h | h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨-, _, _, h⟩ <;> cases h
  · rcases hM with h | ⟨_, _, -, -, h, -⟩ | ⟨_, h, -⟩ | ⟨_, k', hk, hpc, h, hops⟩ |
      ⟨_, _, k', hk, hpc, h, -, hops⟩ <;> cases h
    · obtain ⟨-, hd, -⟩ := hops
      refine ⟨⟨hat, ?_⟩, by rw [MmaFoot.qkD_eq hd]; exact MmaFoot.qkD_valid⟩
      simp only [TmemRow.qkPc] at hpc
      split at hpc <;> omega
    · obtain ⟨-, hd, -⟩ := hops
      refine ⟨⟨hat, ?_⟩, by rw [MmaFoot.pvD_eq hd]; exact MmaFoot.pvD_valid⟩
      simp only [TmemRow.pvPc] at hpc
      split at hpc <;> omega
  · cases hc'

/-- **One issuer per warp**: two MMA issuers of one warp are one thread. -/
theorem mma_warpUnique (hX : Consistent L kernel Assumptions.all m X) (hR : TmemRows P L X)
    (hO : MmaOne L X) : TcMma.WarpIssuerUnique L X := by
  rintro ⟨g, i⟩ ⟨h, j⟩ ⟨d, s, acc, mask, pc, hi⟩ ⟨d', s', acc', mask', pc', hj⟩ hw
  obtain ⟨-, hon, -⟩ := mma_on hX hR hi
  obtain ⟨-, hon', -⟩ := mma_on hX hR hj
  exact hO hi hj (fun _ h => by cases h) (fun _ h => by cases h) hon hon'
    hw.1.2.2

end TmRace

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The TMA warp's mbarrier uses are its elected lane's

Every mbarrier site of the TMA row (`MbarRow.tmaSites`, pcs 2205–2308) is after the warp's
election at pc 2165, so a use of the row is at a `TmaOn` pc (`tmaOn_of_use`), and with one TMA lane
per CTA (`TmaOne`, lane A) it is the CTA's `tmaLane` (`tma_lane_eq`). `tmaThread L X c` is that lane
when the CTA has one and a thread of warp 5 otherwise, so it is never a lane of another warp
(`tmaThread_mod`), as a producer list of distinct threads needs. The channels of the TMA lane
(`Protocol/Raw`, `Protocol/Coord`, `Protocol/Close`) take their lane from here. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {L : Launch} {X : Execution}

/-- **A use of the TMA row is after the election.** -/
theorem tmaOn_of_use {g k : Nat} {e : Event} {l : Loc} (hw : MbarRow.TmaAt L g e.pc)
    (h : MbarRow.TmaUse L X g k e l) : TmaOn L g e.pc := by
  refine ⟨hw, ?_⟩
  cases h with
  | rawLoad hpc =>
    simp only [MbarRow.rawLoadPcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
    omega
  | qWait hpc | lastWait hpc | coordWait hpc | freeWait hpc | rawArrive hpc | coordFree hpc =>
    omega

/-- **The lane of a use of the TMA row is its CTA's TMA lane.** -/
theorem tma_lane_eq (hO : TmaOne L X) {g k : Nat} {e : Event} {l : Loc}
    (he : X.get (g, k) = some e) (hn : ∀ f, e.kind ≠ .ub f) (hw : MbarRow.TmaAt L g e.pc)
    (h : MbarRow.TmaUse L X g k e l) :
    g = tmaLane L X (g / L.block) :=
  laneOn_eq hO he hn (tmaOn_of_use hw h)

variable {P : Params} {m : Mem0}

open Classical in
/-- The TMA lane of CTA `c`, or thread 160 of the CTA when no lane has a `TmaOn` event. -/
@[expose]
def tmaThread (L : Launch) (X : Execution) (c : Nat) : Nat :=
  if ∃ y k e, X.get (y, k) = some e ∧ (∀ f, e.kind ≠ .ub f) ∧ TmaOn L y e.pc ∧
      y / L.block = c then tmaLane L X c
  else c * L.block + 160

/-- **The TMA thread is a warp-5 thread of its CTA.** -/
theorem tmaThread_mod (hp : Pre P L m) (c : Nat) :
    tmaThread L X c / 384 = c ∧ 160 ≤ tmaThread L X c % 384 ∧ tmaThread L X c % 384 < 192 := by
  unfold tmaThread
  split
  · next hex =>
    unfold tmaLane laneOn
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨k, e, -, -, ⟨⟨h5, -⟩, -⟩, hc⟩ := Classical.choose_spec hex
    simp only [MbarRow.warp, tidOf_x_eq hp] at h5
    generalize Classical.choose hex = y at hc h5 ⊢
    rw [hp.block] at hc
    omega
  · rw [hp.block]
    omega

/-- **The lane of a use of the TMA row is its CTA's TMA thread.** -/
theorem tma_thread_eq (hO : TmaOne L X) {g k : Nat} {e : Event} {l : Loc}
    (he : X.get (g, k) = some e) (hn : ∀ f, e.kind ≠ .ub f) (hw : MbarRow.TmaAt L g e.pc)
    (h : MbarRow.TmaUse L X g k e l) :
    g = tmaThread L X (g / L.block) := by
  have hex : ∃ y k e, X.get (y, k) = some e ∧ (∀ f, e.kind ≠ .ub f) ∧ TmaOn L y e.pc ∧
      y / L.block = g / L.block :=
    ⟨g, k, e, he, hn, tmaOn_of_use hw h, rfl⟩
  unfold tmaThread
  rw [ite_eq_left_of_eq_true _ _ (eq_true hex)]
  exact tma_lane_eq hO he hn hw h

/-- **A lane with an event at a TMA pc after the election is its CTA's TMA thread.** -/
theorem tma_thread_on (hO : TmaOne L X) {g k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hn : ∀ f, e.kind ≠ .ub f) (hon : TmaOn L g e.pc) :
    g = tmaThread L X (g / L.block) := by
  unfold tmaThread
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨g, k, e, he, hn, hon, rfl⟩)]
  exact laneOn_eq hO he hn hon

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Memory is ordered region by region

-- domain: consistent

The ordering facts are one family indexed by the regions of `Iface/MemRows.lean`:
`RegionOrdered L X r`, conflicting accesses at a byte of region `r` of any CTA are ordered
(`ByteOrdered` of `Lemmas/Protocol/RegionByte.lean`). What holds of every region is proved here
once:

* a shared byte an access covers lies in a region of the accessing CTA below the mbarriers
  (`intent_region`: a thread's by `access_below`, an asynchronous stage's by `async_below`), so a
  conflict at a shared byte is a conflict inside one region, and the mbarrier region has none;
* two overlapping accesses of one thread are in program order (`same_thread`);
* memory is ordered once the regions but the mbarriers' and the bytes outside shared memory are
  (`mem_ordered`), so there is no race (`no_race`) and no mixed-size conflict (`no_mixed`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The per-region family**: conflicting accesses at a byte of region `r` of any CTA's
workspace are ordered, but for two writes of one value. -/
@[expose]
def RegionOrdered (L : Launch) (X : Execution) (r : Region) : Prop :=
  ByteOrdered L X fun l => ∃ c, MemRow.LocIn L c r l

/-- **Program order**: two overlapping accesses of one thread are ordered at every byte. -/
theorem same_thread {g i j : Nat} {a b : Acc} {we wf : Bool} (he : X.Access (g, i) a we)
    (hf : X.Access (g, j) b wf) (hne : i ≠ j) (hov : a.Overlap b) (l : Loc) :
    ByteCausality L X l (.thread (g, i)) (.thread (g, j)) ∨
      ByteCausality L X l (.thread (g, j)) (.thread (g, i)) := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact .inl (.direct (.of_base L (.single (.inl (po_of_overlap he hf rfl hlt hov)))))
  · exact .inr (.direct (.of_base L (.single (.inl (po_of_overlap hf he rfl hlt hov.symm)))))

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **A shared byte an access covers is in a region below the mbarriers** of the workspace of
its CTA. -/
theorem intent_region {e} {a : Acc} {w : Bool} {l : Loc} (hi : X.Intent e a w)
    (hc : a.Covers l) (hs : l.space = .shared) :
    ∃ r, r ≠ .mbars ∧ MemRow.LocIn L l.cta r l := by
  have hb : L.sharedBase ≤ l.addr ∧ l.addr < L.sharedBase + Region.mbars.lo := by
    cases e with
    | thread i =>
      obtain ⟨g, k⟩ := i
      obtain ⟨-, h1, h2⟩ := access_below hp hX hFw hi hc hs
      exact ⟨h1, h2⟩
    | async i p =>
      obtain ⟨g, k⟩ := i
      obtain ⟨-, h1, h2⟩ := async_below hp hX hFw hi hc hs
      exact ⟨h1, h2⟩
  obtain ⟨h1, h2⟩ := hb
  have htop : l.addr - L.sharedBase < Region.top := by
    simp only [Region.lo, Region.top] at h2 ⊢
    omega
  have hmem := regionOf_cover htop
  refine ⟨regionOf (l.addr - L.sharedBase), ?_, hs, rfl, ?_, ?_⟩
  · intro h
    rw [h] at hmem
    have := hmem.1
    simp only [Region.lo] at this h2
    omega
  · have := hmem.1
    omega
  · have := hmem.2
    omega

/-- **Shared memory is ordered** once every region but the mbarriers' is. -/
theorem shared_ordered (hR : ∀ r, r ≠ .mbars → RegionOrdered L X r) :
    ByteOrdered L X fun l => l.space = .shared := by
  intro e f a b l hcon ha hb hl hE
  obtain ⟨-, _, _, he, -⟩ := id hcon
  obtain ⟨r, hr, hloc⟩ := intent_region hp hX hFw he ha hl
  exact hR r hr e f a b l hcon ha hb ⟨_, hloc⟩ hE

/-- **Memory is ordered** once every region but the mbarriers' and the bytes outside shared
memory are. -/
theorem mem_ordered (hR : ∀ r, r ≠ .mbars → RegionOrdered L X r)
    (hG : ByteOrdered L X fun l => l.space ≠ .shared) : ByteOrdered L X fun _ => True :=
  ((shared_ordered hp hX hFw hR).or hG).mono fun _ _ => Classical.em _

/-- **No data race** from the regions' and the outside bytes' orders. -/
theorem no_race (hR : ∀ r, r ≠ .mbars → RegionOrdered L X r)
    (hG : ByteOrdered L X fun l => l.space ≠ .shared) : ¬ Race L X :=
  (mem_ordered hp hX hFw hR hG).no_race

/-- **No mixed-size conflict** from the same facts. -/
theorem no_mixed (hR : ∀ r, r ≠ .mbars → RegionOrdered L X r)
    (hG : ByteOrdered L X fun l => l.space ≠ .shared) : ¬ Mixed L X :=
  (mem_ordered hp hX hFw hR hG).no_mixed

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Every Tensor Memory access is of its thread's CTA, below column 512

From the Tensor Memory rows only (`TmemRows`), the kernel's accesses meet
`Tmem.AccessCp.AccessInfoCp` (`access_info`):

* a write (an MMA's result cell, a copy's cell, a store's cell) is in the writer's CTA, below
  column 464 (`write_info`, from `writer_cases`);
* an accumulator read is a write of the same MMA (`acc_write`);
* an A read of QK MMA `k` is in the issuing CTA, in columns `[256 + 8 k, 264 + 8 k)`
  (`qk_aCell`); a PV MMA reads A from shared memory;
* a load of warpgroup 0 is `32x32b` at the score columns `400 + 32 k` (`k < 2`) or the chunk
  columns `64 c` (`c < 4`), of at most 64 registers (`ldLen`), so its cells are in the loading
  CTA below column `432 + 64` (`dataCell`);
* the kernel fires no shift (`no_shift_of_code`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

namespace TmRace

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hR : TmemRows P L X)
include hp hX hR

/-- **A written cell is in the writer's CTA, below column 512.** -/
theorem write_info {x : EvId} {cell : TcMma.Cell} (hw : TcMma.TmemWrite L X x cell) :
    cell.cta = x.1 / L.block ∧ cell.column < 512 := by
  obtain ⟨hc, h⟩ := writer_cases hp hX hR hw
  refine ⟨hc, ?_⟩
  rcases h with ⟨_, -, -, h⟩ | ⟨_, -, hb, -, -, h⟩ | ⟨k, ⟨_, _, hk, -⟩, -, h⟩ | ⟨-, h, -⟩ <;>
    omega

/-- **An A cell of an MMA is in the issuing CTA, below column 512.** -/
theorem aCell_info {e : EvId} {cell : TcMma.Cell} (ha : X.MmaACell e cell) :
    cell.cta = e.1 / L.block ∧ cell.column < 512 := by
  obtain ⟨d, s, acc, mask, index, b, ⟨pc, he⟩, hac⟩ := ha
  have hg := V5.Frame.lt_of_get hX he
  rcases tc_role hR hg he rfl with ⟨-, hW⟩ | ⟨-, hM⟩ | ⟨_, _, _, hc'⟩
  · rcases hW with h | h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨-, _, _, h⟩ <;> cases h
  · rcases hM with h | ⟨_, _, -, -, h, -⟩ | ⟨_, h, -⟩ | ⟨_, k, hk, -, h, hops⟩ |
      ⟨_, _, k, -, -, h, -, hops⟩ <;> cases h
    · obtain ⟨hcr, -, h2⟩ := TmemRow.qk_aCell hk hops hac
      obtain ⟨hlo, hhi⟩ := ops_cta hp hg (.inl rfl) hops
      refine ⟨?_, by omega⟩
      rcases hcr with h | h <;> rw [h]
      · exact hlo
      · exact hhi
    · obtain ⟨haT, -⟩ := hops
      simp [TcMma.aCell, haT] at hac
  · cases hc'

/-- **A loaded cell is in the loading CTA, below column 512.** -/
theorem load_info {e : EvId} {j : Nat} {cell : TcMma.Cell} (hl : TcMma.LoadCell L X e j cell) :
    cell.cta = e.1 / L.block ∧ cell.column < 512 := by
  obtain ⟨a, vals, sh, ⟨pc, he⟩, hj, rfl⟩ := hl
  have hg := V5.Frame.lt_of_get hX he
  have hn := ldLen hp hX he rfl
  rcases tc_role hR hg he rfl with ⟨hat, hW⟩ | ⟨-, hM⟩ | ⟨_, _, _, hc'⟩
  · rcases hW with h | h | h | h | ⟨k, _, h⟩ | ⟨c, _, h⟩ | ⟨_, _, h⟩ | ⟨-, _, _, h⟩ <;>
      cases h
    · have hk := k.isLt
      obtain ⟨h1, -, h2⟩ := dataCell hp hat.1 (a := 400 + 32 * k.val) (j := j) (by omega)
      exact ⟨h1, by omega⟩
    · have hc := c.isLt
      obtain ⟨h1, -, h2⟩ := dataCell hp hat.1 (a := 64 * c.val) (j := j) (by omega)
      exact ⟨h1, by omega⟩
  · rcases hM with h | ⟨_, _, -, -, h, -⟩ | ⟨_, h, -⟩ | ⟨_, _, -, -, h, -⟩ |
      ⟨_, _, _, -, -, h, -⟩ <;> cases h
  · cases hc'

/-- **Every Tensor Memory access is a launched thread's MMA, copy, load or store, of a cell of
its CTA below column 512; no shift is issued.** -/
theorem access_info : Tmem.AccessCp.AccessInfoCp L X := by
  refine ⟨fun {e cell} ha => ?_, fun i s ⟨pc, he⟩ =>
    V5.Cert.no_shift_of_code hX code_noShift he s rfl⟩
  rcases ha with (hm | hm | hm) | ⟨j, hl⟩ | hs | hc | ⟨s, ⟨pc, he⟩, -⟩ | ⟨s, ⟨pc, he⟩, -⟩
  · obtain ⟨hc, hcol⟩ := write_info hp hX hR (.inl hm)
    obtain ⟨d, s, acc, mask, row, col, ⟨pc, he⟩, -⟩ := hm
    exact ⟨V5.Frame.lt_of_get hX he, hc, hcol, .inl ⟨_, _, _, _, pc, he⟩⟩
  · obtain ⟨hc, hcol⟩ := write_info hp hX hR (acc_write hX hR hm)
    obtain ⟨d, s, mask, row, col, ⟨pc, he⟩, -⟩ := hm
    exact ⟨V5.Frame.lt_of_get hX he, hc, hcol, .inl ⟨_, _, _, _, pc, he⟩⟩
  · obtain ⟨hc, hcol⟩ := aCell_info hp hX hR hm
    obtain ⟨d, s, acc, mask, index, b, ⟨pc, he⟩, -⟩ := hm
    exact ⟨V5.Frame.lt_of_get hX he, hc, hcol, .inl ⟨_, _, _, _, pc, he⟩⟩
  · obtain ⟨hc, hcol⟩ := load_info hp hX hR hl
    obtain ⟨a, vals, sh, ⟨pc, he⟩, -⟩ := hl
    exact ⟨V5.Frame.lt_of_get hX he, hc, hcol, .inr (.inr (.inl ⟨a, vals, sh, pc, he⟩))⟩
  · obtain ⟨hc, hcol⟩ := write_info hp hX hR (.inr (.inl hs))
    obtain ⟨a, vals, sh, j, ⟨pc, he⟩, -⟩ := hs
    exact ⟨V5.Frame.lt_of_get hX he, hc, hcol, .inr (.inr (.inr ⟨a, vals, sh, pc, he⟩))⟩
  · obtain ⟨hcc, hcol⟩ := write_info hp hX hR (.inr (.inr (.inl hc)))
    obtain ⟨c, cta, index, lane, ⟨pc, he⟩, -⟩ := hc
    exact ⟨V5.Frame.lt_of_get hX he, hcc, hcol, .inr (.inl ⟨c, pc, he⟩)⟩
  · exact absurd rfl (V5.Cert.no_shift_of_code hX code_noShift he s)
  · exact absurd rfl (V5.Cert.no_shift_of_code hX code_noShift he s)

end

end TmRace

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The bytes outside shared memory are ordered

Every access of a byte outside shared memory is of one of three kinds (`GlobalAt`): the LSE store
of a lane, a slot of an output tensor store, or a tensor load's read of an input byte. Two
accesses of one byte, one of them a write, are
* two LSE stores: the word names the lane (`64 ctaOf + tid`), so they are one thread's, ordered by
  program order (`same_thread`);
* two slots of output stores: the byte names the CTA tile, the slot and the warp and chunk of its
  columns, which name one store (`store_unique`), so they are one access;
* an LSE store or an output slot against another kind: the LSE output, the output tensor and the
  inputs are apart (`Pre`), so there is none. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The first column of a warp's chunk and the slot's column name the warp, the chunk and the
column. -/
private theorem col_inj {w w' c c' x x' : Nat} (hw : w < 2) (hw' : w' < 2) (hc : c < 4)
    (hc' : c' < 4) (hx : x < 64) (hx' : x' < 64)
    (h : 128 * w + [0, 64, 256, 320].getD c 0 + x = 128 * w' + [0, 64, 256, 320].getD c' 0 + x') :
    w = w' ∧ c = c' ∧ x = x' := by
  interval_cases c <;> interval_cases c' <;>
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h <;> omega

/-- The LSE words name their lane: two lanes whose words (of the lanes' CTA and thread) overlap
are one lane. -/
private theorem lse_lane (hp : Pre P L m) {g g' : Nat} (h1 : tidOf L g < 64) (h2 : tidOf L g' < 64)
    {l : Loc} (a1 : P.lseBase + 4 * (ctaOf L g * 64 + tidOf L g) ≤ l.addr)
    (a2 : l.addr < P.lseBase + 4 * (ctaOf L g * 64 + tidOf L g) + 4)
    (b1 : P.lseBase + 4 * (ctaOf L g' * 64 + tidOf L g') ≤ l.addr)
    (b2 : l.addr < P.lseBase + 4 * (ctaOf L g' * 64 + tidOf L g') + 4) : g = g' := by
  simp only [ctaOf, tidOf_eq hp, hp.block] at *
  omega

/-- A slot's kind, with its parts named. -/
private theorem store_inv {l : Loc} {i : EvId} {x y z : Nat}
    (h : GlobalAt P L X l (.async i (.write (.store x y z))) true) :
    ∃ addr c s, X.TensorStoreIssue i addr s ∧ MbarRow.warp L i.1 < 2 ∧ c < 4 ∧
      s.origin 0 = ((128 * MbarRow.warp L i.1 + [0, 64, 256, 320].getD c 0 : Nat) : Int) ∧
      x < 64 ∧ y < 64 ∧ z < 2 ∧
      l = ⟨.global, 0, P.outBase + 2 * ((ctaOf L i.1 * 64 + y) * 512 +
        (128 * MbarRow.warp L i.1 + [0, 64, 256, 320].getD c 0 + x)) + z⟩ := by
  cases h with
  | store hi hw hc ho hx hy hz hl hO => exact ⟨_, _, _, hi, hw, hc, ho, hx, hy, hz, hl⟩

/-- **Two output slots covering one byte are one slot of one store.** -/
private theorem store_pair (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {l : Loc} {i i' : EvId} {x y z x' y' z' : Nat}
    (h : GlobalAt P L X l (.async i (.write (.store x y z))) true)
    (h' : GlobalAt P L X l (.async i' (.write (.store x' y' z'))) true) :
    i = i' ∧ x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨a₁, c₁, s₁, hi, hw, hc, ho, hx, hy, hz, hl⟩ := store_inv h
  obtain ⟨a₂, c₂, s₂, hi', hw', hc', ho', hx', hy', hz', hl'⟩ := store_inv h'
  have hl2 := hl.symm.trans hl'
  simp only [Loc.mk.injEq, true_and] at hl2
  have hT : ∀ {w c x : Nat}, w < 2 → c < 4 → x < 64 →
      128 * w + [0, 64, 256, 320].getD c 0 + x < 512 := by
    intro w c x hw hc hx
    interval_cases c <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> omega
  have hz2 : z = z' ∧ ((ctaOf L i.1 * 64 + y) * 512 +
      (128 * MbarRow.warp L i.1 + [0, 64, 256, 320].getD c₁ 0 + x)) =
      ((ctaOf L i'.1 * 64 + y') * 512 +
      (128 * MbarRow.warp L i'.1 + [0, 64, 256, 320].getD c₂ 0 + x')) := by omega
  obtain ⟨rfl, hz3⟩ := hz2
  obtain ⟨hr1, hr2⟩ := Nat.digits_of_eq (hT hw hc hx) (hT hw' hc' hx') hz3
  obtain ⟨hr3, hy2⟩ := Nat.digits_of_eq hy hy' hr1
  obtain ⟨hw2, hc2, hx2⟩ := col_inj hw hw' hc hc' hx hx' hr2
  subst hy2 hc2 hx2
  have hcta : i.1 / L.block = i'.1 / L.block := by simpa only [ctaOf] using hr3
  have hss : s₁.origin 0 = s₂.origin 0 := by rw [ho, ho', hw2]
  obtain ⟨hg, hk⟩ := store_unique hp hX hFw hnu hi hi' hcta hw2 hss
  exact ⟨Prod.ext hg hk, rfl, rfl, rfl⟩

/-- The LSE output and the output tensor are apart. -/
private theorem out_lse {l : Loc} (hp : Pre P L m) (h1 : OutByte P l) (h2 : LseByte P l) :
    False := by
  obtain ⟨-, -, a1, a2⟩ := h1
  obtain ⟨-, -, b1, b2⟩ := h2
  rcases hp.outApartLse with h | h <;> omega

/-- **The bytes outside shared memory are ordered**: there is no conflict between two accesses of
them, but two LSE stores of one lane, which program order orders. -/
theorem global_ordered (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ByteOrdered L X fun l => l.space ≠ .shared := by
  intro e f a b l hcon ha hb hl _
  obtain ⟨hne, we, wf, he, hf, hw, hov⟩ := hcon
  have ce := global_at hp hX hFw hnu he ha hl
  have cf := global_at hp hX hFw hnu hf hb hl
  cases ce with
  | @lse g k _ _ _ hg1 ht1 LB a1 a2 =>
    cases cf with
    | @lse g' k' _ _ _ hg2 ht2 LB' b1 b2 =>
      obtain rfl := lse_lane hp ht1 ht2 a1 a2 b1 b2
      have hk : k ≠ k' := fun h => hne (by rw [h])
      exact same_thread he hf hk hov l
    | store _ _ _ _ _ _ _ _ OB => exact (out_lse hp OB LB).elim
    | load _ nL => exact (nL LB).elim
  | store hi1 hw1 hc1 ho1 hx1 hy1 hz1 hl1 OB =>
    cases cf with
    | lse _ _ LB _ _ => exact (out_lse hp OB LB).elim
    | store hi2 hw2 hc2 ho2 hx2 hy2 hz2 hl2 OB' =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := store_pair hp hX hFw hnu
        (.store hi1 hw1 hc1 ho1 hx1 hy1 hz1 hl1 OB) (.store hi2 hw2 hc2 ho2 hx2 hy2 hz2 hl2 OB')
      exact (hne rfl).elim
    | load nO _ => exact (nO OB).elim
  | load nO nL =>
    cases cf with
    | lse _ _ LB _ _ => exact (nL LB).elim
    | store _ _ _ _ _ _ _ _ OB => exact (nO OB).elim
    | load _ _ => simp at hw

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # A thread past barrier 0 has a winner of the pc-31 election in its CTA

A thread `h` with an event after its first barrier-0 event has passed the CTA barrier 0, so
every thread of its CTA has arrived at it (`bar0_first`: `Sources.member_arrival_any`, a thread
that exited has a barrier-0 event by `Bar0Rows.exit`). Lane 0 of warp 0 elected at pc 31 before
its barrier (`startup_bar_elect`); the leader lane of that election is a lane of warp 0 that
arrived too and elected at pc 31 with its own lane index (`elect_leader`, one mask by
`startup_elect`): the winner (`init_winner`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Every thread of the CTA has a first barrier-0 event**, once a thread of the CTA has an
event after its own. -/
theorem bar0_first (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hB : Bar0Rows L X) {h f : Nat}
    (hpass : f < (X.tr h).length ∨ (f = (X.tr h).length ∧ Step.Released L X h))
    (hpos : 0 < ((X.tr h).take f).countP isBar0) {a : Nat} (ha : a / L.block = h / L.block)
    (hat : a < L.threads) :
    ∃ i pc cnt mode, X.get (a, i) = some ⟨pc, .bar 0 cnt mode⟩ ∧
      ((X.tr a).take i).countP isBar0 = 0 := by
  have hb := hp.block
  have hS := bar0_sources hp hB
  have hG := bar0_shape (L := L) hp
  obtain ⟨j, ev, hj, hbj, hcj⟩ := MbarRing.Slot.exists_nth_countP (Execution.isBarId 0)
    (xs := (X.tr h).take f) (c := 0) (by rw [← isBar0_eq]; omega)
  have hjf : j < f := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take] at this
    omega
  rw [List.take_take, Nat.min_eq_left hjf.le] at hcj
  have hgetj : X.get (h, j) = some ev := by
    change (X.tr h)[j]? = some ev
    rw [← hj, List.getElem?_take, ite_eq_left hjf]
  obtain ⟨pcj, kj⟩ := ev
  cases kj with
  | bar idj cntj modej =>
    simp only [Execution.isBarId, beq_iff_eq] at hbj
    subst hbj
    obtain ⟨-, rfl, -⟩ := startup_bar0 hp hX hFw hgetj rfl (by rw [isBar0_eq]; exact hcj)
    have hfb : X.IsBarrier (h, j) 0 cntj pcj := hgetj
    have hdone : ∃ key, CtaBarK L X (h, j) key ∧ CtaBarDone L X (h / L.block) key := by
      rcases Nat.lt_or_ge (j + 1) (X.tr h).length with hlt | hge
      · exact ctaBarDone_of_returned hX hfb hlt
      · obtain ⟨hfe, hrel⟩ : f = (X.tr h).length ∧ Step.Released L X h := by
          rcases hpass with hl | hl
          · omega
          · exact hl
        have hjl : j = (X.tr h).length - 1 := by omega
        have hr := hrel.ready pcj (.bar 0 cntj .sync) (by rw [← hjl]; exact hgetj)
          (by simp [Kind.resume])
        rw [← hjl] at hr
        have hmem : Need.cond (∃ key, CtaBarK L X (h, j) key ∧
            CtaBarDone L X (h / L.block) key) ∈ Needs L X (h, j) := by
          simp only [Needs, hgetj, KindNeeds, ctaBarNeeds]
          exact List.mem_append_right _ List.mem_cons_self
        exact hr _ hmem
    have hexit : (∃ jx pcx, X.get (a, jx) = some ⟨pcx, .exit⟩) →
        ∃ i pc' m', X.get (a, i) = some ⟨pc', .bar 0 none m'⟩ ∧
          ((X.tr a).take i).countP (Execution.isBarId 0) =
            ((X.tr h).take j).countP (Execution.isBarId 0) := by
      rintro ⟨jx, pcx, hx⟩
      have hp0 := hB.exit hat hx
      obtain ⟨i, ev', hi, hbi, hci⟩ := MbarRing.Slot.exists_nth_countP (Execution.isBarId 0)
        (xs := (X.tr a).take jx) (c := 0) (by rw [← isBar0_eq]; omega)
      have hij : i < jx := by
        have := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_take] at this
        omega
      rw [List.take_take, Nat.min_eq_left hij.le] at hci
      have hgeti : X.get (a, i) = some ev' := by
        change (X.tr a)[i]? = some ev'
        rw [← hi, List.getElem?_take, ite_eq_left hij]
      obtain ⟨pci, ki⟩ := ev'
      cases ki with
      | bar idi cnti modei =>
        simp only [Execution.isBarId, beq_iff_eq] at hbi
        subst hbi
        have hcnt := (hS (a, i) pci cnti ⟨modei, hgeti⟩ hat).2
        subst hcnt
        exact ⟨i, pci, modei, hgeti, by rw [hci, hcj]⟩
      | _ => simp [Execution.isBarId] at hbi
    obtain ⟨i, pc', m', hgi, hci⟩ := hS.member_arrival_done hX hG hfb hdone
      (g := a) (by simpa using ha)
      (by
        have := Nat.mod_lt a (show 0 < L.block by omega)
        rw [Finset.mem_range]
        omega) hexit
    refine ⟨i, pc', none, m', hgi, ?_⟩
    rw [isBar0_eq, hci, hcj]
  | _ => simp [Execution.isBarId] at hbj

/-- **A thread past barrier 0 has a winner of the pc-31 election in its CTA**, which reaches
barrier 0, both before any barrier-0 event of its own (`InitRows.winner`). -/
theorem init_winner (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hB : Bar0Rows L X) {h f : Nat} (hh : h < L.threads)
    (hpass : f < (X.tr h).length ∨ (f = (X.tr h).length ∧ Step.Released L X h))
    (hpos : 0 < ((X.tr h).take f).countP isBar0) :
    ∃ g j kb mk inst pcb cnt mode, g / L.block = h / L.block ∧
      X.get (g, j) = some ⟨31, .elect mk inst (PTX.laneOf L g)⟩ ∧
      X.get (g, kb) = some ⟨pcb, .bar 0 cnt mode⟩ ∧ ((X.tr g).take j).countP isBar0 = 0 ∧
      ((X.tr g).take kb).countP isBar0 = 0 := by
  have hb := hp.block
  set c := h / L.block with hc
  have hcg : c < L.grid := by
    rw [hc]
    exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [Launch.threads] using hh)
  have hlt : ∀ x, x < L.block → c * L.block + x < L.threads := fun x hx => by
    have := Nat.mul_le_mul_right L.block (show c + 1 ≤ L.grid by omega)
    simp only [Launch.threads]
    nlinarith
  have key : ∀ x, x < 32 → (c * L.block + x) / L.block = c ∧ (c * L.block + x) % L.block = x ∧
      warpOf L (c * L.block + x) = 0 ∧ PTX.laneOf L (c * L.block + x) = x := fun x hx => by
    simp only [warpOf, PTX.laneOf, tidOf_eq hp, hb]
    omega
  obtain ⟨hz1, hz2, hz3, -⟩ := key 0 (by omega)
  -- lane 0 of warp 0 elects at pc 31 before its barrier
  obtain ⟨i0, pc0, cnt0, mode0, hb0, h00⟩ := bar0_first hp hX hFw hB hpass hpos
    (a := c * L.block + 0) (by rw [hz1]) (hlt 0 (by omega))
  obtain ⟨j0, hj0, mk0, inst0, ld0, he0⟩ := startup_bar_elect hp hX hFw (hlt 0 (by omega)) hb0
    rfl h00 hz3
  have h0j0 : ((X.tr (c * L.block + 0)).take j0).countP isBar0 = 0 := bar0_none hj0.le h00
  obtain ⟨hmk0, -⟩ := startup_elect hp hX hFw he0 rfl h0j0
  obtain ⟨-, -, hld, -⟩ := hX.elect.1 (c * L.block + 0, j0) 31 mk0 inst0 ld0 he0
  -- the leader lane is a thread of warp 0 of the CTA, which arrived at barrier 0 too
  have hgt := hlt ld0 (by omega)
  obtain ⟨hk11, hk12, hk13, hk14⟩ := key ld0 hld
  obtain ⟨i1, pc1, cnt1, mode1, hb1, h01⟩ := bar0_first hp hX hFw hB hpass hpos
    (a := c * L.block + ld0) (by rw [hk11]) hgt
  obtain ⟨j1, hj1, mk1, inst1, ld1, he1⟩ := startup_bar_elect hp hX hFw hgt hb1 rfl h01 hk13
  have h0j1 : ((X.tr (c * L.block + ld0)).take j1).countP isBar0 = 0 := bar0_none hj1.le h01
  obtain ⟨hmk1, -⟩ := startup_elect hp hX hFw he1 rfl h0j1
  have hsame : SameWarp L (c * L.block + 0) (c * L.block + ld0) :=
    ⟨⟨hlt 0 (by omega), hgt, by rw [hz1, hk11]⟩, by rw [hz2, hk12]; omega⟩
  have hl : ld0 = ld1 := by
    subst hmk0 hmk1
    exact elect_leader hX (e := (c * L.block + 0, j0)) (f := (c * L.block + ld0, j1)) he0 he1
      hsame
  refine ⟨c * L.block + ld0, j1, i1, mk1, inst1, pc1, cnt1, mode1, hk11, ?_, hb1, h0j1, h01⟩
  rw [hk14]
  rwa [← hl] at he1

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Tensor Memory writes and MMA reads are ordered, given the PV/rescale order

By column class (`writer_cases`), two writes of one cell are, in one CTA:

* two QK MMAs, or two PV MMAs with one D column: one MMA lane (`mmaOne`), so one thread with the
  same accumulator, pipelined in program order (`Before.of_mma_po`);
* two copies `k`: one MMA lane, one event (`mma_cp_once`);
* two stores of warpgroup 0 to one lane: one thread, pipelined (`StoreDoneBefore.of_po`);
* a PV MMA and a rescale store of warpgroup 0: the cross-role order `PvStoreOrder`
  (`Protocol/TmemRace/PvStore.lean`).

So the writes are ordered (`writes_safe`). An accumulator read is a write of the same MMA (zero
output masks), so it is ordered by the writes (`acc_order`); an A read of QK MMA `k` reads the
cells of copy `k` only, which precedes it in the lane's program order (`mma_cp_first`): the
pipelined copy→A-read pair. The kernel fires no shift. So the reads are ordered
(`reads_safe`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

namespace TmRace

/-- **The PV/rescale order**: a PV MMA (D below column 256) and a `32x32b` store of one CTA are
ordered: the store completes before the MMA is issued, or the MMA's completion is observed
before the store. -/
@[expose]
def PvStoreOrder (L : Launch) (X : Execution) : Prop :=
  ∀ (x y : EvId) (pc pc' b : Nat) (s : TcMma.OperandSpec) (acc : Bool) (mask : List Nat) (a : Nat)
    (vals : List Value), X.get x = some ⟨pc, .tc (.mma b s acc mask)⟩ → b < 256 →
    X.get y = some ⟨pc', .tc (.st a vals .s32x32b)⟩ → x.1 / L.block = y.1 / L.block →
    TcMma.DoneBefore L X x y ∨ TcMma.StoreDoneBefore L X y x

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- Two MMA-lane events of one CTA are of one thread. -/
theorem mma_same (hO : MmaOne L X) {x y : EvId} {pc pc' : Nat} {k k' : TcKind}
    (hx : X.get x = some ⟨pc, .tc k⟩) (hy : X.get y = some ⟨pc', .tc k'⟩) (hon : MmaOn L x.1 pc)
    (hon' : MmaOn L y.1 pc') (hc : x.1 / L.block = y.1 / L.block) : x.1 = y.1 :=
  hO hx hy (fun _ h => by cases h) (fun _ h => by cases h) hon hon' hc

/-- Two MMAs of one thread with the operands of one word and one D column are ordered. -/
theorem mma_order (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) {x y : EvId}
    {pc pc' d : Nat} {s s' : TcMma.OperandSpec} {a a' : Bool} {aT aT' : Option Nat} {i : Nat}
    (hi : i = TmemRow.qkIdesc ∨ i = TmemRow.pvIdesc)
    (hx : X.get x = some ⟨pc, .tc (.mma d s a [0, 0, 0, 0])⟩)
    (hy : X.get y = some ⟨pc', .tc (.mma d s' a' [0, 0, 0, 0])⟩) (hs : TmemRow.MmaOps L x.1 s aT i)
    (hs' : TmemRow.MmaOps L y.1 s' aT' i) (hthr : x.1 = y.1) :
    x = y ∨ TcMma.WriteBefore L X x y ∨ TcMma.WriteBefore L X y x := by
  have hg : x.1 < L.threads := V5.Frame.lt_of_get hX hx
  obtain ⟨hl, hh⟩ := ops_cta hp hg hi hs
  obtain ⟨hl', hh'⟩ := ops_cta hp (hthr ▸ hg) hi hs'
  obtain ⟨-, hd, -⟩ := hs
  obtain ⟨-, hd', -⟩ := hs'
  have hdd : s.descriptor = s'.descriptor := Option.some.inj (hd.symm.trans hd')
  have hacc : TcMma.SameAccumulator d s d s' :=
    ⟨rfl, by rw [hdd], by rw [hdd], by rw [hl, hl', hthr], by rw [hh, hh', hthr]⟩
  rcases Nat.lt_trichotomy x.2 y.2 with h | h | h
  · exact .inr (.inl (.inl (TcMma.Before.of_mma_po ⟨_, hx⟩ ⟨_, hy⟩ hg hthr h hacc)))
  · exact .inl (Prod.ext hthr h)
  · have hacc' : TcMma.SameAccumulator d s' d s :=
      ⟨rfl, by rw [hdd], by rw [hdd], by rw [hl, hl', hthr], by rw [hh, hh', hthr]⟩
    exact .inr (.inr (.inl (TcMma.Before.of_mma_po ⟨_, hy⟩ ⟨_, hx⟩ (hthr ▸ hg) hthr.symm h
      hacc')))

/-- Two stores of one thread are ordered. -/
theorem st_order (hX : Consistent L kernel Assumptions.all m X) {x y : EvId} (hx : StW L X x)
    (hy : StW L X y) (hthr : x.1 = y.1) :
    x = y ∨ TcMma.WriteBefore L X x y ∨ TcMma.WriteBefore L X y x := by
  obtain ⟨pc, a, vals, hgx, -⟩ := hx
  obtain ⟨pc', a', vals', hgy, -⟩ := hy
  have hg : x.1 < L.threads := V5.Frame.lt_of_get hX hgx
  rcases Nat.lt_trichotomy x.2 y.2 with h | h | h
  · exact .inr (.inl (.inr (.inl (TcMma.StoreDoneBefore.of_po ⟨_, hgx⟩ ⟨_, hgy⟩ hg hthr h))))
  · exact .inl (Prod.ext hthr h)
  · exact .inr (.inr (.inr (.inl
      (TcMma.StoreDoneBefore.of_po ⟨_, hgy⟩ ⟨_, hgx⟩ (hthr ▸ hg) hthr.symm h))))

/-- A PV MMA and a store of one CTA are ordered (from `PvStoreOrder`). -/
theorem pv_st_order (hPS : PvStoreOrder L X) {x y : EvId} {b : Nat} (hx : PvW L X x b)
    (hb : b ≤ 128) (hy : StW L X y) (hc : x.1 / L.block = y.1 / L.block) :
    TcMma.WriteBefore L X x y ∨ TcMma.WriteBefore L X y x := by
  obtain ⟨pc, s, acc, hgx, -⟩ := hx
  obtain ⟨pc', a, vals, hgy, -⟩ := hy
  rcases hPS x y pc pc' b s acc _ a vals hgx (by omega) hgy hc with h | h
  · exact .inl (.inl (.inl h))
  · exact .inr (.inr (.inl h))

/-- An MMA's write ordered before another write orders its accumulator read before it. -/
theorem acc_order {r w : EvId} {pc d : Nat} {s : TcMma.OperandSpec} {a : Bool}
    {mask : List Nat} (hr : X.get r = some ⟨pc, .tc (.mma d s a mask)⟩)
    (h : TcMma.WriteBefore L X r w) : TcMma.ReadBefore L X .acc r w := by
  rcases h with (h | h) | ⟨⟨_, _, _, pc', h⟩, -⟩ | ⟨-, -, _, _, _, _, _, ⟨pc', h⟩, -⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · rw [hr] at h
    cases h
  · rw [hr] at h
    cases h

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : TmemRows P L X) (hO : MmaOne L X) (hPS : PvStoreOrder L X)
include hp hX hFw hR hO hPS

/-- **Every two Tensor Memory writes of a cell are ordered.** -/
theorem writes_safe : TcMma.WritesSafe L X := by
  intro x y cell hx hy
  obtain ⟨hcx, cx⟩ := writer_cases hp hX hR hx
  obtain ⟨hcy, cy⟩ := writer_cases hp hX hR hy
  have hc : x.1 / L.block = y.1 / L.block := hcx.symm.trans hcy
  rcases cx with ⟨k, ⟨pc, s, hk, hgx, hon, hops⟩, h1, h2⟩ |
      ⟨b, ⟨pc, s, a, hgx, hon, hops⟩, hb, hb', h1, h2⟩ |
      ⟨k, ⟨pc, c, hk, hgx, hon, ha, -⟩, h1, h2⟩ | ⟨hsx, h1, hl⟩ <;>
    rcases cy with ⟨k', ⟨pc', s', hk', hgy, hon', hops'⟩, h1', h2'⟩ |
      ⟨b', ⟨pc', s', a', hgy, hon', hops'⟩, hb2, hb2', h1', h2'⟩ |
      ⟨k', ⟨pc', c', hk', hgy, hon', ha', -⟩, h1', h2'⟩ | ⟨hsy, h1', hl'⟩
  all_goals try (exfalso; omega)
  · exact mma_order hp hX (.inl rfl) hgx hgy hops hops' (mma_same hO hgx hgy hon hon' hc)
  · obtain rfl : b = b' := by omega
    exact mma_order hp hX (.inr rfl) hgx hgy hops hops' (mma_same hO hgx hgy hon hon' hc)
  · exact .inr (pv_st_order hPS ⟨pc, s, a, hgx, hon, hops⟩ hb hsy hc)
  · have ht := mma_same hO hgx hgy hon hon' hc
    obtain ⟨g, i⟩ := x
    obtain ⟨g', j⟩ := y
    simp only at ht
    subst ht
    obtain ⟨⟨-, r1, r2⟩, -⟩ := hon
    obtain ⟨⟨-, r1', r2'⟩, -⟩ := hon'
    have := mma_cp_once hp hX hFw hgx hgy ⟨r1, r2⟩ ⟨r1', r2'⟩ (by rw [ha, ha']; omega)
    exact .inl (by rw [this])
  · rcases pv_st_order hPS ⟨pc', s', a', hgy, hon', hops'⟩ hb2 hsx hc.symm with h | h
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  · have hb := hp.block
    rw [hb] at hc
    exact st_order hX hsx hsy (by omega)

/-- **Every MMA read and shift read is ordered with every write of its cell.** -/
theorem reads_safe : TcMma.ReadsSafe L X := by
  refine TcMma.readsSafe_iff.mpr ⟨?_, ?_, ?_⟩
  · intro r w cell hr hw
    have hwr := acc_write hX hR hr
    obtain ⟨d, s, mask, row, col, ⟨pc, he⟩, hc⟩ := hr
    rcases writes_safe hp hX hFw hR hO hPS r w cell hwr hw with h | h | h
    · exact .inl h
    · exact .inr (.inr (acc_order he h))
    · exact .inr (.inl h)
  · intro r w cell hr hw
    obtain ⟨d, s, acc, mask, index, b, ⟨pc, he⟩, hac⟩ := hr
    have hg := V5.Frame.lt_of_get hX he
    obtain ⟨hcw, cw⟩ := writer_cases hp hX hR hw
    rcases tc_role hR hg he rfl with ⟨-, hW⟩ | ⟨hat, hM⟩ | ⟨_, _, _, hc'⟩
    · rcases hW with h | h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨-, _, _, h⟩ <;> cases h
    · rcases hM with h | ⟨_, _, -, -, h, -⟩ | ⟨_, h, -⟩ | ⟨_, k, hk, hpc, h, hops⟩ |
        ⟨_, _, k, -, -, h, -, hops⟩ <;> cases h
      · obtain ⟨hcr, h1, h2⟩ := TmemRow.qk_aCell hk hops hac
        obtain ⟨hlo, hhi⟩ := ops_cta hp hg (.inl rfl) hops
        have hcc : r.1 / L.block = w.1 / L.block := by
          rcases hcr with h | h
          · rw [← hlo, ← h, hcw]
          · rw [← hhi, ← h, hcw]
        have hon : MmaOn L r.1 pc :=
          ⟨hat, by simp only [TmemRow.qkPc] at hpc; split at hpc <;> omega⟩
        rcases cw with ⟨k', -, h1', h2'⟩ | ⟨b', -, hb2, -, h1', h2'⟩ |
          ⟨k', ⟨pc', c, hk', hgw, hon', ha, hsh⟩, h1', h2'⟩ | ⟨-, h1', -⟩
        · omega
        · omega
        · obtain rfl : k' = k := by omega
          have ht := (mma_same hO he hgw hon hon' hcc).symm
          obtain ⟨⟨-, r1, r2⟩, -⟩ := hon
          obtain ⟨⟨-, r1', r2'⟩, -⟩ := hon'
          obtain ⟨g, i⟩ := r
          obtain ⟨g', j⟩ := w
          simp only at ht
          subst ht
          have hlt := mma_cp_first hp hX hFw hgw he ⟨r1', r2'⟩ ⟨r1, r2⟩
          obtain ⟨haT, -⟩ := hops
          refine .inr (.inl (.inr (.inr ⟨TcMma.sameWarp_self hg, .inl
            (TcMma.baseCausality_of_tc_po hgw rfl hlt (len_of_get he)), c, _, _, _, _, ⟨pc', hgw⟩,
            by rw [hsh]; decide, ⟨pc, he⟩, by rw [haT, ha]⟩)))
        · omega
      · obtain ⟨haT, -⟩ := hops
        simp [TcMma.aCell, haT] at hac
    · cases hc'
  · rintro r w cell ⟨sp, ⟨pc, he⟩, -⟩ -
    exact absurd rfl (V5.Cert.no_shift_of_code hX code_noShift he sp)

end

end TmRace

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The last store's barrier as an object

From `mbar_use` and the rows only. `lastStoreDone` of CTA `c` is named by the startup's
initialization (count 128), the unit arrivals of warpgroup 0's 128 lanes at pc 200 (`wg0Lane L c
b`, threads 0–127 of the CTA) and the TMA lane's first poll at pc 2209 with parity 0
(`lastStore_use`). It is a `MbarRing.Unit.Obj` of the warpgroup-0 lanes polled with offset 0
(`lastStore_obj`; library pattern `UnitObject`).

**Observe / Lag** (not here): the TMA lane's one poll observes phase 0, which holds every lane's
first arrival (`Unit.Obj.card_phase` and `phase_all`, no reuse: one arrival per lane, an input of
lane W1 like `QueryTime`'s counts); its Lag needs the TMA lane's waiter time against
warpgroup 0's time to pc 200. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- Lane `b` of warpgroup 0 of CTA `c`. -/
@[expose]
def wg0Lane (L : Launch) (c : Nat) (b : Fin 128) : Nat := c * L.block + b.val

theorem wg0Lane_inj (L : Launch) (c : Nat) : Function.Injective (wg0Lane L c) := by
  intro a b h
  simp only [wg0Lane] at h
  exact Fin.ext (by omega)

/-- **A warpgroup-0 lane is a lane `wg0Lane` of its CTA.** -/
theorem wg0_lane (hp : Pre P L m) {g pc : Nat} (hw : MbarRow.Wg0At L g pc) :
    ∃ b, g = wg0Lane L (g / L.block) b := by
  obtain ⟨h4, -, -⟩ := hw
  simp only [MbarRow.warp, tidOf_x_eq hp] at h4
  refine ⟨⟨g % 384, by omega⟩, ?_⟩
  simp only [wg0Lane, hp.block]
  omega

/-- **The uses of `lastStoreDone` of CTA `c`**: the initialization, the TMA lane's first poll
with parity 0, or a warpgroup-0 lane's unit arrival. -/
theorem lastStore_use (hR : MbarRows P L X) {c g k : Nat} {e : Event}
    (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hm : MbarRow.Names e (mbarLoc L c .lastStoreDone)) :
    (∃ n, e.kind = .mbInit (mbarLoc L c .lastStoreDone) n) ∨
      (MbarRow.TmaAt L g e.pc ∧ g / L.block = c ∧ MbarRow.Wait e (mbarLoc L c .lastStoreDone) 0 ∧
        okPolls (mbarLoc L c .lastStoreDone) ((X.tr g).take k) = 0) ∨
      MbarRow.Wg0At L g e.pc ∧ g / L.block = c ∧
        MbarRow.Arrive e (mbarLoc L c .lastStoreDone) 0 := by
  rcases mbar_use hR hg he hm with ⟨-, ⟨-, j, -, -, hk⟩⟩ | ⟨hw, h⟩ | ⟨-, h⟩ | ⟨hw, h⟩ |
    ⟨-, h⟩ | ⟨-, h⟩
  · exact .inl ⟨_, hk⟩
  · cases h with
    | coordReady _ hl _ | qkDone _ hl _ | coordFree _ hl _ | soReady _ hl _ | svDone _ hl _ =>
      nomatch (fam_eq hl).2
    | lastStore _ hl hk => exact .inr (.inr ⟨hw, (fam_eq hl).1.symm, hk⟩)
  · cases h with
    | qLoad _ hl _ | qArrive _ hl _ | qWait _ hl _ _ | qCommit _ hl _ | qCopyWait _ hl _ _
    | kvWait _ hl _ | qkCommit _ hl _ | soWait _ hl _ | svCommit _ hl _ => nomatch (fam_eq hl).2
  · cases h with
    | qWait _ hl _ _ | coordWait _ hl _ | freeWait _ hl _ | rawLoad _ hl _ | rawArrive _ hl _
    | coordFree _ hl _ => nomatch (fam_eq hl).2
    | lastWait _ hl hk h0 => exact .inr (.inl ⟨hw, (fam_eq hl).1.symm, hk, h0⟩)
  · cases h with
    | freeWait _ hl _ | readyArrive _ hl _ => nomatch (fam_eq hl).2
  · cases h with
    | qWait _ hl _ _ | rawWait _ hl _ | svWait _ hl _ | readyArrive _ hl _ | freeArrive _ hl _ =>
      nomatch (fam_eq hl).2

/-- **`lastStoreDone` of CTA `c` is a unit object of warpgroup 0's 128 lanes**, polled with
offset 0. -/
theorem lastStore_obj (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (c : Nat) : Unit.Obj X (mbarLoc L c .lastStoreDone) 128 (wg0Lane L c) 0 :=
  unit_of_uses hX hR (by decide) (wg0Lane_inj L c) (Nat.zero_le _)
    (initFirst hp hX hFw hR hI hB c .lastStoreDone) fun he hm => by
    rcases lastStore_use hR (V5.Frame.lt_of_get hX he) he hm with hk | ⟨-, -, hk, h0⟩ |
      ⟨hw, hc, hk⟩
    · exact .inl hk
    · exact .inr (.inl ⟨_, hk, by rw [h0]⟩)
    · obtain ⟨b, hb⟩ := wg0_lane hp hw
      rw [hc] at hb
      exact .inr (.inr ⟨⟨b, hb⟩, hk⟩)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section

/-! # The last store's barrier: progress row (`last_store_done`, wait at 2209)

The TMA lane waits once, at pc 2209, on `lastStoreDone` of its CTA with parity 0. Warpgroup 0's
128 lanes arrive on it once each at pc 200 (`wg0_lastArr`: an arrival is a lane's first), so the
object never completes a second phase and its reuse paths are vacuous (`lastReach`). On the glued
table (`Lib/Slots.lean`) a warpgroup-0 lane that has not arrived is at most at `lastArr + 1`
(`wg0_lastEarly`), one that exited has arrived (`wg0_lastExit`), and the TMA lane at its wait is
at `lastWait` with no earlier successful poll (`tma_lastWait`): the schedule `lastStore_lag`
(`VProgress.LagN`, `τ _ = lastWait`, `δ = 0`, `U = 1`). At a blocked poll the object is in phase 0
and some warpgroup-0 lane has not arrived (`Unit.Obj.reach_short`); it lags the TMA lane
(`lastStore_blk`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A warpgroup-0 lane of CTA `c` is of warps 0–3 and of CTA `c`. -/
theorem wg0Lane_at (hp : Pre P L m) (c : Nat) (b : Fin 128) :
    MbarRow.warp L (wg0Lane L c b) < 4 ∧ wg0Lane L c b / L.block = c := by
  have hb := b.isLt
  simp only [MbarRow.warp, wg0Lane, tidOf_x_eq hp, hp.block]
  omega

/-- The producers of `lastStoreDone` of CTA `c` while they lag: its warpgroup-0 lanes that have
not arrived. -/
@[expose]
def LastProd (L : Launch) (X : Execution) (c : Nat) (y : Nat) : Prop :=
  (∃ b, y = wg0Lane L c b) ∧ arrivals (mbarLoc L c .lastStoreDone) (X.tr y) = 0

/-- Lane `g`'s next event is the wait at 2209 on `lastStoreDone` of CTA `c`. -/
@[expose]
def LastCons (L : Launch) (m : Mem0) (X : Execution) (c : Nat) (g : Nat) : Prop :=
  ∃ p ok acq sc, VProgress.NextEv L kernel Assumptions.all m X g
    ⟨2209, .wait (mbarLoc L c .lastStoreDone) p ok acq sc⟩

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **The `lastStoreDone` schedule** of CTA `c`. -/
theorem lastStore_lag (hub : ¬ HasUb X) (c : Nat) :
    VProgress.LagN (timed P L) X (mbarLoc L c .lastStoreDone) 0 (LastProd L X c) (LastCons L m X c)
      (fun _ => lastWait) 1 (arrivesOn (mbarLoc L c .lastStoreDone)) := by
  refine ⟨fun _ _ _ => Nat.le_refl _, fun g hg => ?_, fun y hy hyt => ?_,
    fun y k pc hy hx => ?_, fun g hg => ?_⟩
  · obtain ⟨p, ok, acq, sc, hn⟩ := hg
    exact (tma_lastWait hp hX hFw hn).2.2
  · obtain ⟨⟨b, rfl⟩, h0⟩ := hy
    obtain ⟨hw, hc⟩ := wg0Lane_at hp c b
    have h := wg0_lastEarly hp hX hFw hub hw hyt (by rw [MbarRow.loc, hc]; exact h0)
    have h1 : lastArr + 1 < lastWait := by decide
    omega
  · obtain ⟨⟨b, rfl⟩, -⟩ := hy
    obtain ⟨hw, hc⟩ := wg0Lane_at hp c b
    have h := wg0_lastExit hp hX hFw hw hx (startup_exit hp hX hFw hx)
    rw [MbarRow.loc, hc] at h
    exact h
  · obtain ⟨p, ok, acq, sc, hn⟩ := hg
    exact (tma_lastWait hp hX hFw hn).2.1

/-- **No reuse of `lastStoreDone`**: its reuse paths as lane `g` polls it are vacuous, every
warpgroup-0 arrival being the lane's first (`wg0_lastArr`). -/
theorem lastReach (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (c g : Nat) :
    Unit.Reach L kernel Assumptions.all X (mbarLoc L c .lastStoreDone) 128 (wg0Lane L c) 0 g := by
  intro x hx j hj
  obtain ⟨-, ⟨pc, sc, he⟩, hcnt⟩ := (lastStore_obj hp hX hFw hR hI hB c).S_rec hx
  have h0 : arrivals (mbarLoc L c .lastStoreDone) ((X.tr (wg0Lane L c x.1)).take
      (Unit.it X (mbarLoc L c .lastStoreDone) (wg0Lane L c) x.1 x.2).2) = 0 :=
    wg0_lastArr hp hX hFw x.1.isLt he
  omega

/-- **The TMA lane's wait on `lastStoreDone` is blocked** by a warpgroup-0 lane that has not
arrived, when the object's records do not fault. -/
theorem lastStore_blk (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (hub : ¬ HasUb X) {g : Nat} {sc : MbarScope}
    (hff : ∀ r ∈ X.objects (MbarRow.loc L g .lastStoreDone), r.fault = none)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨2209, .wait (MbarRow.loc L g .lastStoreDone) 0 false true sc⟩) :
    VProgress.WaitBlk (timed P L) X g (MbarRow.loc L g .lastStoreDone) 0 := by
  simp only [MbarRow.loc] at hff hn ⊢
  obtain ⟨⟨k, e, he, hu, hon⟩, hlt, -⟩ := tma_lastWait hp hX hFw hn
  have hg := hn.lt
  have hb0 := bar0_before hp hX hFw he hu (by have := hon.2; omega)
  have O := lastStore_obj hp hX hFw hR hI hB (g / L.block)
  obtain ⟨st, hst⟩ := Unit.final_of_init hX O.init O.noInval
    (objects_ne hp hX hFw hI hg (.inl (List.getElem?_eq_some_iff.mp he).1) hb0 .lastStoreDone)
  refine ⟨st, hst, fun hpar => ?_⟩
  obtain ⟨hph, b, hb⟩ := O.reach_short hX (lastReach hp hX hFw hR hI hB _ g) hff hst
    (Nat.zero_le _) (by omega)
  obtain ⟨hw, hc⟩ := wg0Lane_at hp (g / L.block) b
  have hyl : wg0Lane L (g / L.block) b < L.threads := by
    have := b.isLt
    have h := NamedBar.cta_thread_lt (NamedBar.cta_lt hg) (g := b.val)
      (by rw [hp.block]; omega)
    simp only [wg0Lane]
    omega
  have hne : X.tr g ≠ [] := by
    intro h
    simp [Execution.get, h] at he
  exact (lastStore_lag hp hX hFw hub (g / L.block)).blk hX hub hg ⟨_, _, _, _, hn⟩ hne
    ⟨⟨b, rfl⟩, by omega⟩ hyl (by rw [hc]) (by simp only [arrivals] at hb; omega)

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

end

section

-- domain: consistent
public section

/-! # A ring region of thread accesses is ordered

The shared tool of the ring regions (`tmaCoord`, `tokenValid`): a byte `l` of the region is
written by the producers `prod l` and read by the consumers `cons l` of one slot of a ring, whose
full barrier `F l` the producers arrive on once per use and the consumers poll once per use, and
whose empty barrier `E l` the consumers arrive on once per use and the producers poll once per
use, one poll ahead. A producer's write of use `u` follows `u` arrivals on `F l` and `u + 1`
successful polls of `E l`; a consumer's read of use `u` follows `u + 1` successful polls of `F l`
and `u` arrivals on `E l` (the per-use index of the access, from the roles' `Use` exports). Then
(`ring_ordered`):

* a write of use `u` is before a read of use `v ≥ u`: the read follows the consumer's poll of
  `F l` with `u` earlier ones, which observes the producer's arrival of use `u`
  (`UnitHandoff` with offset 0);
* a read of use `v` is before a write of use `u > v`: the write follows the producer's poll of
  `E l` with `v + 1` earlier ones, which observes the consumer's arrival of use `v` (offset 1);
* two writes of a byte are one thread's (`hww`), in program order (`same_thread`).

The library's `ConflictsOrdered.of_ring` (one global use number, one write per byte and use) does
not fit a region whose writes of one use are several events of one lane; this form takes the
counts directly. The handoffs come from a channel's observation lemma (`handoff_of_observes`):
its arrivals are releases and its polls acquires of CTA scope (`mbarWait_cta`).

`ring_async_ordered` is the form for a slot written by asynchronous operations (the raw tiles'
gathers) and read by threads. A write of use `u` (its issue follows `u + 1` successful polls of
`E l`) is finished for every consumer's poll of `F l` with `u` earlier ones (the channel's
observation of its completion). Then:

* a write of use `u` is before a read of use `v ≥ u`: the read follows the consumer's poll of use
  `u`, at which the write is finished (`AsyncFinished`, then program order);
* a read of use `v` is before a write of use `u > v`: the consumer's proxy fence between the read
  and its arrival of use `v` on `E l` (`ProxyBefore`), whose arrival the producer's poll before
  the issue observes;
* two writes of uses `u < u'` are ordered by a consumer's poll of use `u` (at which the first is
  finished) before its arrival of use `u` on `E l`, observed before the second issue
  (`AsyncChain`); two writes of one use at a byte are one write (`hww`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A poll of an mbarrier is an acquire of CTA scope.** -/
theorem mbarWait_cta (hX : Consistent L kernel Assumptions.all m X) (hR : MbarRows P L X)
    {w : EvId} {pc p : Nat} {l : Loc} {ok acq : Bool} {sc : MbarScope}
    (he : X.get w = some ⟨pc, .wait l p ok acq sc⟩) : acq = true ∧ sc = .cta := by
  rcases mbar_kind hX hR he rfl with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩ | ⟨_, hc, -⟩ |
    ⟨_, _, _, hc, -⟩
  · cases hc
  · cases hc
  · cases hc
    exact ⟨rfl, rfl⟩
  · cases hc
  · cases hc

/-- **A unit handoff from an observation lemma**: if a consumer's successful poll of `mb` with
`q + δ` earlier ones observes every producer's release arrival with `q` earlier ones, and the
producers and consumers are threads of one CTA, the arrivals and polls synchronize. -/
theorem handoff_of_observes (hX : Consistent L kernel Assumptions.all m X) (hR : MbarRows P L X)
    {mb : Loc} {prod cons : Nat → Prop} {δ : Nat}
    (hcta : ∀ g h, prod g → cons h → SameCta L g h)
    (hobs : ∀ {h j pc p acq sc q}, cons h → X.get (h, j) = some ⟨pc, .wait mb p true acq sc⟩ →
      okPolls mb ((X.tr h).take j) = q + δ → ∀ g, prod g →
      ∃ i pc' sc', X.get (g, i) = some ⟨pc', .arrive mb 0 1 true sc'⟩ ∧
        arrivals mb ((X.tr g).take i) = q ∧
        AsyncCopy.WaitObserves X (.thread (g, i)) (h, j) mb acq sc) :
    UnitHandoff L X mb prod cons δ := by
  intro h j pc p acq sc q hh hw hq g hg
  obtain ⟨i, pc', sc', ha, hi, hob⟩ := hobs hh hw hq g hg
  obtain ⟨rfl, -⟩ := mbarWait_cta hX hR hw
  exact ⟨i, hi, sc', ⟨0, 1, pc', ha⟩, sc, hob, Unit.Gate.scopesMeet (hcta g h hg hh) _ _⟩

/-- **A write and a read of one ring slot are ordered** by their uses. -/
theorem ring_pair {F E : Loc} {prod cons : Nat → Prop}
    (hF : UnitHandoff L X F prod cons 0) (hE : UnitHandoff L X E cons prod 1)
    {g k h j u v : Nat} (hg : prod g) (hh : cons h)
    (hu1 : arrivals F ((X.tr g).take k) = u) (hu2 : okPolls E ((X.tr g).take k) = u + 1)
    (hv1 : okPolls F ((X.tr h).take j) = v + 1) (hv2 : arrivals E ((X.tr h).take j) = v)
    (hk : k < (X.tr g).length) (hj : j < (X.tr h).length) :
    baseCausality L X (g, k) (h, j) ∨ baseCausality L X (h, j) (g, k) := by
  by_cases huv : u ≤ v
  · exact .inl (hF.baseCausality_of_counts (q := u) hh hg hu1.le (by omega) hj)
  · exact .inr (hE.baseCausality_of_counts (q := v) hg hh hv2.le (by omega) hk)

/-- **Only threads access a region no asynchronous operation reaches** (`async_region`: the
dequantized tiles, the P exchange and the raw tiles). -/
theorem region_thread (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {r : Region} (hd : ∀ b, r ≠ .dequant b) (hx : r ≠ .pExchange)
    (hw : ∀ b, r ≠ .raw b) {c : Nat} {e} {a : Acc} {w : Bool} {l : Loc}
    (hi : X.Intent e a w) (hc : a.Covers l) (hl : MemRow.LocIn L c r l) :
    ∃ i, e = .thread i := by
  cases e with
  | thread i => exact ⟨i, rfl⟩
  | async i p =>
    exfalso
    obtain ⟨g, k⟩ := i
    rcases async_region hp hX hFw hi hc hl.1 with ⟨b, h⟩ | h | ⟨b, h, -⟩
    · exact hd b (locIn_eq h hl).2.symm
    · exact hx (locIn_eq h.1 hl).2.symm
    · exact hw b (locIn_eq h hl).2.symm

/-- **A ring region of thread accesses is ordered**: every access of a byte `l` of `R` is a
thread's; a write is a producer's of the byte's slot with its write counts, a read a consumer's
with its read counts; two writes of a byte are one thread's. -/
theorem ring_ordered {R : Loc → Prop} {F E : Loc → Loc} {prod cons : Loc → Nat → Prop}
    (hF : ∀ l, R l → UnitHandoff L X (F l) (prod l) (cons l) 0)
    (hE : ∀ l, R l → UnitHandoff L X (E l) (cons l) (prod l) 1)
    (hcov : ∀ ref a w l, X.Intent ref a w → a.Covers l → R l → ∃ i, ref = .thread i)
    (hcls : ∀ g k a w l, X.Access (g, k) a w → a.Covers l → R l →
      (w = true ∧ prod l g ∧ ∃ u, arrivals (F l) ((X.tr g).take k) = u ∧
        okPolls (E l) ((X.tr g).take k) = u + 1) ∨
      (w = false ∧ cons l g ∧ ∃ u, okPolls (F l) ((X.tr g).take k) = u + 1 ∧
        arrivals (E l) ((X.tr g).take k) = u))
    (hww : ∀ g k g' k' a b l, X.Access (g, k) a true → X.Access (g', k') b true →
      a.Covers l → b.Covers l → R l → g = g') :
    ByteOrdered L X R := by
  intro e f a b l hcon ha hb hl _
  obtain ⟨hne, we, wf, he, hf, hw, hov⟩ := hcon
  obtain ⟨⟨g, k⟩, rfl⟩ := hcov e a we l he ha hl
  obtain ⟨⟨h, j⟩, rfl⟩ := hcov f b wf l hf hb hl
  have he' : X.Access (g, k) a we := he
  have hf' : X.Access (h, j) b wf := hf
  have lift : ∀ {x y : EvId}, baseCausality L X x y →
      ByteCausality L X l (.thread x) (.thread y) := fun h => .direct (.of_base L h)
  rcases hcls g k a we l he' ha hl with ⟨rfl, hpg, u, hu1, hu2⟩ | ⟨rfl, hcg, u, hu1, hu2⟩ <;>
    rcases hcls h j b wf l hf' hb hl with ⟨rfl, hph, v, hv1, hv2⟩ | ⟨rfl, hch, v, hv1, hv2⟩
  · obtain rfl := hww g k h j a b l he' hf' ha hb hl
    exact same_thread he' hf' (fun h' => hne (by rw [h'])) hov l
  · exact (ring_pair (hF l hl) (hE l hl) hpg hch hu1 hu2 hv1 hv2 he'.lt hf'.lt).imp lift lift
  · exact (ring_pair (hF l hl) (hE l hl) hph hcg hv1 hv2 hu1 hu2 hf'.lt he'.lt).symm.imp
      lift lift
  · rcases hw with h | h <;> cases h

/-- Prefix counts of arrivals grow. -/
private theorem arrivals_mono {mb : Loc} {g a b : Nat} (h : a ≤ b) :
    arrivals mb ((X.tr g).take a) ≤ arrivals mb ((X.tr g).take b) :=
  (List.take_isPrefix_take.mpr (Or.inl h)).countP_le

/-- **The facts of a ring region written asynchronously and read by threads**: a thread access of
a byte `l` of `R` is a consumer's read with its read counts; an asynchronous access is a write of
a producer whose issue follows `u + 1` successful polls of `E l`, finished at every consumer's
poll of `F l` with `u` earlier ones; two writes of one use at a byte are one; a byte with a
producer has a consumer; a consumer's arrival on `E l` follows more successful polls of `F l` than
its earlier arrivals, and a proxy fence follows its reads before it. -/
structure AsyncRing (L : Launch) (X : Execution) (R : Loc → Prop) (F E : Loc → Loc)
    (prod cons : Loc → Nat → Prop) : Prop where
  hE : ∀ l, R l → UnitHandoff L X (E l) (cons l) (prod l) 1
  hcta : ∀ l g, R l → prod l g ∨ cons l g →
    g < L.threads ∧ l.space = .shared ∧ l.cta = g / L.block
  hcons : ∀ l g, R l → prod l g → ∃ h, cons l h
  hrd : ∀ g k a w l, X.Access (g, k) a w → a.Covers l → R l →
    w = false ∧ cons l g ∧ ∃ v, okPolls (F l) ((X.tr g).take k) = v + 1 ∧
      arrivals (E l) ((X.tr g).take k) = v
  hwr : ∀ g k p a w l, X.Intent (.async (g, k) p) a w → a.Covers l → R l →
    w = true ∧ (∃ t, p = .write t) ∧ prod l g ∧ k < (X.tr g).length ∧
    ∃ u, okPolls (E l) ((X.tr g).take k) = u + 1 ∧
      ∀ h j pc par acq sc, cons l h → X.get (h, j) = some ⟨pc, .wait (F l) par true acq sc⟩ →
        okPolls (F l) ((X.tr h).take j) = u → AsyncFinished L X (g, k) p (h, j)
  hww : ∀ g k p g' k' p' a b l, X.Intent (.async (g, k) p) a true →
    X.Intent (.async (g', k') p') b true → a.Covers l → b.Covers l → R l →
    okPolls (E l) ((X.tr g).take k) = okPolls (E l) ((X.tr g').take k') →
    g = g' ∧ k = k' ∧ p = p'
  harr : ∀ l h ia pc tx cnt sc, R l → cons l h →
    X.get (h, ia) = some ⟨pc, .arrive (E l) tx cnt true sc⟩ →
    arrivals (E l) ((X.tr h).take ia) < okPolls (F l) ((X.tr h).take ia)
  hfence : ∀ l h j ia a pc tx cnt sc, R l → cons l h → X.Access (h, j) a false → j ≤ ia →
    X.get (h, ia) = some ⟨pc, .arrive (E l) tx cnt true sc⟩ →
    ∃ jf, j < jf ∧ jf < ia ∧ X.IsProxyFence (h, jf) (.async (some (.shared .cta))) none

section
variable {R : Loc → Prop} {F E : Loc → Loc} {prod cons : Loc → Nat → Prop}

/-- **A read of use `v` and an asynchronous write of use `u` of one byte**: the write is before
the read when `u ≤ v` (the read follows the consumer's poll of use `u`, at which the write is
finished), the read before the write when `v < u` (the consumer's proxy fence between the read and
its arrival of use `v` on `E l`, observed by the producer's poll before the issue). -/
theorem AsyncRing.rw_use (h : AsyncRing L X R F E prod cons) {g k gi ki : Nat}
    {p : AsyncCopy.Part} {a' b' : Acc} {l : Loc} {u v : Nat} (hr : X.Access (g, k) a' false)
    (hwi : X.Intent (.async (gi, ki) p) b' true) (hca : a'.Covers l) (hcb : b'.Covers l)
    (hl : R l) (hv : okPolls (F l) ((X.tr g).take k) = v + 1)
    (hu : okPolls (E l) ((X.tr gi).take ki) = u + 1) :
    (u ≤ v → ByteCausality L X l (.async (gi, ki) p) (.thread (g, k))) ∧
      (v < u → ByteCausality L X l (.thread (g, k)) (.async (gi, ki) p)) := by
  obtain ⟨hE, hcta, hcons, hrd, hwr, -, harr, hfence⟩ := h
  obtain ⟨-, hc, v', hv1, hv2⟩ := hrd g k a' false l hr hca hl
  obtain ⟨-, ⟨t, rfl⟩, hpi, hil, u', hu', hobs⟩ := hwr gi ki p b' true l hwi hcb hl
  obtain rfl : v = v' := by omega
  obtain rfl : u = u' := by omega
  obtain ⟨hgt, hsp, hgc⟩ := hcta l g hl (.inr hc)
  obtain ⟨hit, -, hic⟩ := hcta l gi hl (.inl hpi)
  have hcov : AsyncCovers X (gi, ki) (.write t) l := ⟨b', true, hwi, hcb⟩
  refine ⟨fun huv => ?_, fun hvu => ?_⟩
  · obtain ⟨j', pc, par, acq, sc, hj', hw', hq⟩ :=
      UnitHandoff.exists_poll (X := X) (m := F l) (h := g) (f := k) (c := u) (by omega)
    exact .direct ⟨hcov, (g, j'), hobs g j' pc par acq sc hc hw' hq,
      .inl (base_of_poll hw' hj' hr.lt)⟩
  · obtain ⟨pp, pc, par, acq, sc, hpp, hwp, hqp⟩ :=
      UnitHandoff.exists_poll (X := X) (m := E l) (h := gi) (f := ki) (c := v + 1) (by omega)
    obtain ⟨ia, hia, rs, ⟨tx, cnt, pca, hga⟩, -⟩ :=
      hE l hl gi pp pc par acq sc v hpi hwp hqp g hc
    have hjia : k ≤ ia := arrival_index_ge hga (by simp [arrivesOn, sourceArrive]) hia hv2.le
    obtain ⟨jf, hjf, hfia, hfen⟩ := hfence l g k ia a' pca tx cnt rs hl hc hr hjia hga
    have hflen : jf < (X.tr g).length := lt_trans hfia (len_of_get hga)
    refine .direct ⟨hcov, .inl ⟨(g, jf), _, _, hfen, hgt, ⟨hsp, hgc⟩,
      ⟨hgt, hit, by rw [← hgc, ← hic]⟩, .single (.inl ⟨rfl, hjf, hflen, fun hs => ?_⟩),
      (hE l hl).hb hpi hwp hqp hc ((arrivals_mono hfia.le).trans hia.le) hpp hil⟩⟩
    have h1 := hs.1
    obtain ⟨pcf, hfg⟩ := hfen
    rw [hfg] at h1
    simp [Event.acc] at h1

/-- **Two asynchronous writes of uses `u < u'` of one byte are ordered**: a consumer's poll of use
`u` (at which the first is finished) is before its arrival of use `u` on `E l`, observed before
the second issue. -/
theorem AsyncRing.ww_use (h : AsyncRing L X R F E prod cons) {g k g' k' : Nat}
    {p p' : AsyncCopy.Part} {a' b' : Acc} {l : Loc} {u u' : Nat}
    (h1 : X.Intent (.async (g, k) p) a' true) (h2 : X.Intent (.async (g', k') p') b' true)
    (hca : a'.Covers l) (hcb : b'.Covers l) (hl : R l)
    (hu1 : okPolls (E l) ((X.tr g).take k) = u + 1)
    (hu2 : okPolls (E l) ((X.tr g').take k') = u' + 1) (huu : u < u') :
    ByteCausality L X l (.async (g, k) p) (.async (g', k') p') := by
  obtain ⟨hE, hcta, hcons, hrd, hwr, -, harr, hfence⟩ := h
  obtain ⟨-, -, hpi, -, u1, hu, hobs⟩ := hwr g k p a' true l h1 hca hl
  obtain ⟨-, -, hpi', hil', -, -, -⟩ := hwr g' k' p' b' true l h2 hcb hl
  obtain rfl : u = u1 := by omega
  obtain ⟨hit, -, hic⟩ := hcta l g hl (.inl hpi)
  obtain ⟨hit', -, hic'⟩ := hcta l g' hl (.inl hpi')
  obtain ⟨h0, hc0⟩ := hcons l g hl hpi
  obtain ⟨pp, pc, par, acq, sc, hpp, hwp, hqp⟩ :=
    UnitHandoff.exists_poll (X := X) (m := E l) (h := g') (f := k') (c := u + 1) (by omega)
  obtain ⟨ia, hia, rs, ⟨tx, cnt, pca, hga⟩, -⟩ :=
    hE l hl g' pp pc par acq sc u hpi' hwp hqp h0 hc0
  have hlt := harr l h0 ia pca tx cnt rs hl hc0 hga
  obtain ⟨j', pc2, par2, acq2, sc2, hj', hw2, hq2⟩ :=
    UnitHandoff.exists_poll (X := X) (m := F l) (h := h0) (f := ia) (c := u) (by omega)
  exact .direct ⟨.inl ⟨hit, hit', hic.symm.trans hic'⟩, .direct ⟨⟨a', true, h1, hca⟩,
    ⟨b', true, h2, hcb⟩, .inl ⟨(h0, j'), hobs h0 j' pc2 par2 acq2 sc2 hc0 hw2 hq2,
      (hE l hl).hb hpi' hwp hqp hc0 ((arrivals_mono hj'.le).trans hia.le) hpp hil'⟩⟩⟩

/-- **A ring region written asynchronously and read by threads is ordered**
(`AsyncRing`). -/
theorem ring_async_ordered (h : AsyncRing L X R F E prod cons) : ByteOrdered L X R := by
  intro e f a b l hcon ha hb hl _
  obtain ⟨hne, we, wf, he, hf, hw, -⟩ := hcon
  have hrd := h.hrd
  have hwr := h.hwr
  have hww := h.hww
  -- a read and a write
  have rw_ord : ∀ {g k gi ki p} {a' b' : Acc}, X.Access (g, k) a' false →
      X.Intent (.async (gi, ki) p) b' true → a'.Covers l → b'.Covers l →
      ByteCausality L X l (.thread (g, k)) (.async (gi, ki) p) ∨
        ByteCausality L X l (.async (gi, ki) p) (.thread (g, k)) := by
    intro g k gi ki p a' b' hr hwi hca hcb
    obtain ⟨-, -, v, hv1, -⟩ := hrd g k a' false l hr hca hl
    obtain ⟨-, -, -, -, u, hu, -⟩ := hwr gi ki p b' true l hwi hcb hl
    have hh := h.rw_use hr hwi hca hcb hl hv1 hu
    by_cases huv : u ≤ v
    · exact .inr (hh.1 huv)
    · exact .inl (hh.2 (by omega))
  have ww_chain : ∀ {g k p g' k' p'} {a' b' : Acc} {u u' : Nat},
      X.Intent (.async (g, k) p) a' true → X.Intent (.async (g', k') p') b' true →
      a'.Covers l → b'.Covers l → okPolls (E l) ((X.tr g).take k) = u + 1 →
      okPolls (E l) ((X.tr g').take k') = u' + 1 → u < u' →
      ByteCausality L X l (.async (g, k) p) (.async (g', k') p') :=
    fun h1 h2 hca hcb hu1 hu2 huu => h.ww_use h1 h2 hca hcb hl hu1 hu2 huu
  cases e with
  | thread x =>
    obtain ⟨g, k⟩ := x
    obtain ⟨rfl, -⟩ := hrd g k a we l he ha hl
    cases f with
    | thread y =>
      obtain ⟨h, j⟩ := y
      obtain ⟨rfl, -⟩ := hrd h j b wf l hf hb hl
      rcases hw with h | h <;> cases h
    | async i p =>
      obtain ⟨gi, ki⟩ := i
      obtain ⟨rfl, -⟩ := hwr gi ki p b wf l hf hb hl
      exact rw_ord he hf ha hb
  | async i p =>
    obtain ⟨gi, ki⟩ := i
    obtain ⟨rfl, -⟩ := hwr gi ki p a we l he ha hl
    cases f with
    | thread y =>
      obtain ⟨h, j⟩ := y
      obtain ⟨rfl, -⟩ := hrd h j b wf l hf hb hl
      exact (rw_ord hf he hb ha).symm
    | async i' p' =>
      obtain ⟨gi', ki'⟩ := i'
      obtain ⟨rfl, -⟩ := hwr gi' ki' p' b wf l hf hb hl
      obtain ⟨-, -, -, -, u, hu, -⟩ := hwr gi ki p a true l he ha hl
      obtain ⟨-, -, -, -, u', hu', -⟩ := hwr gi' ki' p' b true l hf hb hl
      rcases lt_trichotomy u u' with h | rfl | h
      · exact .inl (ww_chain he hf ha hb hu hu' h)
      · obtain ⟨rfl, rfl, rfl⟩ := hww gi ki p gi' ki' p' a b l he hf ha hb hl (hu.trans hu'.symm)
        exact (hne rfl).elim
      · exact .inr (ww_chain hf he hb ha hu' hu h)

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

section

public section

/-! # The raw KV ring's barriers as objects

From `mbar_use` and the rows only. Slot `s` of the two-slot raw ring of CTA `c` has two barriers:

* `rawReady s` is named by the startup's initialization (count 1), the TMA lane's sixteen gather4
  loads of 2304 bytes (pcs `rawLoadPcs`) and its arrival expecting 36864 bytes (pc 2305), and the
  dequant lanes' polls at pc 2677 with the parity of their earlier successful polls
  (`rawReady_use`). With one TMA lane per CTA (`TmaOne`) it is a `MbarRing.TmaUnits.Obj` of the
  CTA's `tmaThread` with sixteen loads of 2304 bytes (`rawReady_obj`; library pattern `TmaUnits`).
* `rawFree s` is named by the initialization (count 128), the TMA lane's polls at pc 2245 with
  the parity of its earlier successful polls plus one, and the dequant lanes' unit arrivals at pc
  3599 (`rawFree_use`). It is a `MbarRing.Unit.Obj` of the 128 dequant lanes `deqLane L c b`
  (threads 256–383 of the CTA), polled with offset 1 (`rawFree_obj`; library pattern
  `UnitObject`).

The objects' first record is their initialization (`initFirst`), whose inputs `InitRows` and
`Bar0Rows` they take. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- Dequant lane `b` of CTA `c` (warpgroup 2, threads 256–383). -/
@[expose]
def deqLane (L : Launch) (c : Nat) (b : Fin 128) : Nat := c * L.block + 256 + b.val

theorem deqLane_inj (L : Launch) (c : Nat) : Function.Injective (deqLane L c) := by
  intro a b h
  simp only [deqLane] at h
  exact Fin.ext (by omega)

/-- **A warpgroup-2 lane is a dequant lane of its CTA.** -/
theorem deq_lane (hp : Pre P L m) {g pc : Nat} (hw : MbarRow.DequantAt L g pc) :
    ∃ b, g = deqLane L (g / L.block) b := by
  obtain ⟨h8, h12, -, -⟩ := hw
  simp only [MbarRow.warp, tidOf_x_eq hp] at h8 h12
  refine ⟨⟨g % 384 - 256, by omega⟩, ?_⟩
  simp only [deqLane, hp.block]
  omega

/-- **The uses of `rawReady s` of CTA `c`**: the initialization, the CTA's TMA lane's loads of 2304
bytes and arrivals expecting 36864 bytes, or a dequant lane's poll with the parity of its earlier
successful polls. -/
theorem rawReady_use (hR : MbarRows P L X) {c g k : Nat} {s : Fin 2} {e : Event}
    (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hm : MbarRow.Names e (mbarLoc L c (.rawReady s))) :
    (∃ n, e.kind = .mbInit (mbarLoc L c (.rawReady s)) n) ∨
      MbarRow.TmaAt L g e.pc ∧ MbarRow.TmaUse L X g k e (mbarLoc L c (.rawReady s)) ∧
        g / L.block = c ∧ (MbarRow.Issue e (mbarLoc L c (.rawReady s)) 2304 ∨
          MbarRow.Arrive e (mbarLoc L c (.rawReady s)) 36864) ∨
      MbarRow.DequantAt L g e.pc ∧ g / L.block = c ∧
        MbarRow.Wait e (mbarLoc L c (.rawReady s))
          (okPolls (mbarLoc L c (.rawReady s)) ((X.tr g).take k) % 2) := by
  rcases mbar_use hR hg he hm with ⟨-, ⟨-, j, -, -, hk⟩⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨hw, h⟩ | ⟨-, h⟩ |
    ⟨hw, h⟩
  · exact .inl ⟨_, hk⟩
  · cases h with
    | lastStore _ hl _ | coordReady _ hl _ | qkDone _ hl _ | coordFree _ hl _ | soReady _ hl _
    | svDone _ hl _ => nomatch (fam_eq hl).2
  · cases h with
    | qLoad _ hl _ | qArrive _ hl _ | qWait _ hl _ _ | qCommit _ hl _ | qCopyWait _ hl _ _
    | kvWait _ hl _ | qkCommit _ hl _ | soWait _ hl _ | svCommit _ hl _ => nomatch (fam_eq hl).2
  · cases h with
    | qWait _ hl _ _ | lastWait _ hl _ _ | coordWait _ hl _ | freeWait _ hl _ | coordFree _ hl _ =>
      nomatch (fam_eq hl).2
    | rawLoad hpc hl hk =>
      exact .inr (.inl ⟨hw, .rawLoad hpc hl hk, (fam_eq hl).1.symm, .inl hk⟩)
    | rawArrive hpc hl hk =>
      exact .inr (.inl ⟨hw, .rawArrive hpc hl hk, (fam_eq hl).1.symm, .inr hk⟩)
  · cases h with
    | freeWait _ hl _ | readyArrive _ hl _ => nomatch (fam_eq hl).2
  · cases h with
    | qWait _ hl _ _ | svWait _ hl _ | readyArrive _ hl _ | freeArrive _ hl _ =>
      nomatch (fam_eq hl).2
    | rawWait _ hl hk => exact .inr (.inr ⟨hw, (fam_eq hl).1.symm, hk⟩)

/-- **The uses of `rawFree s` of CTA `c`**: the initialization, the CTA's TMA lane's polls with
the parity of its earlier successful polls plus one, or a dequant lane's unit arrival. -/
theorem rawFree_use (hR : MbarRows P L X) {c g k : Nat} {s : Fin 2} {e : Event}
    (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hm : MbarRow.Names e (mbarLoc L c (.rawFree s))) :
    (∃ n, e.kind = .mbInit (mbarLoc L c (.rawFree s)) n) ∨
      MbarRow.TmaAt L g e.pc ∧ MbarRow.TmaUse L X g k e (mbarLoc L c (.rawFree s)) ∧
        g / L.block = c ∧ MbarRow.Wait e (mbarLoc L c (.rawFree s))
          ((okPolls (mbarLoc L c (.rawFree s)) ((X.tr g).take k) + 1) % 2) ∨
      MbarRow.DequantAt L g e.pc ∧ g / L.block = c ∧
        MbarRow.Arrive e (mbarLoc L c (.rawFree s)) 0 := by
  rcases mbar_use hR hg he hm with ⟨-, ⟨-, j, -, -, hk⟩⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨hw, h⟩ | ⟨-, h⟩ |
    ⟨hw, h⟩
  · exact .inl ⟨_, hk⟩
  · cases h with
    | lastStore _ hl _ | coordReady _ hl _ | qkDone _ hl _ | coordFree _ hl _ | soReady _ hl _
    | svDone _ hl _ => nomatch (fam_eq hl).2
  · cases h with
    | qLoad _ hl _ | qArrive _ hl _ | qWait _ hl _ _ | qCommit _ hl _ | qCopyWait _ hl _ _
    | kvWait _ hl _ | qkCommit _ hl _ | soWait _ hl _ | svCommit _ hl _ => nomatch (fam_eq hl).2
  · cases h with
    | qWait _ hl _ _ | lastWait _ hl _ _ | coordWait _ hl _ | rawLoad _ hl _ | rawArrive _ hl _
    | coordFree _ hl _ => nomatch (fam_eq hl).2
    | freeWait hpc hl hk =>
      exact .inr (.inl ⟨hw, .freeWait hpc hl hk, (fam_eq hl).1.symm, hk⟩)
  · cases h with
    | freeWait _ hl _ | readyArrive _ hl _ => nomatch (fam_eq hl).2
  · cases h with
    | qWait _ hl _ _ | rawWait _ hl _ | svWait _ hl _ | readyArrive _ hl _ =>
      nomatch (fam_eq hl).2
    | freeArrive _ hl hk => exact .inr (.inr ⟨hw, (fam_eq hl).1.symm, hk⟩)

/-- **`rawReady s` of CTA `c` is a `TmaUnits` object of the CTA's TMA lane**: one arrival
expecting 36864 bytes per use and sixteen gather4 loads of 2304 bytes. -/
theorem rawReady_obj (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (hO : TmaOne L X) (c : Nat) (s : Fin 2) :
    TmaUnits.Obj X (mbarLoc L c (.rawReady s)) (tmaThread L X c) 16 2304 :=
  tmaUnits_of_uses hX hR (initFirst hp hX hFw hR hI hB c (.rawReady s)) fun he hm => by
    rcases rawReady_use hR (V5.Frame.lt_of_get hX he) he hm with hk | ⟨hat, hu, hc, hk⟩ |
      ⟨-, -, hk⟩
    · exact .inl hk
    · have hy := tma_thread_eq hO he (notUb_of_kind (mbar_kind hX hR he hm)) hat hu
      rw [hc] at hy
      exact .inr (.inr ⟨hy, hk⟩)
    · exact .inr (.inl ⟨_, hk⟩)

/-- **`rawFree s` of CTA `c` is a unit object of the CTA's 128 dequant lanes**, polled with
offset 1. -/
theorem rawFree_obj (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (c : Nat) (s : Fin 2) :
    Unit.Obj X (mbarLoc L c (.rawFree s)) 128 (deqLane L c) 1 :=
  unit_of_uses hX hR (by decide) (deqLane_inj L c) le_rfl
    (initFirst hp hX hFw hR hI hB c (.rawFree s)) fun he hm => by
    rcases rawFree_use hR (V5.Frame.lt_of_get hX he) he hm with hk | ⟨-, -, -, hk⟩ | ⟨hw, hc, hk⟩
    · exact .inl hk
    · exact .inr (.inl ⟨_, hk, Nat.mod_mod _ _⟩)
    · obtain ⟨b, hb⟩ := deq_lane hp hw
      rw [hc] at hb
      exact .inr (.inr ⟨⟨b, hb⟩, hk⟩)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # What the raw ring's waits observe

Slot `s` of the raw ring of CTA `c` is a slot of a one-CTA ring of kinds (`MbarRing.KRing`,
library pattern `KindRing`): full barrier `rawReady s` (`rawReady_obj`, seventeen kinds: the TMA
lane's arrival and its sixteen loads of a use), empty barrier `rawFree s` (`rawFree_obj`, one
notification per dequant lane: its unit arrival), one producer (the TMA lane) and 128 consumers
(the dequant lanes). Then, from the acyclicity of the dependency order alone:

* `rawReady_observes`: a dequant lane's successful poll of `rawReady s` with `u` earlier ones
  observes the TMA lane's arrival of use `u` on it and its sixteen loads `16 u + a`;
* `rawFree_observes`: the TMA lane's successful poll of `rawFree s` with `u + 1` earlier ones
  observes every dequant lane's arrival of use `u` on it.

**Inputs** (`RawInputs`, trace counts of the lanes' own events; the machines run one block per
loop trip, block `t` on slot `t % 2`, its free wait before its loads and arrival, its ready wait
before its free arrival): the TMA lane's arrival and loads on `rawReady s` follow more successful
polls of `rawFree s` than their use (`tmaArr`, `tmaIss`), a dequant lane's arrival on `rawFree s`
more successful polls of `rawReady s` than its use (`deqArr`); and one TMA lane per CTA (`tmaOne`).

**Lag** (not here): the ring's blocked waits need, as `QueryTime`, the TMA lane's and the dequant
lanes' slot-waiter facts (a lane waiting at 2245 / 2677 has made its block's earlier arrivals) and
the fault-freedom of both objects (`TmaUnits.Gated` from `KRing.reachF`, `Unit.Gate` from
`KRing.reachE`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing PTX.AsyncCopy

noncomputable section

set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The inputs of the raw ring.** -/
structure RawInputs (L : Launch) (X : Execution) : Prop where
  /-- One TMA lane per CTA (lane A, `Iface/Sync.lean`). -/
  tmaOne : TmaOne L X
  /-- The TMA lane's arrival on `rawReady s` follows more successful polls of `rawFree s` than
  its earlier arrivals on `rawReady s` (lane A). -/
  tmaArr : ∀ {c i pc tx cnt : Nat} {s : Fin 2} {rel : Bool} {sc : MbarScope},
    X.get (tmaThread L X c, i) = some ⟨pc, .arrive (mbarLoc L c (.rawReady s)) tx cnt rel sc⟩ →
    arrivals (mbarLoc L c (.rawReady s)) ((X.tr (tmaThread L X c)).take i) <
      okPolls (mbarLoc L c (.rawFree s)) ((X.tr (tmaThread L X c)).take i)
  /-- The TMA lane's load on `rawReady s` follows more than a sixteenth of its earlier loads
  on `rawReady s` successful polls of `rawFree s` (lane A). -/
  tmaIss : ∀ {c i pc al : Nat} {s : Fin 2} {sp : TensorCopy.Spec},
    X.get (tmaThread L X c, i) = some ⟨pc, .tensorIssue al sp⟩ →
    sp.mbar = mbarLoc L c (.rawReady s) →
    ((X.tr (tmaThread L X c)).take i).countP (issuesTo (mbarLoc L c (.rawReady s))) <
      16 * okPolls (mbarLoc L c (.rawFree s)) ((X.tr (tmaThread L X c)).take i)
  /-- A dequant lane's arrival on `rawFree s` follows more successful polls of `rawReady s` than
  its earlier arrivals on `rawFree s` (lane D). -/
  deqArr : ∀ {c i pc : Nat} {s : Fin 2} {b : Fin 128} {sc : MbarScope},
    X.get (deqLane L c b, i) = some ⟨pc, .arrive (mbarLoc L c (.rawFree s)) 0 1 true sc⟩ →
    arrivals (mbarLoc L c (.rawFree s)) ((X.tr (deqLane L c b)).take i) <
      okPolls (mbarLoc L c (.rawReady s)) ((X.tr (deqLane L c b)).take i)

/-- A successful poll of `rawReady s` has the parity of its thread's earlier successful polls. -/
theorem rawReady_parity (hR : MbarRows P L X) (hX : Consistent L kernel Assumptions.all m X)
    {c g k pc p : Nat} {s : Fin 2} {acq : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .wait (mbarLoc L c (.rawReady s)) p true acq sc⟩) :
    p % 2 = (okPolls (mbarLoc L c (.rawReady s)) ((X.tr g).take k) + 0) % 2 := by
  rcases rawReady_use hR (V5.Frame.lt_of_get hX he) he rfl with ⟨n, hk⟩ |
    ⟨-, -, -, ⟨_, _, hk, -⟩ | hk⟩ | ⟨-, -, ⟨ok, hk⟩⟩
  · cases hk
  · cases hk
  · cases hk
  · simp only [Kind.wait.injEq] at hk
    obtain ⟨-, rfl, -⟩ := hk
    exact Nat.mod_mod _ _

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : RawInputs L X)
include hp hX hFw hR hI hB hN

/-- The TMA lane's item of use `t` on `rawReady s` follows `t + 1` successful polls of
`rawFree s`. -/
theorem rawSlot_polF {c : Nat} {s : Fin 2} {x : Fin 17 × Nat}
    (hx : x ∈ TmaUnits.S X (mbarLoc L c (.rawReady s)) (tmaThread L X c) 16 2304) :
    ∃ i, TmaUnits.op X (mbarLoc L c (.rawReady s)) (tmaThread L X c) 16 x.1 x.2 =
        (tmaThread L X c, i) ∧ i < (X.tr (tmaThread L X c)).length ∧
      x.2 + 1 ≤ okPolls (mbarLoc L c (.rawFree s)) ((X.tr (tmaThread L X c)).take i) := by
  have o := rawReady_obj hp hX hFw hR hI hB hN.tmaOne c s
  obtain ⟨-, h0, h1⟩ := o.source hx
  generalize hi : TmaUnits.op X (mbarLoc L c (.rawReady s)) (tmaThread L X c) 16 x.1 x.2 = w
    at h0 h1
  obtain ⟨y, i⟩ := w
  have hy : y = tmaThread L X c := (congrArg Prod.fst hi).symm
  subst hy
  refine ⟨i, rfl, ?_⟩
  by_cases hz : x.1.val = 0
  · obtain ⟨⟨pc, rel, sc, hget⟩, hcnt⟩ := h0 hz
    have := hN.tmaArr hget
    exact ⟨len_of_get hget, by simp only at hcnt; omega⟩
  · obtain ⟨⟨pc, al, sp, hget, hm⟩, hcnt⟩ := h1 hz
    have := hN.tmaIss hget hm
    exact ⟨len_of_get hget, by simp only at hcnt; omega⟩

/-- **Slot `s` of the raw ring of CTA `c`** as a ring of kinds. -/
@[expose]
def rawSlot (c : Nat) (s : Fin 2) : KRing L kernel X 1 128 17 :=
  have o := rawReady_obj hp hX hFw hR hI hB hN.tmaOne c s
  have N := rawFree_obj hp hX hFw hR hI hB c s
  { F := mbarLoc L c (.rawReady s)
    E := mbarLoc L c (.rawFree s)
    prod := fun _ => tmaThread L X c
    cons := deqLane L c
    ownF := fun _ => 0
    opF := TmaUnits.op X (mbarLoc L c (.rawReady s)) (tmaThread L X c) 16
    itF := TmaUnits.it X (mbarLoc L c (.rawReady s)) (tmaThread L X c) 16
    cm := Unit.it X (mbarLoc L c (.rawFree s)) (deqLane L c)
    note := Unit.itRef X (mbarLoc L c (.rawFree s)) (deqLane L c)
    SF := TmaUnits.S X (mbarLoc L c (.rawReady s)) (tmaThread L X c) 16 2304
    SE := Unit.S X (mbarLoc L c (.rawFree s)) (deqLane L c)
    cover := fun _ => ⟨0, Subsingleton.elim _ _⟩
    cF := o.counted
    cE := N.counted
    spins := fun _ _ _ _ _ _ he => poll_canonical hX he
    parF := fun _ _ _ _ _ _ he => rawReady_parity hR hX he
    parE := fun _ _ _ _ _ _ he => N.parity he
    fullF := fun _ _ hj => o.card_phase hX (by decide) (by decide) (δ := 0) (Nat.zero_le _)
      (MbarRing.Poll.alternates hX (o.counted.pclean hX) fun _ _ _ _ _ he =>
        rawReady_parity hR hX he) (Nat.zero_le _) hj
    fullE := fun _ _ hn hj => N.card_phase hX hn hj
    polF := fun _ hx => rawSlot_polF hp hX hFw hR hI hB hN hx
    polE := fun _ hy => N.pol (fun h => hN.deqArr h) hy
    issueF := fun _ hx => o.issue hX hx
    issueE := fun _ _ => .refl }

/-- **The raw wait observes the block.** A successful poll of `rawReady s` of CTA `c` with `u`
earlier ones is a dequant lane's, and it observes the TMA lane's arrival of use `u` on it,
expecting 36864 bytes, and its sixteen loads `16 u + a` of 2304 bytes. -/
theorem rawReady_observes {c : Nat} {s : Fin 2} {h j pc p : Nat} {acq : Bool} {sc : MbarScope}
    (he : X.get (h, j) = some ⟨pc, .wait (mbarLoc L c (.rawReady s)) p true acq sc⟩) :
    (∃ b, h = deqLane L c b) ∧
      (∃ i pc' rel sc', X.get (tmaThread L X c, i) =
          some ⟨pc', .arrive (mbarLoc L c (.rawReady s)) 36864 1 rel sc'⟩ ∧
        arrivals (mbarLoc L c (.rawReady s)) ((X.tr (tmaThread L X c)).take i) =
          okPolls (mbarLoc L c (.rawReady s)) ((X.tr h).take j) ∧
        WaitObserves X (.thread (tmaThread L X c, i)) (h, j) (mbarLoc L c (.rawReady s)) acq sc) ∧
      ∀ a : Fin 16, ∃ i pc' al sp, X.get (tmaThread L X c, i) = some ⟨pc', .tensorIssue al sp⟩ ∧
        sp.mbar = mbarLoc L c (.rawReady s) ∧ TensorTransfer.bytes sp.descriptor = 2304 ∧
        ((X.tr (tmaThread L X c)).take i).countP (issuesTo (mbarLoc L c (.rawReady s))) =
          16 * okPolls (mbarLoc L c (.rawReady s)) ((X.tr h).take j) + a.val ∧
        WaitObserves X (.async (tmaThread L X c, i) (.notify .load)) (h, j)
          (mbarLoc L c (.rawReady s)) acq sc := by
  have hb : ∃ b, h = deqLane L c b := by
    rcases rawReady_use hR (V5.Frame.lt_of_get hX he) he rfl with ⟨n, hk⟩ |
      ⟨-, -, -, ⟨_, _, hk, -⟩ | hk⟩ | ⟨hw, hc, -⟩
    · cases hk
    · cases hk
    · cases hk
    · obtain ⟨b, hb⟩ := deq_lane hp hw
      exact ⟨b, hc ▸ hb⟩
  obtain ⟨b, rfl⟩ := hb
  have o := rawReady_obj hp hX hFw hR hI hB hN.tmaOne c s
  have hu := PairTmaRing.okPolls_lt_of_get he
  have obs : ∀ k : Fin 17, (k, okPolls (mbarLoc L c (.rawReady s)) ((X.tr (deqLane L c b)).take j))
      ∈ TmaUnits.S X (mbarLoc L c (.rawReady s)) (tmaThread L X c) 16 2304 ∧
      MBarrier.UpdateBeforeWait (X.objects (mbarLoc L c (.rawReady s)))
        (TmaUnits.it X (mbarLoc L c (.rawReady s)) (tmaThread L X c) 16 k
          (okPolls (mbarLoc L c (.rawReady s)) ((X.tr (deqLane L c b)).take j)))
        (.thread (deqLane L c b, j)) := fun k => by
    obtain ⟨hS, hub⟩ := (rawSlot hp hX hFw hR hI hB hN c s).full_observes hX (b := b) hu k
    have hub' : MBarrier.UpdateBeforeWait (X.objects (mbarLoc L c (.rawReady s)))
        (TmaUnits.it X (mbarLoc L c (.rawReady s)) (tmaThread L X c) 16 k
          (okPolls (mbarLoc L c (.rawReady s)) ((X.tr (deqLane L c b)).take j)))
        (.thread (deqLane L c b, MbarRing.Poll.nth X (mbarLoc L c (.rawReady s)) (deqLane L c b)
          (okPolls (mbarLoc L c (.rawReady s)) ((X.tr (deqLane L c b)).take j)))) := hub
    rw [MbarRing.Poll.nth_eq he] at hub'
    exact ⟨hS, hub'⟩
  refine ⟨⟨b, rfl⟩, ?_, fun a => ?_⟩
  · obtain ⟨hS, hub⟩ := obs 0
    obtain ⟨-, h0, -⟩ := o.source hS
    obtain ⟨⟨pc', rel, sc', hget⟩, hcnt⟩ := h0 rfl
    refine ⟨(TmaUnits.op X (mbarLoc L c (.rawReady s)) (tmaThread L X c) 16 0
      (okPolls (mbarLoc L c (.rawReady s)) ((X.tr (deqLane L c b)).take j))).2, pc', rel, sc',
      hget, hcnt, ⟨pc, p, he⟩, ?_⟩
    simp only [TmaUnits.it, Fin.val_zero, ↓reduceIte] at hub
    exact hub
  · obtain ⟨hS, hub⟩ := obs a.succ
    obtain ⟨-, -, h1⟩ := o.source hS
    obtain ⟨⟨pc', al, sp, hget, hm⟩, hcnt⟩ := h1 (by simp)
    have hby : TensorTransfer.bytes sp.descriptor = 2304 := by
      rcases rawReady_use hR (V5.Frame.lt_of_get hX hget) hget hm with ⟨n, hk⟩ |
        ⟨-, -, -, ⟨_, _, hk, -, hb⟩ | hk⟩ | ⟨-, -, ⟨ok, hk⟩⟩
      · cases hk
      · simp only [Kind.tensorIssue.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        exact hb
      · cases hk
      · cases hk
    refine ⟨(TmaUnits.op X (mbarLoc L c (.rawReady s)) (tmaThread L X c) 16 a.succ
      (okPolls (mbarLoc L c (.rawReady s)) ((X.tr (deqLane L c b)).take j))).2, pc', al, sp,
      hget, hm, hby, hcnt.trans (by simp), ⟨pc, p, he⟩, ?_⟩
    simp only [TmaUnits.it, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte] at hub
    exact hub

/-- **The free wait observes the block's release.** A successful poll of `rawFree s` of CTA `c`
with `u + 1` earlier ones is the TMA lane's, and it observes every dequant lane's arrival of use
`u` on it. -/
theorem rawFree_observes {c : Nat} {s : Fin 2} {h j pc p u : Nat} {acq : Bool} {sc : MbarScope}
    (he : X.get (h, j) = some ⟨pc, .wait (mbarLoc L c (.rawFree s)) p true acq sc⟩)
    (hj : okPolls (mbarLoc L c (.rawFree s)) ((X.tr h).take j) = u + 1) :
    h = tmaThread L X c ∧ ∀ b : Fin 128, ∃ i pc' sc', X.get (deqLane L c b, i) =
        some ⟨pc', .arrive (mbarLoc L c (.rawFree s)) 0 1 true sc'⟩ ∧
      arrivals (mbarLoc L c (.rawFree s)) ((X.tr (deqLane L c b)).take i) = u ∧
      WaitObserves X (.thread (deqLane L c b, i)) (h, j) (mbarLoc L c (.rawFree s)) acq sc := by
  have hh : h = tmaThread L X c := by
    rcases rawFree_use hR (V5.Frame.lt_of_get hX he) he rfl with ⟨n, hk⟩ |
      ⟨hw, hu, hc, -⟩ | ⟨-, -, hk⟩
    · cases hk
    · have := tma_thread_eq hN.tmaOne he (notUb_of_kind (mbar_kind hX hR he rfl)) hw hu
      rwa [hc] at this
    · cases hk
  subst hh
  have N := rawFree_obj hp hX hFw hR hI hB c s
  have hu := PairTmaRing.okPolls_lt_of_get he
  rw [hj] at hu
  refine ⟨rfl, fun b => ?_⟩
  obtain ⟨hS, hub⟩ := (rawSlot hp hX hFw hR hI hB hN c s).empty_observes hX (a := 0) hu b
  have hub' : MBarrier.UpdateBeforeWait (X.objects (mbarLoc L c (.rawFree s)))
      (.thread (Unit.it X (mbarLoc L c (.rawFree s)) (deqLane L c) b u))
      (.thread (tmaThread L X c, MbarRing.Poll.nth X (mbarLoc L c (.rawFree s)) (tmaThread L X c)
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

/-! # The raw ring's handoff

Slot `s` of the raw ring of CTA `c`: the TMA lane (`RawTma`) issues the gathers of a use and
polls `rawFree s`; the dequant lanes (`RawDeq`) poll `rawReady s` and arrive on `rawFree s`. The
empty barrier is a unit handoff (offset 1) from the dequant lanes' arrivals to the TMA lane's
polls (`rawFree_handoff`, from `rawFree_observes`); the full barrier's completion is observed
directly (`rawReady_observes`, `Protocol/Shared/Raw.lean`). Both lanes are threads of CTA `c`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The TMA lane of CTA `c` among the launch's threads. -/
@[expose]
def RawTma (L : Launch) (X : Execution) (c g : Nat) : Prop := g < L.threads ∧ g = tmaThread L X c

/-- The dequant lanes of CTA `c` among the launch's threads. -/
@[expose]
def RawDeq (L : Launch) (c h : Nat) : Prop := h < L.threads ∧ ∃ y, h = deqLane L c y

/-- The TMA lane is a thread of its CTA. -/
theorem rawTma_cta (hp : Pre P L m) {c g : Nat} (h : RawTma L X c g) : g / L.block = c := by
  obtain ⟨-, rfl⟩ := h
  have := tmaThread_mod (X := X) hp c
  rw [hp.block]
  omega

/-- A dequant lane is a thread of its CTA. -/
theorem rawDeq_cta (hp : Pre P L m) {c h : Nat} (hh : RawDeq L c h) : h / L.block = c := by
  obtain ⟨-, y, rfl⟩ := hh
  have := y.isLt
  simp only [deqLane, hp.block]
  omega

/-- The CTA of a TMA lane has a dequant lane. -/
theorem rawTma_deq (hp : Pre P L m) {c g : Nat} (h : RawTma L X c g) :
    ∃ h', RawDeq L c h' := by
  have hc := rawTma_cta hp h
  obtain ⟨hg, -⟩ := h
  refine ⟨deqLane L c 0, ?_, 0, rfl⟩
  simp only [Launch.threads, hp.block, deqLane] at hg ⊢
  rw [hp.block] at hc
  omega

/-- A TMA lane and a dequant lane of one CTA are threads of one CTA. -/
theorem rawTma_sameCta (hp : Pre P L m) {c g h : Nat} (hg : RawTma L X c g) (hh : RawDeq L c h) :
    SameCta L g h := ⟨hg.1, hh.1, (rawTma_cta hp hg).trans (rawDeq_cta hp hh).symm⟩

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : RawInputs L X)
include hp hX hFw hR hI hB hN

/-- **The empty handoff of the raw ring**: the TMA lane's successful poll of `rawFree s` with
`q + 1` earlier ones synchronizes with every dequant lane's arrival of use `q`. -/
theorem rawFree_handoff (c : Nat) (s : Fin 2) :
    UnitHandoff L X (mbarLoc L c (.rawFree s)) (RawDeq L c) (RawTma L X c) 1 :=
  handoff_of_observes hX hR (fun _ _ hg hh => by
    obtain ⟨h1, h2, h3⟩ := rawTma_sameCta hp hh hg
    exact ⟨h2, h1, h3.symm⟩) fun _ he hq g hg => by
    obtain ⟨-, b, rfl⟩ := hg
    obtain ⟨-, hall⟩ := rawFree_observes hp hX hFw hR hI hB hN he hq
    exact hall b

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The raw ring's ready side: progress row (`raw_ready`, wait at 2677)

A dequant lane waits at pc 2677 on `rawReady j` of its CTA with the parity of its successful polls
(offset 0). Block `r` of slot `j = r % 2` is filled by the TMA lane's arrival at `rrArr r` and its
sixteen loads before it, and awaited by the dequant lanes at `rrWait r` (`rr_lt`).

At a blocked poll the final phase is the waiter's successful polls `u`, and the TMA thread has made
no more than `u` arrivals or fewer than `16 (u + 1)` loads (`TmaUnits.Obj.reach_short`, reuse
paths `readyReach` from the ring, `KRing.reachF`). The blocker is the CTA's TMA producer `y`, the
lane the election chooses (hypothesis `hProd`, the statement of `tma_producer`): it is the TMA
thread, or it has made no event on the object (`rawReady_other`), so it is short of use `u` too.
Then `y` lags behind the waiter (`rawReady_lags`): before its election it has not exited and is no
later than `electSlot`; after its won election it is no later than the arrival slot of its next
arrival (`tma_rrEarly`) or its next load (`tma_riEarly`), `rrArr (2 u + j) < rrWait (2 u + j)`,
and it has not exited (`tma_rrExit`, `tma_riExit`). The schedule is the T note's item 5
(`τ u = rrArr (2 u + j) + 1`, `δ = 0`), used here through `blk_of_lagsN` with both counts. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The TMA producer of CTA `c`** (the statement of `tma_producer`): a lane of warp 5 of the CTA
that every lane with a `TmaOn` event is, before its election (no exit, time at most `electSlot`)
or with its won election. -/
@[expose]
def TmaProducer (P : Params) (L : Launch) (X : Execution) (c y : Nat) : Prop :=
  y / L.block = c ∧ y < L.threads ∧ MbarRow.warp L y = 5 ∧
    (∀ g k e, g / L.block = c → X.get (g, k) = some e → (∀ f, e.kind ≠ .ub f) →
      TmaOn L g e.pc → g = y) ∧
    (((∀ k pc, X.get (y, k) ≠ some ⟨pc, .exit⟩) ∧
        V5.Progress.threadTime (timed P L) X y ≤ electSlot) ∨
      ∃ k inst, X.get (y, k) = some ⟨2165, .elect (2 ^ 32 - 1) inst (PTX.laneOf L y)⟩)

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **The producer lags behind the waiter**: a TMA producer of CTA `c` with no more than `u`
arrivals on `rawReady j` or fewer than `16 (u + 1)` loads to it, `u` below the CTA's uses of the
slot, has not exited and is earlier than the slot of the waited block's wait. -/
theorem rawReady_lags (hub : ¬ HasUb X) {c y u : Nat} {j : Fin 2} (hy : TmaProducer P L X c y)
    (hu : u < ringUses 2 j.val (blocksOf P L c))
    (hsh : arrivals (mbarLoc L c (.rawReady j)) (X.tr y) ≤ u ∨
      (X.tr y).countP (issuesTo (mbarLoc L c (.rawReady j))) < 16 * (u + 1)) :
    (∀ k pc, X.get (y, k) ≠ some ⟨pc, .exit⟩) ∧
      V5.Progress.threadTime (timed P L) X y < rrWait (2 * u + j.val) := by
  obtain ⟨hyc, -, -, -, hst⟩ := hy
  have hrr : ∀ a, a ≤ u → rrArr (2 * a + j.val) < rrWait (2 * u + j.val) := fun a ha => by
    simp only [rrArr, rrWait, frame, stride, loopBase, tmaOff, tmaRa, deqOff, deqWraw]
    omega
  rcases hst with ⟨hnx, ht⟩ | ⟨k, inst, hj⟩
  · exact ⟨hnx, lt_of_le_of_lt ht (elect_lt _ _)⟩
  rcases hsh with ha | hi
  · refine ⟨fun k pc hx => ?_, ?_⟩
    · have := tma_rrExit hp hX hFw hj (s := j) hyc hx
      omega
    · exact lt_of_le_of_lt (tma_rrEarly hp hX hFw hj hub hyc (by omega)) (hrr _ ha)
  · have h16 : 16 * (u + 1) ≤ 16 * ringUses 2 j.val (blocksOf P L c) := by omega
    refine ⟨fun k pc hx => ?_, ?_⟩
    · have := tma_riExit hp hX hFw hj (s := j) hyc hx
      omega
    · exact lt_of_le_of_lt (tma_riEarly hp hX hFw hj hub hyc (by omega))
        (hrr _ (by omega))

variable (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : RawInputs L X)
include hR hI hB hN

/-- **The reuse paths of `rawReady s`** as dequant lane `b` polls it (`KRing.reachF`). -/
theorem readyReach (c : Nat) (s : Fin 2) (b : Fin 128) :
    TmaUnits.Reach L kernel Assumptions.all X (mbarLoc L c (.rawReady s)) (tmaThread L X c) 16
      2304 (deqLane L c b) :=
  fun _ hx _ hj => (rawSlot hp hX hFw hR hI hB hN c s).reachF hX hx b hj

omit hp hFw hI hB in
/-- A lane with an arrival or a load on `rawReady s` of CTA `c` is the CTA's TMA thread. -/
theorem rawReady_lane {c y k : Nat} {s : Fin 2} {e : Event} (hy : y < L.threads)
    (he : X.get (y, k) = some e) (hm : MbarRow.Names e (mbarLoc L c (.rawReady s)))
    (hw : ∀ p ok acq sc, e.kind ≠ .wait (mbarLoc L c (.rawReady s)) p ok acq sc)
    (hi : ∀ n, e.kind ≠ .mbInit (mbarLoc L c (.rawReady s)) n) : y = tmaThread L X c := by
  rcases rawReady_use hR hy he hm with ⟨n, hk⟩ | ⟨hT, hU, hc, -⟩ | ⟨-, -, ok, hk⟩
  · exact absurd hk (hi n)
  · have := tma_thread_eq hN.tmaOne he (notUb_of_kind (mbar_kind hX hR he hm)) hT hU
    rwa [hc] at this
  · exact absurd hk (hw _ _ _ _)

omit hp hFw hI hB in
/-- **A lane other than the TMA thread has made no event on `rawReady s`.** -/
theorem rawReady_other {c y : Nat} {s : Fin 2} (hy : y < L.threads) (hne : y ≠ tmaThread L X c) :
    arrivals (mbarLoc L c (.rawReady s)) (X.tr y) = 0 ∧
      (X.tr y).countP (issuesTo (mbarLoc L c (.rawReady s))) = 0 := by
  constructor
  · refine List.countP_eq_zero.mpr fun e hmem hpe => hne ?_
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp [arrivesOn, sourceArrive] at hpe
    subst hpe
    exact rawReady_lane hX hR hN hy hk rfl (by simp) (by simp)
  · refine List.countP_eq_zero.mpr fun e hmem hpe => hne ?_
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp [issuesTo] at hpe
    exact rawReady_lane hX hR hN hy hk hpe (by simp) (by simp)

/-- **A dequant lane's wait on `rawReady s` is blocked** by the lagging TMA producer of its CTA
(`hProd`, the statement of `tma_producer`) or an open tensor load, when the object's records do
not fault and the lane is past barrier 0. -/
theorem rawReady_blk (hub : ¬ HasUb X)
    (hProd : ∀ c, c * L.block < L.threads → ∃ y, TmaProducer P L X c y)
    {g q : Nat} {s : Fin 2} {sc : MbarScope} (hb0 : 0 < (X.tr g).countP isBar0)
    (hff : ∀ r ∈ X.objects (MbarRow.loc L g (.rawReady s)), r.fault = none)
    (hq : q = okPolls (MbarRow.loc L g (.rawReady s)) (X.tr g) % 2)
    (hrel : Step.Released L X g)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨2677, .wait (MbarRow.loc L g (.rawReady s)) q false true sc⟩) :
    VProgress.WaitBlk (timed P L) X g (MbarRow.loc L g (.rawReady s)) q := by
  simp only [MbarRow.loc] at hff hq hn ⊢
  obtain ⟨⟨-, hw8, hw12⟩, hlt, hwt⟩ := deq_rrWait hp hX hFw hn
  have hg := hn.lt
  obtain ⟨b, hb⟩ := deq_lane hp (pc := 2677) ⟨hw8, hw12, by decide, by decide⟩
  have O := rawReady_obj hp hX hFw hR hI hB hN.tmaOne (g / L.block) s
  have hb0' : 0 < ((X.tr g).take (X.tr g).length).countP isBar0 := by
    rw [List.take_length]
    exact hb0
  obtain ⟨st, hst⟩ := Unit.final_of_init hX O.init O.noInval
    (objects_ne hp hX hFw hI hg (.inr ⟨rfl, hrel⟩) hb0' (.rawReady s))
  refine ⟨st, hst, fun hpar => ?_⟩
  by_cases htens : Descent.Obl L X .tensor
  · exact .inl ⟨.tensor, .inr (.inr (.inl rfl)), htens⟩
  rw [hq, Nat.mod_mod] at hpar
  have hpar' : st.phase % 2 = okPolls (mbarLoc L (g / L.block) (.rawReady s))
      (X.tr (deqLane L (g / L.block) b)) % 2 := by
    rw [← hb]
    exact hpar
  obtain ⟨hph, hsh⟩ := O.reach_short hX (by decide)
    (readyReach hp hX hFw hR hI hB hN (g / L.block) s b)
    ((rawSlot hp hX hFw hR hI hB hN (g / L.block) s).altF hX b) hff htens hst hpar'
  rw [← hb] at hph
  have hcb : g / L.block * L.block < L.threads := by
    have := Nat.div_mul_le_self g L.block
    omega
  obtain ⟨y, hy⟩ := hProd (g / L.block) hcb
  obtain ⟨hyc, hyt, -⟩ := id hy
  have hsy : arrivals (mbarLoc L (g / L.block) (.rawReady s)) (X.tr y) ≤ st.phase ∨
      (X.tr y).countP (issuesTo (mbarLoc L (g / L.block) (.rawReady s))) <
        16 * (st.phase + 1) := by
    by_cases he : y = tmaThread L X (g / L.block)
    · rw [he]
      exact hsh
    · exact .inl (by rw [(rawReady_other hX hR hN hyt he).1]; exact Nat.zero_le _)
  rw [hph] at hsy
  obtain ⟨hnx, hyl⟩ := rawReady_lags hp hX hFw hub hy hlt hsy
  have hne : X.tr g ≠ [] := by
    intro h
    rw [h] at hb0
    simp at hb0
  exact VProgress.blk_of_lagsN hX hub hg hne hyt (by rw [hyc]) fun _ => ⟨hnx, by omega⟩

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end

section

section

public section

/-! # Lanes of a warp at one barrier ordinal agree on the barrier

From the named-barrier rows (`bar_use`) and the ordinal inputs (`BarInputs`): two lanes of one
warp at their `k`-th barrier event name one barrier with one thread count (`bar_same`), and no
barrier event is a `bar.arrive` (`bar_sync`); only the startup's `bar.sync 0` names barrier 0,
without a count (`bar0_count`, the field `count` of `Bar0Rows`); a barrier's events all pass its
count (`bar_cnt`).

* A barrier event is of one of three classes (`bar_cls`): the startup's `bar.sync 0` (pc 97),
  warpgroup 0's (`Wg0Use`, warps 0–3), or `everyone_sync` (barrier 12, all 384 threads, recorded
  without a count: `BarRow.recCnt`) of a role of warps 4–11.
* The startup's barrier is its thread's first (`BarInputs.first`) and every other barrier event
  has one before it (`BarInputs.later`), so a startup barrier and another one are at different
  ordinals; warpgroup 0's lanes of one warp at one ordinal are at one pc (`BarInputs.wg0`); a warp
  is of warpgroup 0 or of warps 4–11, never both.

**Inputs** (`BarInputs`, trace counts of each lane's own barrier events): `first`, `later` (lane
A, from the startup's view: the `bar.sync 0` at 97 is the thread's first barrier event, and every
role starts after it); `wg0` (lane W1: warpgroup 0's control flow is warp-uniform, so the lanes of
a warp reach their `k`-th barrier at one site). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The barrier ordinal inputs** (owners per field). -/
structure BarInputs (L : Launch) (X : Execution) : Prop where
  /-- (lane A) The startup's barrier event is its thread's first. -/
  first : ∀ {g k : Nat} {e : Event}, g < L.threads → X.get (g, k) = some e → StartupAt e.pc →
    Execution.isBar e = true → ((X.tr g).take k).countP Execution.isBar = 0
  /-- (lane A) Every other barrier event follows a barrier event of its thread. -/
  later : ∀ {g k : Nat} {e : Event}, g < L.threads → X.get (g, k) = some e → 103 ≤ e.pc →
    Execution.isBar e = true → 0 < ((X.tr g).take k).countP Execution.isBar
  /-- (lane W1) Lanes of one warp of warpgroup 0 at one barrier ordinal are at one pc. -/
  wg0 : ∀ {g h i j : Nat} {e e' : Event}, SameWarp L g h → X.get (g, i) = some e →
    X.get (h, j) = some e' → Wg0At L g e.pc → Wg0At L h e'.pc → Execution.isBar e = true →
    Execution.isBar e' = true →
    ((X.tr g).take i).countP Execution.isBar = ((X.tr h).take j).countP Execution.isBar →
    e.pc = e'.pc

/-- The three classes of a barrier event. -/
@[expose]
def BarCls (L : Launch) (g : Nat) (e : Event) : Prop :=
  (StartupAt e.pc ∧ BarRow.Cta e) ∨ (Wg0At L g e.pc ∧ BarRow.Wg0Use L g e) ∨
    (4 ≤ warp L g ∧ 103 ≤ e.pc ∧ e.kind = .bar 12 none .sync)

/-- **A barrier event is of one of three classes.** -/
theorem bar_cls {g : Nat} {e : Event} (hu : BarUse L g e) : BarCls L g e := by
  rcases hu with ⟨hw, -, h⟩ | ⟨hw, h⟩ | ⟨⟨hw, -⟩, ⟨hpc, h⟩⟩ | ⟨⟨hw, -⟩, ⟨hpc, h⟩⟩ |
    ⟨⟨hw, -⟩, ⟨hpc, h⟩⟩ | ⟨⟨hw, -⟩, ⟨hpc, h⟩⟩ | ⟨⟨hw, -⟩, ⟨hpc, h⟩⟩
  · exact .inl ⟨hw, h⟩
  · exact .inr (.inl ⟨hw, h⟩)
  all_goals exact .inr (.inr ⟨by omega, by omega, h⟩)

/-- Lanes of one warp have one warp index. -/
theorem warp_eq (hp : Pre P L m) {g h : Nat} (hw : SameWarp L g h) : warp L g = warp L h := by
  obtain ⟨-, hs⟩ := hw
  simp only [warp, tidOf_x_eq hp, ← hp.block]
  exact hs

/-- **No barrier event is a `bar.arrive`.** -/
theorem bar_sync (hR : BarRows P L X) {g k id pc : Nat} {cnt : Option Nat} {md : BarMode}
    (hg : g < L.threads) (he : X.get (g, k) = some ⟨pc, .bar id cnt md⟩) : md = .sync := by
  rcases bar_cls (bar_use hR hg he rfl) with ⟨-, h⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, -, h⟩
  all_goals simp only [BarRow.Cta, BarRow.Sync, Kind.bar.injEq] at h
  all_goals exact h.2.2

/-- **Barrier 0 is passed without a thread count** (`Bar0Rows.count`, from the rows): only the
startup's `bar.sync 0` names barrier 0. -/
theorem bar0_count (hR : BarRows P L X) {e : EvId} {pc : Nat} {cnt : Option Nat}
    (ha : X.IsBarArrival e 0 cnt pc) (hg : e.1 < L.threads) : cnt = none := by
  obtain ⟨md, he⟩ := ha
  rcases bar_cls (bar_use hR hg he rfl) with ⟨-, h⟩ | ⟨-, h | h | ⟨-, h⟩⟩ | ⟨-, -, h⟩
  · simp only [BarRow.Cta, Kind.bar.injEq] at h
    exact h.2.1
  · obtain ⟨-, h⟩ := h
    simp only [BarRow.Sync, Kind.bar.injEq] at h
    omega
  · obtain ⟨-, h⟩ := h
    simp only [BarRow.Sync, Kind.bar.injEq] at h
    omega
  all_goals simp only [Kind.bar.injEq] at h
  all_goals omega

/-- The thread count of barrier `id`: none for barrier 0, 128 for `wg0_sync` (9), 64 for the
warp-pair barriers (10, 11), none for `everyone_sync` (12: all 384 threads, `BarRow.recCnt`). -/
@[expose]
def barCnt : Nat → Option Nat
  | 0 => none
  | 9 => some 128
  | 10 | 11 => some 64
  | _ => none

/-- **A barrier event's count is its barrier's** (`barCnt`). -/
theorem bar_cnt (hR : BarRows P L X) {g k id pc : Nat} {cnt : Option Nat} {md : BarMode}
    (hg : g < L.threads) (he : X.get (g, k) = some ⟨pc, .bar id cnt md⟩) : cnt = barCnt id := by
  rcases bar_cls (bar_use hR hg he rfl) with ⟨-, h⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩⟩ |
    ⟨-, -, h⟩
  all_goals simp only [BarRow.Cta, BarRow.Sync, Kind.bar.injEq] at h
  all_goals obtain ⟨rfl, rfl, -⟩ := h
  all_goals try rfl
  rcases Nat.mod_two_eq_zero_or_one (warp L g) with h2 | h2 <;> rw [h2] <;> rfl

/-- **Lanes of one warp at one barrier ordinal agree on the barrier and the count.** -/
theorem bar_same (hp : Pre P L m) (hR : BarRows P L X) (hO : BarInputs L X) {g h i j : Nat}
    {e e' : Event} (hw : SameWarp L g h) (hi : X.get (g, i) = some e)
    (hj : X.get (h, j) = some e') (hb : Execution.isBar e = true)
    (hb' : Execution.isBar e' = true)
    (hk : ((X.tr g).take i).countP Execution.isBar = ((X.tr h).take j).countP Execution.isBar) :
    e.kind = e'.kind := by
  obtain ⟨⟨hg, hh, -⟩, -⟩ := id hw
  have hwe := warp_eq hp hw
  rcases bar_cls (bar_use hR hg hi hb) with ⟨hs, hc⟩ | ⟨hs, hc⟩ | ⟨hs, hpc, hc⟩ <;>
    rcases bar_cls (bar_use hR hh hj hb') with ⟨hs', hc'⟩ | ⟨hs', hc'⟩ | ⟨hs', hpc', hc'⟩
  · exact hc.trans hc'.symm
  · have := hO.first hg hi hs hb
    have := hO.later hh hj hs'.2.1 hb'
    omega
  · have := hO.first hg hi hs hb
    have := hO.later hh hj hpc' hb'
    omega
  · have := hO.later hg hi hs.2.1 hb
    have := hO.first hh hj hs' hb'
    omega
  · have hpc := hO.wg0 hw hi hj hs hs' hb hb' hk
    simp only [BarRow.Wg0Use, BarRow.Everyone, BarRow.Sync, BarRow.wg0NineSites,
      List.mem_cons, List.not_mem_nil, or_false] at hc hc'
    rw [← hwe] at hc'
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hc' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
      first | omega | rw [h2, h2']
  · have := hs.1; omega
  · have := hO.later hg hi hpc hb
    have := hO.first hh hj hs' hb'
    omega
  · have := hs'.1; omega
  · exact hc.trans hc'.symm

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The barrier class of the `.aligned` rule

* `bar_pc`: two lanes of a warp at their `k`-th barrier event, one of them aligned, are at one pc.
  The aligned barriers are the startup's `bar.sync 0` (pc 97) and warpgroup 0's `bar.sync`; the
  `everyone_sync` sites are `barrier.sync` (not aligned, `unaligned_pcs`), so two of them never
  compare. The barrier ordinals (`BarInputs`) separate the startup's barrier from the others and
  put the lanes of warpgroup 0 at one pc.
* `bar_unexited`: the aligned barrier without a thread count is the startup's `bar.sync 0` only
  (`everyone_sync` is unaligned, the others carry a count), the first barrier event of its
  thread, and every thread's `exit` follows a barrier-0 event (`bar0_exit`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The `everyone_sync` sites are `barrier.sync`, not aligned. -/
theorem unaligned_pcs : ([1835, 2160, 2330, 2585, 2604, 3610].all fun pc =>
    !kernel.alignedAt pc) = true := by
  decide +kernel

/-- The startup's `bar.sync 0` is aligned. -/
theorem aligned_97 : kernel.alignedAt 97 = true := by
  decide +kernel

/-- **A barrier event is the startup's (pc 97), warpgroup 0's, or an unaligned
`everyone_sync` of a warp of warps 4–11.** -/
theorem bar_pcCls {g : Nat} {e : Event} (hu : BarUse L g e) :
    (e.pc = 97 ∧ StartupAt e.pc ∧ BarRow.Cta e) ∨
    (Wg0At L g e.pc ∧ BarRow.Wg0Use L g e) ∨
    (4 ≤ warp L g ∧ 103 ≤ e.pc ∧ kernel.alignedAt e.pc = false ∧ e.kind = .bar 12 none .sync) := by
  have hun := List.all_eq_true.mp unaligned_pcs
  rcases hu with ⟨hw, hpc, h⟩ | ⟨hw, h⟩ | ⟨⟨hw, -⟩, ⟨hpc, h⟩⟩ | ⟨⟨hw, -⟩, ⟨hpc, h⟩⟩ |
    ⟨⟨hw, -⟩, ⟨hpc, h⟩⟩ | ⟨⟨hw, -⟩, ⟨hpc, h⟩⟩ | ⟨⟨hw, -⟩, ⟨hpc, h⟩⟩
  · exact .inl ⟨hpc, hw, h⟩
  · exact .inr (.inl ⟨hw, h⟩)
  all_goals refine .inr (.inr ⟨by omega, by omega, ?_, h⟩)
  all_goals have := hun e.pc (by rw [hpc]; simp)
  all_goals simpa using this

/-- **Two lanes of a warp at one barrier ordinal, one of them aligned, are at one pc.** -/
theorem bar_pc (hp : Pre P L m) (hR : BarRows P L X) (hO : BarInputs L X) {g h i j : Nat}
    {e e' : Event} (hw : SameWarp L g h) (hi : X.get (g, i) = some e)
    (hj : X.get (h, j) = some e') (hb : Execution.isBar e = true)
    (hb' : Execution.isBar e' = true)
    (hk : ((X.tr g).take i).countP Execution.isBar = ((X.tr h).take j).countP Execution.isBar)
    (ha : (kernel.alignedAt e.pc || kernel.alignedAt e'.pc) = true) : e.pc = e'.pc := by
  obtain ⟨⟨hg, hh, -⟩, -⟩ := id hw
  have hwe := warp_eq hp hw
  rcases bar_pcCls (bar_use hR hg hi hb) with ⟨hp1, hs, -⟩ | ⟨hs, -⟩ | ⟨hw1, hpc, hu, -⟩ <;>
    rcases bar_pcCls (bar_use hR hh hj hb') with ⟨hp2, hs', -⟩ | ⟨hs', -⟩ | ⟨hw2, hpc', hu', -⟩
  · omega
  · have := hO.first hg hi hs hb
    have := hO.later hh hj hs'.2.1 hb'
    omega
  · have := hO.first hg hi hs hb
    have := hO.later hh hj hpc' hb'
    omega
  · have := hO.later hg hi hs.2.1 hb
    have := hO.first hh hj hs' hb'
    omega
  · exact hO.wg0 hw hi hj hs hs' hb hb' hk
  · have := hs.1; omega
  · have := hO.later hg hi hpc hb
    have := hO.first hh hj hs' hb'
    omega
  · have := hs'.1; omega
  · simp [hu, hu'] at ha

/-- **No participant exits before an aligned barrier without a thread count**: that barrier is
the startup's `bar.sync 0`, its thread's first barrier event, and every `exit` follows one. -/
theorem bar_unexited (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : BarRows P L X) (hO : BarInputs L X) {e f : EvId} {ev : Event}
    (hs : SameCta L e.1 f.1) (he : X.get e = some ev) (hm : kernel.isAlignedCtaBar ev = true)
    (hx : X.ExitedShort kernel.isAlignedCtaBar f
      (((X.tr e.1).take e.2).countP kernel.isAlignedCtaBar)) : False := by
  obtain ⟨hg, hf, -⟩ := hs
  obtain ⟨⟨pcx, hxe⟩, hcnt⟩ := hx
  have hal := isAlignedCtaBar_kind hm
  obtain ⟨pc, kd⟩ := ev
  have hbar : Execution.isBar ⟨pc, kd⟩ = true := by
    cases kd <;> simp_all [Kernel.isAlignedCtaBar, Execution.isBar]
  have hnone : ∃ id md, kd = .bar id none md := by
    cases kd <;> simp_all [Kernel.isAlignedCtaBar]
    rename_i id cnt md
    cases cnt <;> simp_all
  obtain ⟨id, md, rfl⟩ := hnone
  have hstart : pc = 97 ∧ StartupAt pc := by
    rcases bar_pcCls (bar_use hR hg he hbar) with ⟨hp1, hs0, -⟩ | ⟨-, h⟩ | ⟨-, -, hu, -⟩
    · exact ⟨hp1, hs0⟩
    · simp only [BarRow.Wg0Use, BarRow.Sync, BarRow.Everyone, Kind.bar.injEq] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h1, h2⟩
      · simp at h
      · simp at h
      · simp only at h1 hal
        rw [h1] at hal
        have := List.all_eq_true.mp unaligned_pcs 1835 (by simp)
        simp_all
    · simp_all
  obtain ⟨hpc, hst⟩ := hstart
  subst hpc
  have h0 := hO.first hg he hst hbar
  have hz : ((X.tr e.1).take e.2).countP kernel.isAlignedCtaBar = 0 := by
    refine Nat.eq_zero_of_le_zero ?_
    rw [← h0]
    refine List.countP_mono_left fun b _ hb => ?_
    obtain ⟨pb, kb⟩ := b
    cases kb <;> simp_all [Kernel.isAlignedCtaBar, Execution.isBar]
  rw [hz] at hcnt
  have hb0 := bar0_exit hp hX hFw (g := f.1) hxe
  obtain ⟨b, hbm, hb0'⟩ := List.countP_pos_iff.mp hb0
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp ((List.take_sublist _ _).subset hbm)
  obtain ⟨pb, kb⟩ := b
  obtain ⟨id', c', md', rfl⟩ : ∃ id c md, kb = .bar id c md := by
    cases kb <;> simp_all [isBar0]
  have hget : X.get (f.1, n) = some ⟨pb, .bar id' c' md'⟩ := hn
  have hid : id' = 0 := by
    by_contra hne
    simp [isBar0, hne] at hb0'
  subst hid
  have hbb : Execution.isBar ⟨pb, .bar 0 c' md'⟩ = true := rfl
  have hc' : c' = none := bar0_count hR (e := (f.1, n)) (pc := pb) ⟨md', hget⟩ hf
  subst hc'
  rcases bar_pcCls (bar_use hR hf hget hbb) with ⟨hp1, -⟩ | ⟨-, h⟩ | ⟨-, -, -, h⟩
  · have hmem : kernel.isAlignedCtaBar ⟨pb, .bar 0 none md'⟩ = true := by
      simp only [Kernel.isAlignedCtaBar, Kernel.alignedAt]
      simp only at hp1
      rw [hp1]
      exact aligned_97
    have := List.countP_pos_iff.mpr ⟨_, List.mem_iff_getElem?.mpr ⟨n, hn⟩, hmem⟩
    omega
  · simp only [BarRow.Wg0Use, BarRow.Sync, BarRow.Everyone, Kind.bar.injEq] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> simp at h
  · simp at h

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Barrier 9 publishes the output staging tiles

-- domain: consistent

Output chunk `c`'s tile of warp `w < 2` is read by the tensor store of the elected lane of warp
`w` (`MemRow.wg0OutOff`); its byte `y` of element `el` of chunk `k ^^^ h % 8` of row `h` is the
staging store `k`, element `el` of thread `t = 64 w + h` of the CTA (`MemRow.Wg0Stage`). That
thread made the store, then a `fence.proxy.async.shared::cta`, then its barrier-9 arrival of
ordinal `2 R + 2 + c` (`R` the CTA's block count); the issuer passed its own barrier-9 event of
that ordinal before the store. The member's arrival exists (`Sources.member_arrival`; an exiting
lane made all its barrier-9 arrivals), the two arrivals synchronize
(`Sources.same_ordinal_baseCausality`), so the store is `ProxyBefore` the read: the read of the
byte has the staging write as a cause (`out_pub`, the class `Prog.StorePub`).

Barrier 9 is warpgroup 0's (`bar9_sources`, from the barrier rows: four warps, 128 threads).

**Input (`OutRows`, warpgroup 0's trace facts, not exports yet)**: `issue` (a tensor store is
chunk `c`'s of a lane of warps 0 and 1, after a barrier-9 event of ordinal `2 R + 2 + c`, reading
the slots of its tile); `stage` (before a barrier-9 event of ordinal `2 R + 2 + c` a lane of
warpgroup 0 made a proxy fence and before it its 32 staging stores of chunk `c`); `exit` (an
exiting lane of warpgroup 0 made at least `2 R + 6` barrier-9 events). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The barrier-9 ordinal of output chunk `c`'s barrier in a CTA of `R` blocks. -/
@[expose]
def outOrd (R c : Nat) : Nat := 2 * R + 2 + c

/-- **Warpgroup 0's output trace facts** (proposed exports; see the header). -/
structure OutRows (P : Params) (L : Launch) (X : Execution) : Prop where
  issue : ∀ {g k a : Nat} {s : TensorStore.Spec}, X.TensorStoreIssue (g, k) a s →
    warp L g < 2 ∧ ∃ c < 4, (∀ slot, ∃ h < 64, ∃ k < 8, ∃ el < 4, ∃ y < 4,
      s.sharedLoc slot = wsLoc L (g / L.block) (65536 + 16384 * warp L g + MemRow.wg0OutOff c +
        (128 * h + 16 * (k ^^^ h % 8) + 4 * el + y))) ∧
      ∃ j pc, j < k ∧ X.get (g, j) = some ⟨pc, .bar 9 (some 128) .sync⟩ ∧
        ((X.tr g).take j).countP (Execution.isBarId 9) = outOrd (blocksOf P L (g / L.block)) c
  stage : ∀ {y j pc c : Nat}, y < L.threads → warp L y < 4 → c < 4 →
    X.get (y, j) = some ⟨pc, .bar 9 (some 128) .sync⟩ →
    ((X.tr y).take j).countP (Execution.isBarId 9) = outOrd (blocksOf P L (y / L.block)) c →
    ∃ f < j, X.IsProxyFence (y, f) (.async (some (.shared .cta))) none ∧
      ∀ k < 8, ∀ el < 4, ∃ i < f, ∃ a bs, X.Writes (y, i) a bs ∧ a.size = 4 ∧
        a.loc = wsLoc L (y / L.block) (65536 + 16384 * ((L.tidOf y).x / 64) +
          128 * ((L.tidOf y).x % 64) + 16 * (k ^^^ (L.tidOf y).x % 8) + MemRow.wg0OutOff c +
          4 * el)
  exit : ∀ {y j pcx : Nat}, warp L y < 4 → X.get (y, j) = some ⟨pcx, .exit⟩ →
    outOrd (blocksOf P L (y / L.block)) 4 ≤ (X.tr y).countP (Execution.isBarId 9)

/-- The four warps of warpgroup 0. -/
@[expose]
def wg0Warps : Finset Nat := Finset.range 4

/-- **Barrier 9 is warpgroup 0's**, of 128 threads. -/
theorem bar9_sources (hp : Pre P L m) (hR : BarRows P L X) :
    NamedBar.Sources L X (some 128) wg0Warps 9 := by
  rintro ⟨g, k⟩ pc cnt ⟨md, he⟩ hg
  have hc := bar_cnt hR hg he
  refine ⟨?_, hc⟩
  rcases bar_cls (bar_use hR hg he rfl) with ⟨-, h⟩ | ⟨⟨hw, -⟩, -⟩ | ⟨-, -, h⟩
  · simp only [BarRow.Cta, Kind.bar.injEq] at h
    omega
  · simp only [wg0Warps, Finset.mem_range]
    simp only [warp, tidOf_x_eq hp] at hw
    rw [hp.block]
    exact hw
  · simp only [Kind.bar.injEq] at h
    omega

/-- Barrier 9's shape: four warps, 128 threads. -/
theorem bar9_shape (hp : Pre P L m) : NamedBar.Shape L (some 128) wg0Warps 9 :=
  { pos := by decide
    target := by rw [hp.block]; rfl
    bound := fun w hw => by
      rw [hp.block]
      exact (Finset.mem_range.mp hw).trans_le (by decide)
    id_lt := by decide }

/-- A store's slot read reads the slot's shared byte. -/
theorem store_readLoc (s : TensorStore.Spec) (slot : TensorTransfer.Slot s.descriptor) :
    TensorStore.readLoc s slot.1.val slot.2.1.val slot.2.2.val = some (s.sharedLoc slot) := by
  have hslotAt : TensorTransfer.slotAt s.descriptor slot.1.val slot.2.1.val slot.2.2.val =
      some slot := by
    simp only [TensorTransfer.slotAt, dite_eq_left slot.1.isLt, dite_eq_left slot.2.1.isLt,
      dite_eq_left slot.2.2.isLt]
  simp only [TensorStore.readLoc, hslotAt, Option.map_some]

/-- **The writer of an output byte**: the staging store, made by a thread of warpgroup 0 (warp
below 4), ordered before the tensor store's read of the byte. -/
theorem out_pub_stage (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hR : BarRows P L X) (hO : OutRows P L X) {i : EvId} {a : Nat} {s : TensorStore.Spec}
    (hi : X.TensorStoreIssue i a s) (slot : TensorTransfer.Slot s.descriptor) :
    ∃ yw iw b bs, X.Writes (yw, iw) b bs ∧ warp L yw < 4 ∧ b.Covers (s.sharedLoc slot) ∧
      ByteCausality L X (s.sharedLoc slot) (.thread (yw, iw)) (storeSlotReadRef i slot) := by
  obtain ⟨g, k⟩ := i
  obtain ⟨pci, hgi⟩ := hi
  have hg : g < L.threads := V5.Frame.lt_of_get hX hgi
  have hkl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp hgi).1
  obtain ⟨hw2, c, hc, hslot, j, pcj, hjk, hj, hjo⟩ := hO.issue ⟨pci, hgi⟩
  obtain ⟨h, hh, kk, hkk, el, hel, y, hy, hl⟩ := hslot slot
  have hb := hp.block
  -- the writer: thread `64 w + h` of the CTA
  set t := 64 * warp L g + h with ht
  have hwg : warp L g = (L.tidOf g).x / 32 := rfl
  have htx : (L.tidOf g).x = g % 384 := tidOf_x_eq hp g
  have ht128 : t < 128 := by omega
  set yw := g / L.block * L.block + t with hyw
  have hyc : yw / L.block = g / L.block := by rw [hyw, hb]; omega
  have hyt : yw < L.threads := by
    have h1 : g / L.block < L.grid := by
      have : g < L.grid * L.block := hg
      exact (Nat.div_lt_iff_lt_mul (by rw [hb]; omega)).mpr this
    show yw < L.grid * L.block
    rw [hyw, hb] at *
    have : g / 384 + 1 ≤ L.grid := h1
    nlinarith
  have hym : yw % L.block = t := by rw [hyw, hb]; omega
  have hyx : (L.tidOf yw).x = t := by rw [tidOf_x_eq hp, ← hb, hym]
  have hyw4 : warp L yw < 4 := by simp only [warp, hyx]; omega
  have hcta : SameCta L yw g := ⟨hyt, hg, hyc⟩
  -- the writer's arrival of the issuer's ordinal
  have hS := bar9_sources hp hR
  have hG := bar9_shape hp
  have hmem : (yw % L.block) / 32 ∈ wg0Warps := by
    simp only [wg0Warps, Finset.mem_range, hym]
    omega
  obtain ⟨jw, pcw, hjw, hjwo⟩ := hS.member_arrival hX hG (f := (g, j)) hj (by simp only; omega)
    hyc hmem fun ⟨jx, pcx, hx⟩ => by
      have h6 := hO.exit hyw4 hx
      rw [hyc] at h6
      obtain ⟨n, ev, hn, hbn, hcn⟩ := MbarRing.Slot.exists_nth_countP (Execution.isBarId 9)
        (show outOrd (blocksOf P L (g / L.block)) c + 1 ≤ (X.tr yw).countP (Execution.isBarId 9)
          by simp only [outOrd] at h6 ⊢; omega)
      obtain ⟨pce, kd⟩ := ev
      cases kd <;> simp only [Execution.isBarId, Bool.false_eq_true] at hbn
      rename_i id cnt md
      simp only [beq_iff_eq] at hbn
      subst hbn
      have hget : X.get (yw, n) = some ⟨pce, .bar 9 cnt md⟩ := hn
      have hcn' := bar_cnt hR hyt hget
      have hmd := bar_sync hR hyt hget
      subst hcn' hmd
      exact ⟨n, pce, hget, by rw [hcn, hjo]⟩
  obtain ⟨f, hfj, hfence, hst⟩ := hO.stage hyt hyw4 hc hjw (by rw [hjwo, hjo, hyc])
  obtain ⟨iw, hif, aw, bsw, hwr, hsz, hloc⟩ := hst kk hkk el hel
  have hl0 : s.sharedLoc slot = ⟨.shared, g / L.block, aw.loc.addr + y⟩ := by
    rw [hl, hloc]
    simp only [wsLoc, hyx, hyc, Loc.mk.injEq, true_and]
    have h1 : t / 64 = warp L g := by omega
    have h2 : t % 64 = h := by omega
    have h3 : t % 8 = h % 8 := by omega
    rw [h1, h2, h3]
    omega
  have hcov : aw.Covers (s.sharedLoc slot) := by
    rw [hl0]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hloc]; rfl
    · rw [hloc]; simp only [wsLoc, hyc]
    · simp only
      omega
    · simp only
      omega
  have hfb : baseCausality L X (yw, iw) (yw, f) := by
    obtain ⟨pcf, hf⟩ := hfence
    have hlen : f < (X.tr yw).length := (List.getElem?_eq_some_iff.mp hf).1
    exact .single (.inl ⟨rfl, hif, hlen, by simp [SameAccess, hf, Event.acc]⟩)
  have hsync := hS.same_ordinal_baseCausality hX hG hcta hjw (show X.IsBarrier (g, j) 9 _ pcj
    from hj) (by omega) hjwo hfj hjk hkl
  have hproxy : ProxyBefore L X (yw, iw) (g, k) (s.sharedLoc slot) :=
    ⟨(yw, f), some (.shared .cta), none, hfence, hyt, ⟨by rw [hl0], by rw [hl0, hyc]⟩,
      ⟨hyt, hg, congrArg L.clusterOfCta hyc⟩, hfb, hsync⟩
  refine ⟨yw, iw, aw, bsw, hwr, hyw4, hcov, .direct ⟨?_, .inl hproxy⟩⟩
  refine ⟨⟨s.sharedLoc slot, 1, false, false, .cta, 0, false⟩, false,
    ⟨rfl, s, a, ⟨pci, hgi⟩, store_readLoc s slot, rfl⟩, rfl, rfl, Nat.le_refl _, ?_⟩
  change (s.sharedLoc slot).addr < (s.sharedLoc slot).addr + 1
  omega

/-- **The output stores' publication**: every byte an output tensor store reads has a staging
write ordered before the read (`Prog.StorePub`). -/
theorem out_pub (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hR : BarRows P L X) (hO : OutRows P L X) {i : EvId} {a : Nat} {s : TensorStore.Spec}
    (hi : X.TensorStoreIssue i a s) (slot : TensorTransfer.Slot s.descriptor) :
    ∃ w b bs, X.MemWrites w b bs ∧ b.Covers (s.sharedLoc slot) ∧
      ByteCausality L X (s.sharedLoc slot) w (storeSlotReadRef i slot) := by
  obtain ⟨yw, iw, b, bs, hw, -, hc, hb⟩ := out_pub_stage hp hX hR hO hi slot
  exact ⟨.thread (yw, iw), b, bs, .inl hw, hc, hb⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Every named barrier has its participant group

From the barrier rows (`bar_cls`, `bar_cnt`): a barrier event of the code names barrier 0, 9, 10,
11 or 12, its group is `barWarps id` (`Common/Export/BarGroup.lean`) with the thread count
`barCnt id` (`NamedBar.Shape`), and every arrival on it is a lane of a participant warp passing
that count (`NamedBar.Sources`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A barrier event names barrier 0, 9, 10, 11 or 12, and a warp-pair barrier is its warp's. -/
private theorem bar_ids (hR : BarRows P L X) {g k id pc : Nat} {cnt : Option Nat}
    {md : BarMode} (hg : g < L.threads) (he : X.get (g, k) = some ⟨pc, .bar id cnt md⟩) :
    id = 0 ∨ (id = 9 ∧ warp L g < 4) ∨ ((id = 10 ∨ id = 11) ∧ warp L g < 4 ∧
      warp L g % 2 = id - 10) ∨ id = 12 := by
  rcases bar_cls (bar_use hR hg he rfl) with ⟨-, h⟩ | ⟨⟨hw, -⟩, ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩⟩ |
    ⟨-, -, h⟩
  all_goals simp only [BarRow.Cta, BarRow.Sync, Kind.bar.injEq] at h
  all_goals obtain ⟨rfl, -, -⟩ := h
  all_goals omega

/-- The warp of a lane is its CTA-local warp index. -/
private theorem warp_mod (hp : Pre P L m) (g : Nat) : warp L g = g % L.block / 32 := by
  simp only [warp, tidOf_x_eq hp, hp.block]

/-- **Every named barrier has its group** `barWarps id`, with its sources. -/
theorem bar_groupW (hp : Pre P L m) (hR : BarRows P L X) {g i pc id : Nat} {cnt : Option Nat}
    {md : BarMode} (hg : g < L.threads) (he : X.get (g, i) = some ⟨pc, .bar id cnt md⟩) :
    NamedBar.Shape L cnt (barWarps id) id ∧ NamedBar.Sources L X cnt (barWarps id) id := by
  have hb : L.block = 384 := hp.block
  have hc := bar_cnt hR hg he
  subst hc
  refine ⟨?_, fun e pc' cnt' ha hl => ?_⟩
  · have hS : ∀ j, (j = 0 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12) →
        NamedBar.Shape L (barCnt j) (barWarps j) j := by
      intro j hj
      refine ⟨?_, ?_, fun w hw => ?_, by omega⟩
      · rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
      · rw [hb]
        rcases hj with rfl | rfl | rfl | rfl | rfl
        · rw [show (barWarps 0).card = 12 by decide]; rfl
        · rw [show (barWarps 9).card = 4 by decide]; rfl
        · rw [show (barWarps 10).card = 2 by decide]; rfl
        · rw [show (barWarps 11).card = 2 by decide]; rfl
        · rw [show (barWarps 12).card = 12 by decide]; rfl
      · rw [hb]
        exact Finset.mem_range.mp (Finset.mem_filter.mp hw).1
    exact hS id (by rcases bar_ids hR hg he with h | ⟨h, -⟩ | ⟨h, -⟩ | h <;> omega)
  · obtain ⟨md', he'⟩ := ha
    refine ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, bar_cnt hR hl he'⟩
    · rw [Finset.mem_range, hb]
      have : e.1 % 384 < 384 := Nat.mod_lt _ (by omega)
      omega
    · have hw := warp_mod hp e.1
      have hlt : e.1 % L.block / 32 < 12 := by
        rw [hb]
        have : e.1 % 384 < 384 := Nat.mod_lt _ (by omega)
        omega
      rw [← hw] at hlt ⊢
      unfold barIn
      rcases bar_ids hR hl he' with h | ⟨h, h4⟩ | ⟨h, h4, h2⟩ | h
      all_goals split_ifs <;> first | omega | (simp only [decide_eq_true_eq]; omega)

/-- **Every named barrier has its participant group** (some set of participant warps). -/
theorem bar_group (hp : Pre P L m) (hR : BarRows P L X) {g i pc id : Nat} {cnt : Option Nat}
    {md : BarMode} (hg : g < L.threads) (he : X.get (g, i) = some ⟨pc, .bar id cnt md⟩) :
    ∃ q : Finset Nat, NamedBar.Shape L cnt q id ∧ NamedBar.Sources L X cnt q id ∧
      ∀ w ∈ q, barIn id w = true :=
  ⟨barWarps id, (bar_groupW hp hR hg he).1, (bar_groupW hp hR hg he).2,
    fun _ hw => (Finset.mem_filter.mp hw).2⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # A named barrier orders its participants by their counts

Two lanes `u`, `v` of one CTA, `u` at an event that is no event of named barrier `id` after `n` of
its events on `id` and `v` at an event after more than `n` of its own, `u` a participant: the event
of `u` is ordered before the one of `v` (`barId_order`). Both lanes made their `n`-th event on
`id` (`v` before its event, `u` since it exits only past `n` of them, `hexit`, and otherwise by the
released generation), and arrivals of one ordinal synchronize
(`Sources.same_ordinal_baseCausality`). The barrier's group is `barWarps id` (`bar_groupW`).
`bar9_order` (`Sync9.lean`) is barrier 9's. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow ClusterTrace

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The `c`-th event on barrier `id` of a lane is a `bar.sync` of that barrier. -/
theorem barId_nth (hR : BarRows P L X) {id y c : Nat} (hy : y < L.threads)
    (h : c + 1 ≤ (X.tr y).countP (Execution.isBarId id)) :
    ∃ j pc, X.get (y, j) = some ⟨pc, .bar id (barCnt id) .sync⟩ ∧
      ((X.tr y).take j).countP (Execution.isBarId id) = c := by
  obtain ⟨j, ev, hj, hbj, hcj⟩ := MbarRing.Slot.exists_nth_countP (Execution.isBarId id) h
  obtain ⟨pce, kd⟩ := ev
  cases kd <;> simp only [Execution.isBarId, Bool.false_eq_true] at hbj
  rename_i id' cnt md
  simp only [beq_iff_eq] at hbj
  subst hbj
  have hget : X.get (y, j) = some ⟨pce, .bar id' cnt md⟩ := hj
  have hc := bar_cnt hR hy hget
  have hm := bar_sync hR hy hget
  subst hc hm
  exact ⟨j, pce, hget, hcj⟩

/-- **A participant of a named barrier arrives, before it is passed**: `v`'s event after more than
`n` of its events on `id` follows `u`'s `n`-th event on `id` (`u` a participant warp, and an
exiting `u` made more than `n`), and every earlier event of `u` is before `v`'s. -/
theorem barId_arrive (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hR : BarRows P L X) {id u v k n : Nat} (hs : SameCta L u v)
    (hmem : barIn id ((u % L.block) / 32) = true) (hk : k < (X.tr v).length)
    (hlt : n < ((X.tr v).take k).countP (Execution.isBarId id))
    (hexit : (∃ j pcx, X.get (u, j) = some ⟨pcx, .exit⟩) →
      n + 1 ≤ (X.tr u).countP (Execution.isBarId id)) :
    ∃ i' pc', X.get (u, i') = some ⟨pc', .bar id (barCnt id) .sync⟩ ∧
      ((X.tr u).take i').countP (Execution.isBarId id) = n ∧
      ∀ i, i < i' → baseCausality L X (u, i) (v, k) := by
  obtain ⟨hyu, hyv, hcta⟩ := hs
  have hle : ((X.tr v).take k).countP (Execution.isBarId id) ≤
      (X.tr v).countP (Execution.isBarId id) := (List.take_sublist _ _).countP_le
  obtain ⟨j, pcj, hj, hjn⟩ := barId_nth hR (id := id) hyv (c := n) (by omega)
  obtain ⟨hG, hS⟩ := bar_groupW hp hR hyv hj
  have hjk : j < k := lt_of_countP_take_lt (xs := X.tr v) (p := Execution.isBarId id)
    (by rw [hjn]; exact hlt)
  have hkl : j + 1 < (X.tr v).length := by omega
  have hw : (u % L.block) / 32 ∈ barWarps id := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hmem⟩
    rw [hp.block]
    omega
  obtain ⟨i', pc', hi', hci'⟩ := hS.member_arrival hX hG (f := (v, j)) (pc := pcj) hj hkl hcta hw
    fun hx => by
      have h6 := hexit hx
      obtain ⟨n', pcn, hn, hcn⟩ := barId_nth hR (id := id) hyu (c := n) h6
      exact ⟨n', pcn, hn, hcn.trans hjn.symm⟩
  refine ⟨i', pc', hi', by rw [hci', hjn], fun i hii => ?_⟩
  exact hS.same_ordinal_baseCausality hX hG ⟨hyu, hyv, hcta⟩ hi' hj hkl
    (by rw [hci', hjn]) hii hjk hk

/-- **A named barrier orders its participants**: `u`'s event, not an event of `id`, after `n` of
its events on `id`, is before `v`'s event after more than `n` (`u` a participant warp, and an
exiting `u` made more than `n`). -/
theorem barId_order (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hR : BarRows P L X) {id u v i k : Nat} {e : Event} (hs : SameCta L u v)
    (hmem : barIn id ((u % L.block) / 32) = true) (hi : X.get (u, i) = some e)
    (hnb : Execution.isBarId id e = false) (hk : k < (X.tr v).length)
    (hlt : ((X.tr u).take i).countP (Execution.isBarId id) <
      ((X.tr v).take k).countP (Execution.isBarId id))
    (hexit : ∀ j pcx, X.get (u, j) = some ⟨pcx, .exit⟩ →
      ((X.tr u).take i).countP (Execution.isBarId id) + 1 ≤
        (X.tr u).countP (Execution.isBarId id)) :
    baseCausality L X (u, i) (v, k) := by
  obtain ⟨i', pc', hget, hci', hcaus⟩ := barId_arrive hp hX hR hs hmem hk hlt
    (fun ⟨j, pcx, hx⟩ => hexit j pcx hx)
  refine hcaus i ?_
  have hbar : Execution.isBarId id ⟨pc', .bar id (barCnt id) .sync⟩ = true := by
    simp [Execution.isBarId]
  rcases Nat.lt_trichotomy i i' with h | h | h
  · exact h
  · subst h
    rw [hi] at hget
    have he := Option.some.inj hget
    subst he
    simp only [hbar] at hnb
    cases hnb
  · have h1 : ((X.tr u).take i').countP (Execution.isBarId id) + 1 ≤
        ((X.tr u).take i).countP (Execution.isBarId id) :=
      ClusterTrace.countP_take_lt h hget hbar
    omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Barrier 9 orders warpgroup 0's accesses by their barrier counts

Two lanes `u`, `v` of warpgroup 0 in one CTA, `u` at an event that is no barrier-9 event after
`n` of its barrier-9 events and `v` at an event after more than `n` of its own: the event of `u`
is ordered before the one of `v` (`bar9_order`). Both lanes made their `n`-th barrier-9 event
(`v` before its event, `u` since it exits only past its `2 R + 6` events, `wg0_outExit`, and
otherwise by the released generation), and arrivals of one ordinal synchronize
(`Sources.same_ordinal_baseCausality`, as for the output publication `out_pub`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow ClusterTrace

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Barrier 9 orders the lanes of warpgroup 0**: `u`'s event, not a barrier-9 event, after `n`
of its barrier-9 events and below `2 R + 6`, is before `v`'s event after more than `n`. -/
theorem bar9_order (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : BarRows P L X) {u v i k : Nat} {e : Event}
    (hs : SameCta L u v) (hu : warp L u < 4) (hi : X.get (u, i) = some e)
    (hnb : Execution.isBarId 9 e = false) (hk : k < (X.tr v).length)
    (hlt : ((X.tr u).take i).countP (Execution.isBarId 9) <
      ((X.tr v).take k).countP (Execution.isBarId 9))
    (hb : ((X.tr u).take i).countP (Execution.isBarId 9) < 2 * blocksOf P L (u / L.block) + 6) :
    baseCausality L X (u, i) (v, k) := by
  have hmem : barIn 9 ((u % L.block) / 32) = true := by
    simp only [warp, tidOf_x_eq hp] at hu
    simp only [barIn, ite_true, decide_eq_true_eq]
    rw [hp.block]
    exact hu
  exact barId_order hp hX hR hs hmem hi hnb hk hlt fun j pcx hx => by
    have h6 := wg0_outExit hp hX hFw hu hx
    omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end

end
