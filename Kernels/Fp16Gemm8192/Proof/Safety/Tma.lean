-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Lemmas.Hw.Async.BulkGroup
public import Lemmas.Hw.TensorStore.TensorStore
public import Lemmas.Exec.Order.OrderBaseCausality
public import Lemmas.Kernel.SharedLifetime
public import Lemmas.Kernel.ExitChain
public import Lemmas.Protocol.ObjectSource
public import Lemmas.Protocol.BarTable
public import Lemmas.Exec.Order.GuardSnoc
import Kernels.Fp16Gemm8192.Proof.Safety.Sync
import Kernels.Fp16Gemm8192.Proof.Support
import Lemmas.V5.Cert.StaticTc

public section

/-! # `TensorUnsafe`, from the thread facts

A tensor load is a loader's load of an input map's box into its CTA, completing on its slot's full
barrier in the cluster's leader CTA (`ThreadFacts.tensor_issue`). That barrier lies in the CTA's
shared allocation and was initialized and published to the loader, as in the CLC branches
(`tensor_mbar_allocated`, `tensor_mbar_published`, used by the mbarrier branches of `Unalloc` and
`MbarUninit`). Every byte the copy writes is a representable byte: the input maps fill
out-of-bounds elements with zero of a half-precision format, so the fill's byte is a defined one
(`no_tensorUnsafe`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety

open PTX PTX.V5 AsyncCopy

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A launched thread's CTA is below the grid. -/
theorem cta_lt_grid (hpre : Pre P L mem0) {g : Nat} (hg : g < L.threads) : g / L.block < L.grid :=
    by
  have hb : 0 < L.block := by rw [hpre.block]; norm_num
  exact (Nat.div_lt_iff_lt_mul hb).mpr hg

/-- The source of a tensor issue: a loader's load at a slot, with the slot's full barrier in the
cluster's leader CTA. -/
theorem tensor_source (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {i : EvId}
    {address : Nat} {s : TensorCopy.Spec} (hi : X.TensorIssue i address s) :
    ∃ (l : Loader.D) (b : Fin 8), Frame.stateAt (code L) X i.1 i.2 =
      some (some (.inr (.loader l))) ∧
      i.1 < L.threads ∧ s.mbar = InputRing.fullLoc L (i.1 / L.block / 2) (InputRing.slotOf b) := by
  obtain ⟨pc, he⟩ := hi
  have hg := Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he nofun
  obtain ⟨l, b, j, rfl, -, hm, -⟩ := ht.tensor_issue hg he hσ rfl
  exact ⟨l, b, hσ, hg, hm⟩

/-- Every byte a tensor load writes is a representable byte. -/
theorem write_byte (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    {i : EvId} {observation : TensorCopy.Observation}
    (hobs : X.tensor i = some observation) {slot : TensorTransfer.Slot observation.spec.descriptor}
    {content : TensorCopy.Content} (hw : observation.effects.write slot = some content) :
    content.byte ≠ none := by
  obtain ⟨⟨address, hi⟩, hok, -, -⟩ := hX.tensor i observation hobs
  obtain ⟨pc, he⟩ := hi
  have hg := Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he nofun
  obtain ⟨l, b, j, rfl, -, -, ⟨base, cls, origin, hsp, -⟩, -⟩ := ht.tensor_issue hg he hσ rfl
  have hfill : observation.spec.descriptor.fill = .zero := by rw [hsp]; rfl
  have hfmt : observation.spec.descriptor.format = .f16 := by rw [hsp]; rfl
  have hwr := hok.writes slot content hw
  unfold TensorCopy.source at hwr
  rcases hga : observation.spec.globalAddress slot with _ | address
  · simp only [hga] at hwr
    rw [hwr]
    simp only [TensorCopy.Content.byte, hfill]
    intro h
    have hz : TensorCopy.zeroValue observation.spec.descriptor.format ≠ none := by
      rw [hfmt]
      simp [TensorCopy.zeroValue]
    exact hz (Option.map_eq_none_iff.mp h)
  · simp only [hga] at hwr
    obtain ⟨byte, -, rfl⟩ := hwr
    simp [TensorCopy.Content.byte]

/-- **No tensor load is unsafe.** -/
theorem no_tensorUnsafe (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) :
    ¬ TensorUnsafe X := by
  rintro ⟨i, observation, slot, content, hobs, hw, hbyte⟩
  exact write_byte hX ht hobs hw hbyte

end PTX.Kernels.Fp16Gemm8192.Proof.Safety

/-! # `TensorStoreUnsafe` and the tensor stores' source lifetimes, from the thread facts

The kernel's tensor stores are not reductions (`no_reduce`) and it issues no linear copy
(`no_copy`). A TMA store's source storage is its issuer's CTA's staging buffer; when that
CTA has exited, the issuer has exited, and before its exit it made its final drain
(`ThreadFacts.cons_exit_drain`): a bulk wait for every group, right after a bulk commit that follows
every tensor store of the thread. That wait covers the store's group, so its return needs the
store's read completion, which is therefore present and a witness of the wait; the wait is
blocking, so its return enables the exit (`store_reads_finished`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety

open PTX PTX.V5 AsyncCopy

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The bulk actions of a trace followed by one more event. -/
theorem bulkActions_snoc (g : Nat) (xs : List Event) (e : Event) :
    bulkActions g (xs ++ [e]) = bulkActions g xs ++ (bulkAction g xs.length e.kind).toList := by
  unfold bulkActions
  rw [List.zipIdx_append, List.filterMap_append]
  simp only [List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add, List.filterMap_cons,
    List.filterMap_nil]
  cases bulkAction g xs.length e.kind <;> simp

/-- **A final drain observes every earlier tensor store.** A bulk wait of every group, right after a
bulk commit, observes every tensor store before them. -/
theorem final_drain_waits {g j pcw pcc old oldPc address : Nat} {mode : BulkGroup.WaitMode}
    {spec : TensorStore.Spec}
    (hwait : X.get (g, j) = some ⟨pcw, .bulkWait mode 0⟩)
    (hcommit : X.get (g, j - 1) = some ⟨pcc, .bulkCommit⟩) (hj : 0 < j)
    (hold : X.get (g, old) = some ⟨oldPc, .tensorStore address spec⟩) (hlt : old < j - 1) :
    BulkWaitsFor X mode (g, old) (g, j) := by
  have hlen : j - 1 < (X.tr g).length := (List.getElem?_eq_some_iff.mp hcommit).1
  have htake : (X.tr g).take j = (X.tr g).take (j - 1) ++ [⟨pcc, .bulkCommit⟩] := by
    have h1 : j = (j - 1) + 1 := by omega
    rw [h1, List.take_add_one]
    simp only [Nat.add_sub_cancel]
    have : (X.tr g)[j - 1]? = some ⟨pcc, .bulkCommit⟩ := hcommit
    rw [this]
    rfl
  have hplen : ((X.tr g).take (j - 1)).length = j - 1 := by
    simp only [List.length_take]
    omega
  have hactions : bulkActions g ((X.tr g).take j) =
      bulkActions g ((X.tr g).take (j - 1)) ++ [.commit] := by
    rw [htake, bulkActions_snoc, hplen]
    rfl
  have hold' : ((X.tr g).take (j - 1))[old]? = some ⟨oldPc, .tensorStore address spec⟩ := by
    rw [List.getElem?_take_of_lt hlt]
    exact hold
  have ha : BulkGroup.Action.issue (g, old) ∈ bulkActions g ((X.tr g).take (j - 1)) := by
    apply List.mem_filterMap.mpr
    exact ⟨(⟨oldPc, .tensorStore address spec⟩, old),
      List.mem_zipIdx_iff_getElem?.mpr hold', rfl⟩
  have hm : (g, old) ∈ (BulkGroup.run (bulkActions g ((X.tr g).take (j - 1)))).groups.flatten ++
      (BulkGroup.run (bulkActions g ((X.tr g).take (j - 1)))).pending := by
    rw [BulkGroup.run_members]
    exact List.mem_filterMap.mpr ⟨.issue (g, old), ha, rfl⟩
  refine ⟨pcw, 0, hwait, ?_⟩
  change BulkGroup.Observes (BulkGroup.run _) 0 _
  rw [hactions]
  unfold BulkGroup.run
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, BulkGroup.step, BulkGroup.observes_zero]
  rcases List.mem_append.mp hm with hg | hp
  · obtain ⟨group, hgroup, ho⟩ := List.mem_flatten.mp hg
    exact ⟨group, List.mem_append_left _ hgroup, ho⟩
  · exact ⟨_, by simp [BulkGroup.run], hp⟩

/-- **A tensor store's source reads finish before the exit of its issuer's CTA.** -/
theorem store_reads_finished (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    {i : EvId} {address : Nat} {s : TensorStore.Spec} (hi : X.TensorStoreIssue i address s)
    (hexit : CtaExited L X s.sharedBase.cta) :
    SharedFinished L kernel Prod X (.async i .readsDone) s.sharedBase.cta := by
  obtain ⟨pc, he⟩ := hi
  obtain ⟨g, k⟩ := i
  have hg := Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he nofun
  obtain ⟨hcta, -⟩ := ht.store_box hg he hσ rfl
  obtain ⟨c, rfl⟩ := (ht.access_region hg he hσ).2.2 address s rfl
  have hrw := ht.role_warp hg (len_of_get he).le hσ
  simp only [roleWarp] at hrw
  obtain ⟨pcx, hlast⟩ := hexit g hg hcta.symm
  have hlen : k < (X.tr g).length := len_of_get he
  have hexit_get : X.get (g, (X.tr g).length - 1) = some ⟨pcx, .exit⟩ := by
    simpa only [Execution.get, List.getLast?_eq_getElem?] using hlast
  have hkx : k < (X.tr g).length - 1 := by
    rcases Nat.lt_or_ge k ((X.tr g).length - 1) with h | h
    · exact h
    · have : k = (X.tr g).length - 1 := by omega
      subst this
      rw [he] at hexit_get
      cases hexit_get
  obtain ⟨dx, hdx⟩ := Frame.event_state ht.sound hX ht.tracked hexit_get nofun
  obtain ⟨j, pcw, pcc, hj, hjk, hjw, hjc, hnos⟩ :=
    ht.cons_exit_drain hg hexit_get hdx (by omega)
  have hkj : k < j - 1 := by
    by_contra hn
    have hkj' : k ≠ j - 1 := by
      intro h
      rw [h, hjc] at he
      cases he
    by_cases hjk' : j ≤ k
    · exact hnos k hjk' hkx pc address s he
    · omega
  have hbw := final_drain_waits hjw hjc hj he hkj
  have hret : Returned X (g, j) := by
    simp only [Returned, hjw, Kind.resume]
    omega
  have hneed : Need.node (· = Ref.async (g, k) .readsDone) ∈ Needs L X (g, j) := by
    simp only [Needs, hjw, KindNeeds, groupNeeds, needsIf]
    refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), ?_⟩
    rw [ite_eq_left (show GroupWaitsFor X (.bulk .full) (g, k) (g, j) from hbw)]
    exact List.mem_map.mpr ⟨.readsDone, by simp [GroupWaitStages, he], rfl⟩
  obtain ⟨y, hpresent, rfl⟩ := hX.dependency.ready _ hret _ hneed
  have hwit : Witness L X (.async (g, k) .readsDone) (g, j) := Witness.of_need L hneed hpresent rfl
  exact SharedFinished.of_observer_exit (finish := (g, (X.tr g).length - 1)) hpresent hwit
    ⟨⟨rfl, hjk, by simp only; omega⟩, by simp [hjw, Kind.resume]⟩
    ⟨hg, hcta.symm, pcx, hexit_get⟩

/-- The kernel's tensor stores are not reductions. -/
theorem no_reduce (ht : ThreadFacts L X) (hX : Consistent L kernel Prod mem0 X) :
    ∀ i addr s, X.TensorStoreIssue i addr s → s.reduce = none := by
  rintro ⟨g, k⟩ addr s ⟨pc, he⟩
  have hg : g < L.threads := Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ : ∃ d, Frame.stateAt (code L) X g k = some (some d) := by
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he nofun
    exact ⟨d, hσ⟩
  obtain ⟨c, rfl⟩ := (ht.access_region hg he hσ).2.2 addr s rfl
  obtain ⟨-, -, -, -, -, -, hred, -⟩ := ht.store_tile hg he hσ
  exact hred

/-- **No reduction is unsafe.** The kernel's tensor stores are not reductions (`no_reduce`) and it
issues no linear copy (`no_copy`), so no reduction element lacks an arithmetic rule. -/
theorem no_tensorStoreUnsafe (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) :
    ¬ TensorStoreUnsafe Prod X := by
  rintro (⟨i, o, red, x, y, hio, hred, -⟩ | h)
  · obtain ⟨⟨addr, hi⟩, -⟩ := hX.store i o hio
    rw [no_reduce ht hX i addr o.spec hi] at hred
    cases hred
  · exact TensorStore.not_copyReduceNoRule_of_none (fun i s hc => (no_copy hX ht hc).elim) h

end PTX.Kernels.Fp16Gemm8192.Proof.Safety

/-! # The sources of the records of an mbarrier object

Every record of an object that is not an initialization comes from an arrival, a poll, a tensor
copy, a commit or a cluster launch control request of a role's thread (`noninit_source`). Each names
a ring barrier of some CTA of the thread's cluster, which lives in the leader CTA when it is a
leader-only barrier (`ThreadFacts.ring_event`): the arrivals, copies and commits go where their
tables say, and the polls of such a barrier are by a leader CTA's threads. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety

open PTX PTX.V5 AsyncCopy MBarrier

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The object `m`, used by the thread `g` at its `j`-th event from a role state, is a ring barrier
of a CTA of the thread's cluster, that is in an even CTA when it is a leader-only barrier. -/
@[expose] def Classified (L : Launch) (X : Execution) (g j : Nat) (m : Loc) : Prop :=
  ∃ (ρ : Prologue.Role) (b : Bar) (cta : Nat), g < L.threads ∧ (∃ ev, X.get (g, j) = some ev) ∧
    Frame.stateAt (code L) X g j = some (some (.inr ρ)) ∧ b.Valid ∧ cta < L.grid ∧
    L.clusterOfCta cta = L.clusterOfCta (g / L.block) ∧ m = b.loc L cta ∧
    (b.leaderOnly = true → cta % 2 = 0)

theorem arriveBy_role {g : Nat} {d : ThreadD} {b : Bar} (h : b.arriveBy L g d) :
    ∃ ρ, d = .inr ρ := by
  obtain ⟨r, s, f⟩ := b
  cases r <;> cases f <;> simp only [Bar.arriveBy] at h <;>
  first
  | (rcases h with ⟨l, rfl⟩ | ⟨⟨mm, rfl⟩, -⟩ | ⟨sd, rfl⟩ | ⟨⟨cs, rfl⟩, -⟩ <;> exact ⟨_, rfl⟩)
  | (obtain ⟨⟨l, rfl⟩, -⟩ := h; exact ⟨_, rfl⟩)
  | (obtain ⟨sd, rfl⟩ := h; exact ⟨_, rfl⟩)

theorem commitBy_role {d : ThreadD} {b : Bar} (h : b.commitBy d) : ∃ ρ, d = .inr ρ := by
  obtain ⟨r, s, f⟩ := b
  cases r <;> cases f <;> simp only [Bar.commitBy] at h <;>
  first
  | (obtain ⟨mm, rfl⟩ := h; exact ⟨_, rfl⟩)
  | (obtain ⟨mm, rfl, -⟩ := h; exact ⟨_, rfl⟩)

theorem pollBy_role {g : Nat} {d : ThreadD} {b : Bar} (h : b.pollBy L g d) : ∃ ρ, d = .inr ρ := by
  obtain ⟨r, s, f⟩ := b
  cases r <;> cases f <;> simp only [Bar.pollBy] at h <;>
  first
  | (obtain ⟨l, rfl⟩ := h; exact ⟨_, rfl⟩)
  | (obtain ⟨mm, rfl, -⟩ := h; exact ⟨_, rfl⟩)
  | (obtain ⟨⟨cs, rfl⟩, -⟩ := h; exact ⟨_, rfl⟩)

theorem leaderOnly_arriveLeader {b : Bar} (h : b.leaderOnly = true) : b.arriveLeader = true := by
  obtain ⟨r, s, f⟩ := b
  cases r <;> cases f <;> simp_all [Bar.leaderOnly, Bar.arriveLeader]

theorem commitBy_not_leaderOnly {d : ThreadD} {b : Bar} (h : b.commitBy d) :
    b.leaderOnly = false := by
  obtain ⟨r, s, f⟩ := b
  cases r <;> cases f <;> simp_all [Bar.commitBy, Bar.leaderOnly]

/-- An arrival names a classified object. -/
theorem arrive_classified (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {g j pc tx c : Nat} {m : Loc} {rel : Bool} {sc : MbarScope}
    (he : X.get (g, j) = some ⟨pc, .arrive m tx c rel sc⟩) : Classified L X g j m := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he nofun
  have hre := ht.ring_event hg he hσ
  obtain ⟨b, cta, hb, rfl⟩ := hre.loc m (Or.inl ⟨tx, c, rel, sc, rfl⟩)
  obtain ⟨hby, hcta, -, -⟩ := hre.arrive b cta tx c rel sc rfl hb
  obtain ⟨ρ, rfl⟩ := arriveBy_role hby
  have hgc := cta_lt_grid hpre hg
  refine ⟨ρ, b, cta, hg, ⟨_, he⟩, hσ, hb, ?_, ?_, rfl, fun hlo => ?_⟩
  · unfold Bar.arriveCta at hcta
    split_ifs at hcta <;> omega
  · unfold Bar.arriveCta at hcta
    simp only [clusterOfCta_eq hpre]
    split_ifs at hcta <;> omega
  · have hl := leaderOnly_arriveLeader hlo
    unfold Bar.arriveCta at hcta
    simp only [hl, ↓reduceIte] at hcta
    omega

/-- A poll names a classified object. -/
theorem wait_classified (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {g j pc p : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}
    (he : X.get (g, j) = some ⟨pc, .wait m p ok acq sc⟩) : Classified L X g j m := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he nofun
  have hre := ht.ring_event hg he hσ
  obtain ⟨b, cta, hb, rfl⟩ := hre.loc m (Or.inr (Or.inl ⟨p, ok, acq, sc, rfl⟩))
  obtain ⟨hby, hcta⟩ := hre.wait b cta p ok acq sc rfl hb
  obtain ⟨ρ, rfl⟩ := pollBy_role hby
  have hgc := cta_lt_grid hpre hg
  exact ⟨ρ, b, cta, hg, ⟨_, he⟩, hσ, hb, by omega, by simp only [Launch.clusterOfCta, hcta], rfl,
    hre.wait_leader b cta p ok acq sc rfl hb⟩

/-- A commit's target is a classified object. -/
theorem commit_classified (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {g j pc : Nat} {sp : TcCommit.Spec} {rank : Fin 16} {m : Loc}
    (he : X.get (g, j) = some ⟨pc, .tc (.commit sp)⟩) (hm : TcCommit.target sp rank = some m) :
    Classified L X g j m := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he nofun
  have hre := ht.ring_event hg he hσ
  obtain ⟨b, cta, hb, rfl⟩ := hre.loc m (Or.inr (Or.inr ⟨sp, rank, rfl, hm⟩))
  obtain ⟨hby, hev, hr2, hcta, -⟩ := hre.commit sp rank b cta rfl hm hb
  obtain ⟨ρ, rfl⟩ := commitBy_role hby
  have hgc := cta_lt_grid hpre hg
  have hgrid := hpre.grid
  refine ⟨ρ, b, cta, hg, ⟨_, he⟩, hσ, hb, by omega, ?_, rfl, fun hlo => ?_⟩
  · simp only [clusterOfCta_eq hpre]
    omega
  · rw [commitBy_not_leaderOnly hby] at hlo
    cases hlo

/-- A tensor copy's completion barrier is a classified object. -/
theorem tensor_classified (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {i : EvId} {address : Nat} {s : TensorCopy.Spec}
    (hi : X.TensorIssue i address s) : Classified L X i.1 i.2 s.mbar := by
  obtain ⟨l, b, hσ, hg, hm⟩ := tensor_source hX ht hi
  obtain ⟨pc, he⟩ := hi
  have hgc := cta_lt_grid hpre hg
  have hs := (InputRing.slotOf b).isLt
  refine ⟨.loader l, ⟨.input, (InputRing.slotOf b).val, true⟩, 2 * (i.1 / L.block / 2), hg, ⟨_, he⟩,
    hσ,
    by simp [Bar.Valid, Ring.slots], by omega, ?_, by rw [hm, InputRing.fullLoc_bar],
    fun _ => by omega⟩
  simp only [clusterOfCta_eq hpre]
  omega

/-- A cancellation request's response barrier in a target CTA is a classified object. -/
theorem clc_classified (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {i : EvId} {sp : Clc.Spec} {tg : List Nat} (hi : X.ClcIssue i sp tg)
    {c : Nat} (hc : c ∈ tg) : Classified L X i.1 i.2 { sp.mbar with cta := c } := by
  obtain ⟨pc, he⟩ := hi
  have hg := Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he nofun
  obtain ⟨b, hb, hby, hmb, -, hcl⟩ := (ht.ring_event hg he hσ).clc _ _ rfl
  obtain ⟨rg, sl, f⟩ := b
  simp only [Bar.Valid] at hb
  cases rg <;> cases f <;> simp only [Ring.slots, Bar.clcBy] at hb hby
  obtain rfl : sl = 0 := by omega
  obtain ⟨⟨sd, rfl⟩, -⟩ := hby
  have hcg : c < L.grid := ((hX.clc.2.2.2.1 i sp tg ⟨pc, he⟩).2.2 c).mp hc |>.2.2.2.2.2.2.1
  refine ⟨.sched sd, ⟨.clc, 0, true⟩, c, hg, ⟨_, he⟩, hσ, Nat.one_pos, hcg, ?_, by rw [hmb]; rfl,
    fun h => by simp [Bar.leaderOnly] at h⟩
  simp only [clusterOfCta_eq hpre]
  have := hcl c hc
  omega

/-- **Every record of an object that is not an initialization has a classified source.** -/
theorem noninit_source (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {m : Loc} {r : Record Ref} (hr : r ∈ X.objects m)
    (hn : ∀ n, r.action ≠ .init n) :
    Classified L X r.id.issuer.1 r.id.issuer.2 m := by
  cases record_source hX.tma.2.2.1 hr with
  | inval _ he _ => exact (no_inval hX ht ⟨_, he⟩).elim
  | init hid he ha => exact absurd ha (hn _)
  | arrive hid he ha =>
    rw [hid]
    exact arrive_classified hpre hX ht he
  | wait hid he ha =>
    rw [hid]
    exact wait_classified hpre hX ht he
  | tensor hid he hm ha =>
    rw [hid]
    subst hm
    exact tensor_classified hpre hX ht ⟨_, he⟩
  | bulk hid he => exact (no_copy hX ht ⟨_, he⟩).elim
  | increment hid he => exact (no_asyncArrive hX ht ⟨_, he⟩).elim
  | arriveOn hid he => exact (no_asyncArrive hX ht ⟨_, he⟩).elim
  | commit hid he ht' ha =>
    rw [hid]
    exact commit_classified hpre hX ht he ht'
  | clc hid he hm htg ha =>
    rw [hid]
    subst hm
    exact clc_classified hpre hX ht ⟨_, he⟩ htg

end PTX.Kernels.Fp16Gemm8192.Proof.Safety

/-! # The initialization of every mbarrier object

An object is initialized by CTA thread 0 of its CTA, once (`ThreadFacts.ring_event`: `init_site`
puts the initialization at the event the object's offset gives), so every initialization of an
object is one event (`init_event_eq`). Every other record of the object is issued by a role of the
object's cluster, to which the ring protocol's initialization is published (`ring_initialized`), and
the published initialization is the object's one initialization (`published_init`). So every other
record follows the initialization in the object's history, which is its first record, and it
succeeds (`init_first`, by `BarTable.first_record_of_site`): an object's records are published,
and its initialization is fault-free (`record_published`, `init_record_fault_free`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety

open PTX PTX.V5 AsyncCopy MBarrier

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- An initialization event's place: CTA thread 0 of the object's CTA, at the index of the object's
offset, with a valid count. -/
theorem init_site_of (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {g j pc c : Nat}
    {m : Loc} (he : X.get (g, j) = some ⟨pc, .mbInit m c⟩) :
    g % L.block = 0 ∧ m.cta = g / L.block ∧ j = initIndexOf (m.addr - L.sharedBase) ∧ 0 < c ∧
      c ≤ 256 ∧ m.space = .shared ∧ L.sharedBase + 8 ≤ m.addr ∧
      (m.addr + 8 ≤ L.sharedBase + 144 ∨
        L.sharedBase + 160 ≤ m.addr ∧ m.addr + 8 ≤ L.sharedBase + 176) := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he nofun
  exact (ht.ring_event hg he hσ).init_site m c rfl

/-- **An object has one initialization event.** -/
theorem init_event_eq (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {E E' : EvId} {pc pc' c c' : Nat} {m : Loc}
    (hE : X.get E = some ⟨pc, .mbInit m c⟩) (hE' : X.get E' = some ⟨pc', .mbInit m c'⟩) :
    E = E' := by
  obtain ⟨g, j⟩ := E
  obtain ⟨g', j'⟩ := E'
  obtain ⟨h1, h2, h3, -⟩ := init_site_of hX ht hE
  obtain ⟨h1', h2', h3', -⟩ := init_site_of hX ht hE'
  have hgg : g = g' := by
    have e1 := Nat.div_add_mod g L.block
    have e2 := Nat.div_add_mod g' L.block
    have hq : g / L.block = g' / L.block := h2.symm.trans h2'
    rw [h1, hq] at e1
    rw [h1'] at e2
    exact e1.symm.trans e2
  rw [hgg, h3.trans h3'.symm]

/-- The initialization that a classified use of an object publishes to its issuer: the one of the
ring barrier. -/
theorem published_init (ht : ThreadFacts L X) {g j : Nat} {m : Loc}
    (hc : Classified L X g j m) :
    ∃ (E : EvId) (pc c : Nat), X.get E = some ⟨pc, .mbInit m c⟩ ∧ baseCausality L X E (g, j) := by
  obtain ⟨ρ, b, cta, hg, ⟨ev, he⟩, hσ, hb, hgrid, hcl, rfl, -⟩ := hc
  obtain ⟨pc, hinit, hpub⟩ := ht.ring_initialized (b := b) hg he hσ hb hgrid hcl
  exact ⟨_, _, _, hinit, hpub⟩

/-- **The initialization of an object is its first record, and succeeds**: it is the object's
one initialization event (`init_event_eq`), published to the issuer of every other record
(`published_init`). -/
theorem init_first (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {m : Loc} {E : EvId} {pc c : Nat}
    (hE : X.get E = some ⟨pc, .mbInit m c⟩) :
    ∃ r0, (X.objects m)[0]? = some r0 ∧ r0.id = .thread E ∧ r0.action = .init c ∧
      r0.fault = none := by
  obtain ⟨-, -, -, hc0, hc1, -⟩ := init_site_of hX ht hE
  have hsite : ∀ i pc' n, X.get i = some ⟨pc', .mbInit m n⟩ → i = E ∧ n = c := by
    intro i pc' n hi
    obtain rfl := init_event_eq hX ht hi hE
    rw [hE] at hi
    cases hi
    exact ⟨rfl, rfl⟩
  refine BarTable.first_record_of_site hX ⟨pc, hE⟩ ⟨hc0, by unfold limit; omega⟩ hsite
    fun s hs hn => ?_
  obtain ⟨E0, pc0, c0, hE0, hpub⟩ := published_init ht (noninit_source hpre hX ht hs hn)
  obtain rfl := init_event_eq hX ht hE hE0
  exact hpub

/-- **Every record of an object is published.** -/
theorem record_published (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {m : Loc} {r : Record Ref} (hr : r ∈ X.objects m) :
    ObjectPublished L X m r := by
  by_cases hn : ∃ n, r.action = .init n
  · exact Or.inl ⟨hn, fun _ hv => (no_inval hX ht hv).elim⟩
  · have hn' : ∀ n, r.action ≠ .init n := fun n h => hn ⟨n, h⟩
    obtain ⟨E, pc, c, hE, hpub⟩ := published_init ht (noninit_source hpre hX ht hr hn')
    obtain ⟨r0, hr0, hid0, ha0, hf0⟩ := init_first hpre hX ht hE
    refine Or.inr ⟨E, c, ⟨pc, hE⟩, ?_, .inl hpub, fun _ hv => (no_inval hX ht hv).elim⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hr
    have hlt : 0 < j := by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · rw [hr0] at hj
        cases hj
        exact absurd ha0 (hn' c)
      · exact h
    exact ⟨0, j, r0, r, c, hr0, hid0, ha0, hf0, hj, rfl, hlt,
      (objects_noInval hX ht m).sameLifetime 0 j⟩

/-- **Every initialization record of an object is fault-free.** -/
theorem init_record_fault_free (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {m : Loc} {r : Record Ref} (hr : r ∈ X.objects m) {n : Nat}
    (ha : r.action = .init n) : r.fault = none := by
  cases record_source hX.tma.2.2.1 hr with
  | inval _ he _ => exact (no_inval hX ht ⟨_, he⟩).elim
  | init hid he ha' =>
    obtain ⟨r0, hr0, hid0, -, hf0⟩ := init_first hpre hX ht he
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hr
    have : j = 0 := object_record_index_unique hX.tma.2.2.1 hj hr0 (hid.trans hid0.symm)
    subst this
    rw [hr0] at hj
    cases hj
    exact hf0
  | arrive hid he ha' => simp [ha] at ha'
  | wait hid he ha' => simp [ha] at ha'
  | tensor hid he hm ha' => simp [ha] at ha'
  | bulk hid he => exact (no_copy hX ht ⟨_, he⟩).elim
  | increment hid he => exact (no_asyncArrive hX ht ⟨_, he⟩).elim
  | arriveOn hid he => exact (no_asyncArrive hX ht ⟨_, he⟩).elim
  | commit hid he ht' ha' => simp [ha] at ha'
  | clc hid he hm htg ha' => simp [ha] at ha'

end PTX.Kernels.Fp16Gemm8192.Proof.Safety

/-! # `TmaUnsafe`, from the thread facts and the rings' facts

Every mbarrier object is one of the ring barriers or an unused barrier of the prologue. The records
of the ring barriers that the rings own are fault-free (`InputFacts`, `TmemFacts`, `ClcFacts`); the
leader-only barriers of the other CTA are only initialized, and an initialization is fault-free
and published (`TmaInit`). No linear copy is issued. An object's bytes lie in the allocated shared
window and outside every byte an access covers (`SharedWindow`). Every mbarrier operand is an
initialization or a ring barrier, which is allocated (`usesMbar_allocated`) and whose
initialization is published to the use (`no_mbarUninit`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety

open PTX PTX.V5 AsyncCopy MBarrier

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A record of a classified ring barrier is fault-free, by its ring's facts. -/
theorem classified_fault_free (hin : InputFacts L X) (htm : TmemFacts L X) (hclc : ClcFacts L X)
    {g j : Nat} {m : Loc} (hc : Classified L X g j m) {r : Record Ref} (hr : r ∈ X.objects m) :
    r.fault = none := by
  obtain ⟨ρ, b, cta, hg, -, hσ, hb, hgrid, hcl, rfl, hlead⟩ := hc
  obtain ⟨ring, sl, f⟩ := b
  simp only [Bar.Valid] at hb
  cases ring <;> cases f <;> simp only [Ring.slots] at hb
  · -- input empty
    have e1 : Bar.loc L cta ⟨.input, sl, false⟩ =
        (InputRing.slot L (cta / 2) ⟨sl, hb⟩).empty ⟨cta % 2, Nat.mod_lt _ (by decide)⟩ := by
      simp only [InputRing.slot, Bar.loc, Loc.mk.injEq, true_and, and_true]
      omega
    exact hin.fault_free (i := (cta / 2, ⟨sl, hb⟩))
      (by rw [e1]; exact MbarRing.RingSlot.empty_mem _ _) r hr
  · -- input full
    have hev := hlead rfl
    have e1 : Bar.loc L cta ⟨.input, sl, true⟩ =
        (InputRing.slot L (cta / 2) ⟨sl, hb⟩).full 0 := by
      simp only [InputRing.slot, Bar.loc, Loc.mk.injEq, true_and, and_true]
      omega
    exact hin.fault_free (i := (cta / 2, ⟨sl, hb⟩))
      (by rw [e1]; exact MbarRing.RingSlot.full_mem _ _) r hr
  · -- accumulator empty
    have hev := hlead rfl
    have e1 : Bar.loc L cta ⟨.acc, sl, false⟩ =
        (TmemRing.slot L (cta / 2) ⟨sl, hb⟩).empty 0 := by
      simp only [TmemRing.slot, Bar.loc, Loc.mk.injEq, true_and, and_true]
      omega
    exact htm.fault_free (i := (cta / 2, ⟨sl, hb⟩))
      (by rw [e1]; exact MbarRing.RingSlot.empty_mem _ _) r hr
  · -- accumulator full
    have e1 : Bar.loc L cta ⟨.acc, sl, true⟩ =
        (TmemRing.slot L (cta / 2) ⟨sl, hb⟩).full ⟨cta % 2, Nat.mod_lt _ (by decide)⟩ := by
      simp only [TmemRing.slot, Bar.loc, Loc.mk.injEq, true_and, and_true]
      omega
    exact htm.fault_free (i := (cta / 2, ⟨sl, hb⟩))
      (by rw [e1]; exact MbarRing.RingSlot.full_mem _ _) r hr
  · -- response barrier, acknowledgement barrier
    have hev := hlead rfl
    have hsl : sl = 0 := by omega
    subst hsl
    have e1 : Bar.loc L cta ⟨.clc, 0, false⟩ = (ClcRing.slot L (cta / 2)).empty 0 := by
      simp only [ClcRing.slot, Bar.loc, Loc.mk.injEq, true_and, and_true]
      omega
    exact hclc.fault_free (i := cta / 2) (by rw [e1]; exact MbarRing.RingSlot.empty_mem _ _) r hr
  · -- response barrier
    have hsl : sl = 0 := by omega
    subst hsl
    have e1 : Bar.loc L cta ⟨.clc, 0, true⟩ =
        (ClcRing.slot L (cta / 2)).full ⟨cta % 2, Nat.mod_lt _ (by decide)⟩ := by
      simp only [ClcRing.slot, Bar.loc, Loc.mk.injEq, true_and, and_true]
      omega
    exact hclc.fault_free (i := cta / 2) (by rw [e1]; exact MbarRing.RingSlot.full_mem _ _) r hr

/-- **Every record of every mbarrier object is fault-free.** -/
theorem record_fault_free (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hin : InputFacts L X) (htm : TmemFacts L X) (hclc : ClcFacts L X)
    {m : Loc} {r : Record Ref} (hr : r ∈ X.objects m) : r.fault = none := by
  by_cases hn : ∃ n, r.action = .init n
  · obtain ⟨n, ha⟩ := hn
    exact init_record_fault_free hpre hX ht hr ha
  · exact classified_fault_free hin htm hclc
      (noninit_source hpre hX ht hr (fun n h => hn ⟨n, h⟩)) hr

/-- **Synchronization is guarded**: every position of the kernel spins, no write releases and no
mbarrier record faults. -/
theorem syncGuarded (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hin : InputFacts L X) (htm : TmemFacts L X) (hclc : ClcFacts L X) :
    SyncGuarded L kernel X :=
  V5.Cert.guarded_of_scans hX (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ _ _ _ _ _ hw => ht.wait_spins (Frame.lt_of_get hX hw) hw)
    (fun _ _ hr => record_fault_free hpre hX ht hin htm hclc hr)

/-- The shared bytes of a barrier of a launched CTA, below the shared window's first kilobyte, are
allocated. -/
theorem barrier_allocated (hpre : Pre P L mem0) {m : Loc} (hsp : m.space = .shared)
    (hgrid : m.cta < L.grid) (hlo : L.sharedBase ≤ m.addr) (hhi : m.addr + 8 ≤ L.sharedBase + 1024)
    {l : Loc} (hl : ({ loc := m, size := 8 } : Acc).Covers l) : mem0 l ≠ none := by
  obtain ⟨space, cta, address⟩ := m
  obtain ⟨space', cta', address'⟩ := l
  change space' = space ∧ cta' = cta ∧ address ≤ address' ∧ address' < address + 8 at hl
  obtain ⟨rfl, rfl, h1, h2⟩ := hl
  simp only at hsp hgrid hlo hhi
  subst hsp
  have hb : address' - L.sharedBase < sharedBytes := by unfold sharedBytes; omega
  have hmem := hpre.sharedAllocated cta' hgrid (address' - L.sharedBase) hb
  have heq : (⟨.shared, cta', L.sharedBase + (address' - L.sharedBase)⟩ : Loc) =
      ⟨.shared, cta', address'⟩ := by
    congr 1
    omega
  rw [heq] at hmem
  exact hmem

/-- A barrier of a classified object lies in the first kilobyte of its launched CTA's window. -/
theorem classified_allocated (hpre : Pre P L mem0) {g j : Nat} {m : Loc}
    (hc : Classified L X g j m) {l : Loc} (hl : ({ loc := m, size := 8 } : Acc).Covers l) :
    mem0 l ≠ none := by
  obtain ⟨ρ, b, cta, hg, -, hσ, hb, hgrid, hcl, rfl, hlead⟩ := hc
  have := Bar.off_range hb
  exact barrier_allocated hpre rfl hgrid (by simp only [Bar.loc]; omega)
    (by simp only [Bar.loc]; omega) hl

/-- **An mbarrier operand is an initialization or a classified object.** -/
theorem uses_classified (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {g j : Nat} {m : Loc} (hu : X.UsesMbar (g, j) m) :
    (∃ c, X.MbInit (g, j) m c) ∨ Classified L X g j m := by
  rcases hu with ⟨tx, count, rel, sc, pc, he⟩ | ⟨s, hc, -⟩ | ⟨noinc, ha⟩ |
      ⟨sp, rank, ⟨pc, he⟩, hm⟩ | ⟨pc, p, ok, acq, sc, he⟩ | hv | ⟨address, s, hi, rfl⟩ |
      ⟨s, tg, c, hi, hc, rfl⟩ | hi
  · exact .inr (arrive_classified hpre hX ht he)
  · exact (no_copy hX ht hc).elim
  · exact (no_asyncArrive hX ht ha).elim
  · exact .inr (commit_classified hpre hX ht he hm)
  · exact .inr (wait_classified hpre hX ht he)
  · exact (no_inval hX ht hv).elim
  · exact .inr (tensor_classified hpre hX ht hi)
  · exact .inr (clc_classified hpre hX ht hi hc)
  · exact .inl hi

/-- **Every mbarrier operand is allocated**: a ring barrier, or an initialized barrier, of a
launched CTA's shared window. -/
theorem usesMbar_allocated (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {e : EvId} {m : Loc} (hu : X.UsesMbar e m) {l : Loc}
    (hcov : ({ loc := m, size := 8 } : Acc).Covers l) : mem0 l ≠ none := by
  obtain ⟨g, j⟩ := e
  rcases uses_classified hpre hX ht hu with ⟨c, pci, hi⟩ | hc
  · obtain ⟨h1, h2, -, -, -, hsp, hlo, hhi⟩ := init_site_of hX ht hi
    have hg := Frame.lt_of_get hX hi
    have hgrid : m.cta < L.grid := by
      rw [h2]
      exact cta_lt_grid hpre hg
    exact barrier_allocated hpre hsp hgrid (by omega) (by omega) hcov
  · exact classified_allocated hpre hc hcov

/-- **Every mbarrier operation uses a published initialization**: the ring protocol publishes the
ring barrier's initialization to every classified use (`published_init`). -/
theorem no_mbarUninit (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : ¬ MbarUninit L X := by
  rintro ⟨⟨g, j⟩, m, hu, hni, hnp⟩
  rcases uses_classified hpre hX ht hu with ⟨c, hi⟩ | hc
  · exact hni c hi
  · obtain ⟨E, pc, c, hE, hpub⟩ := published_init ht hc
    exact hnp ⟨E, c, ⟨pc, hE⟩, .inl hpub⟩

/-- **No mbarrier object is unsafe.** -/
theorem no_tmaUnsafe (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hin : InputFacts L X) (htm : TmemFacts L X) (hclc : ClcFacts L X)
    (hwin : SharedWindow L X) : ¬ TmaUnsafe L mem0 X := by
  rintro (⟨m, r, hr, hf⟩ | ⟨m, r, hr, hp⟩ | ⟨e, a, w, i, m, c, l, hint, ⟨pci, hi⟩, hla, hlm, -⟩ |
    hov | hmask)
  · rw [record_fault_free hpre hX ht hin htm hclc hr] at hf
    exact absurd hf (by simp)
  · exact hp (record_published hpre hX ht hr)
  · obtain ⟨-, -, -, -, -, hsp, hlo, hhi⟩ := init_site_of hX ht hi
    have hlsp : l.space = .shared := by
      have : l.space = m.space := hlm.1
      rw [this]
      exact hsp
    have hreg := (hwin e a w l hint hla hlsp).2
    have h2 : m.addr ≤ l.addr ∧ l.addr < m.addr + 8 := ⟨hlm.2.2.1, hlm.2.2.2⟩
    simp only [Region.IsBase, Region.IsResponse, IsInputStage, IsStaging] at hreg
    omega
  · exact not_cpAsyncOverlap_of_none (fun i s hc => (no_copy hX ht hc).elim) hov
  · exact not_maskedRangeUnalloc_of_none (fun i s _ hc => (no_copy hX ht hc).elim) hmask

end PTX.Kernels.Fp16Gemm8192.Proof.Safety
