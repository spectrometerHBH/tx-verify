-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Lemmas.Hw.CtaBarrier.CtaBarrierIdentity
public import Kernels.Fp16Gemm8192.Proof.Support
public import Lemmas.Hw.CtaBarrier.CtaBarrierIdSourceCount
public import Lemmas.Protocol.NamedBarSources
import Lemmas.V5.Cert.StaticSafe
import Lemmas.V5.Cert.StaticTc

public section

section
/-! # The cluster launch control branches of `Unsafe`, from the interface

A vertical slice of `SafeGoal`: the CLC branches of `Unsafe` (`ClcUnsafe`), stated from the
thread facts and the CLC protocol's interface only.

* A request's response barrier lies in the launch's shared allocation of each target CTA
  (`clc_barrier_allocated`), and each target's barrier was initialized and published to the request
  (`barrier_published`). Both follow from `RingEvent.clc` (the request completes on the table's
  CLC barrier of the requester's CTA, targeting its cluster) and `ring_initialized`.
* The remaining branch needs the query facts. A failed `isCanceled` query in the requester's CTA
  must follow every request of that CTA. Every thread's query reports the response it read right
  after its latest successful poll (`ThreadFacts.clc_query`), and the leader stops requesting after
  reading a response that claims no CTA (`ThreadFacts.sched_issue`). The protocol layer proves
  `ReaderValues` (`ClcRing.readerValues`).

`failed_query_of_observed` below reduces the branch to `QueryInRole` (a query sits in a role state)
and `ReaderValues` (a read of a response right after a thread's successful poll returns the
response of the request that poll observed). `failed_query_safe` takes those query facts together
with the interface's `IssueBeforeObservers` and `RequestsBeforeFailure`; composing it with
`ClcRing.readerValues` needs a layer allowed to import both files. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety

open PTX PTX.V5 AsyncCopy

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A request comes from a scheduler state of its thread, on the CLC barrier of its CTA, and
targets CTAs of its cluster. -/
theorem request_source (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    {i : EvId} {s : Clc.Spec} {tg : List Nat} (hi : X.ClcIssue i s tg) :
    ∃ sd, Frame.stateAt (code L) X i.1 i.2 = some (some (.inr (.sched sd))) ∧
      s.mbar = Bar.loc L (i.1 / L.block) ⟨.clc, 0, true⟩ ∧
      ∀ c ∈ tg, c / 2 = i.1 / L.block / 2 ∧ c < L.grid := by
  obtain ⟨pc, he⟩ := hi
  have hg : i.1 < L.threads := Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he nofun
  obtain ⟨b, hb, hby, hmb, -, hcl⟩ := (ht.ring_event hg he hσ).clc _ _ rfl
  obtain ⟨rg, sl, f⟩ := b
  simp only [Bar.Valid] at hb
  cases rg <;> cases f <;> simp only [Ring.slots, Bar.clcBy] at hb hby
  obtain rfl : sl = 0 := by omega
  obtain ⟨⟨sd, rfl⟩, -⟩ := hby
  refine ⟨sd, hσ, hmb, fun c hc => ⟨hcl c hc, ?_⟩⟩
  exact ((hX.clc.2.2.2.1 i s tg ⟨pc, he⟩).2.2 c).mp hc |>.2.2.2.2.2.2.1

/-! ## The failure branch, reduced to the query facts it needs

The failed query `q` reports the response of a request `i'` that its own latest successful poll
observed (`ReaderValues`). `IssueBeforeObservers` puts `i'` before every later event of the
observer, so before `q`. `RequestsBeforeFailure` puts the request `i` of `q`'s CTA before `i'`
(or makes them equal), so `i` is before `q`, contradicting `¬ hb i q`. -/

/-- A request is issued by a leader CTA: the issuer's CTA is even. -/
theorem issuer_leader (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    {i : EvId} {s : Clc.Spec} {tg : List Nat} (hi : X.ClcIssue i s tg) :
    i.1 / L.block % 2 = 0 := by
  obtain ⟨pc, he⟩ := hi
  have hg : i.1 < L.threads := Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he nofun
  obtain ⟨b, hb, hby, -, -, -⟩ := (ht.ring_event hg he hσ).clc _ _ rfl
  obtain ⟨rg, sl, f⟩ := b
  simp only [Bar.Valid] at hb
  cases rg <;> cases f <;> simp only [Ring.slots, Bar.clcBy] at hb hby
  exact hby.2

/-- A request's target list contains its issuer's own CTA. -/
theorem issuer_mem (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {i : EvId} {s : Clc.Spec} {tg : List Nat} (hi : X.ClcIssue i s tg) :
    i.1 / L.block ∈ tg := by
  obtain ⟨pc, he⟩ := hi
  have hg : i.1 < L.threads := Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he nofun
  obtain ⟨b, -, -, hmb, hresp, -⟩ := (ht.ring_event hg he hσ).clc _ _ rfl
  have hblock : 0 < L.block := by rw [hpre.block]; decide
  refine ((hX.clc.2.2.2.1 i s tg ⟨pc, he⟩).2.2 (i.1 / L.block)).mpr ?_
  refine ⟨?_, hg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Launch.oneDimLaunch_clusterGridValid hpre.oneDimLaunch
  · simp [hresp]
  · simp [hmb, Bar.loc]
  · simp [hresp]
  · simp [hmb, Bar.loc]
  · exact (Nat.div_lt_iff_lt_mul hblock).2 (show i.1 < L.grid * L.block from hg)
  · cases s.multicast <;> simp

/-- The CLC query facts that the interface does not state yet. A query event sits in a role's
state: `ThreadFacts.clc_query` is given for role states only, and the prologue has no query site
(a code fact of the thread layer). -/
@[expose] def QueryInRole (L : Launch) (X : Execution) : Prop :=
  ∀ (g k pc : Nat) (q : ClcQuery) (rr : ClcResponse), g < L.threads →
    X.get (g, k) = some ⟨pc, .clcQuery q rr⟩ → ∃ r, Frame.stateAt (code L) X g k =
      some (some (.inr r))

/-- Queries fire from role states (`ThreadFacts.query_role`). -/
theorem queryInRole (ht : ThreadFacts L X) : QueryInRole L X :=
  fun _ _ _ _ _ hg he => ht.query_role hg he

/-- The failure branch of `ClcUnsafe`, given the two query facts `QueryInRole` and
`ReaderValues`. -/
theorem failed_query_of_observed (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hobs : IssueBeforeObservers L X) (hreq : RequestsBeforeFailure L X)
    (hrole : QueryInRole L X) (hquery : ReaderValues L X) :
    ¬ ∃ i s targets q pc r, X.ClcIssue i s targets ∧
      X.get q = some ⟨pc, .clcQuery .isCanceled r⟩ ∧ r.firstCta = none ∧
      SameCta L i.1 q.1 ∧ ¬ baseCausality L X i q := by
  rintro ⟨i, s, tg, ⟨g, k⟩, pc, r, hi, hq, hr, hsame, hnhb⟩
  have hk : k < (X.tr g).length := len_of_get hq
  have hgt : g < L.threads := Frame.lt_of_get hX hq
  obtain ⟨_r0, hσ⟩ := hrole g k pc .isCanceled r hgt hq
  obtain ⟨j, pc', p, acq, sc, pcr, src, bs, -, hk2, hw, hr1, hs, hres⟩ :=
    ht.clc_query hgt hq hσ rfl
  obtain ⟨i', -, -, rq, -, -, -, -, hobsv, hres', hread⟩ :=
    hquery (g / L.block / 2) g j pc' p acq sc rfl hw
  have hrq : rq = r := by
    rw [hread pcr src bs hr1 hs, PTX.V5.Domain.responseOf_clc] at hres
    exact Option.some.inj hres
  rw [hrq] at hres'
  obtain ⟨s'', tg'', hi'', hmemo, -⟩ :=
    (show ClcObserved L X i' (g / L.block) (g, j) from hobsv).2.2.choose_spec.clc
  have hCi : i.1 / L.block = g / L.block := hsame.2.2
  have hpar_i : i.1 / L.block % 2 = 0 := issuer_leader hX ht hi
  have hmem_i : i.1 / L.block ∈ tg := issuer_mem hpre hX ht hi
  obtain ⟨-, -, -, hcl2⟩ := request_source hX ht hi''
  have hcta : i'.1 / L.block = g / L.block := by
    have hpar_o : i'.1 / L.block % 2 = 0 := issuer_leader hX ht hi''
    have hpar_g : g / L.block % 2 = 0 := by rw [← hCi]; exact hpar_i
    have h2 := (hcl2 _ hmemo).1
    omega
  have hobsv2 : ClcObserved L X i' (i'.1 / L.block) (g, j) := by
    rw [hcta]
    exact hobsv
  have hlen : j + 1 < (X.tr g).length := len_of_get hr1
  have hbi' : baseCausality L X i' (g, j + 1) :=
    hobs i' s'' tg'' (g, j) hi'' hobsv2 (j + 1) (Nat.lt_succ_self j) hlen
  have hpo : po X (g, j + 1) (g, k) :=
    po_of_not_access rfl (by show j + 1 < k; omega) hk (by simp [hq, Event.acc])
  have hbk : baseCausality L X i' (g, k) :=
    Relation.TransGen.trans hbi' (Relation.TransGen.single (Or.inl hpo))
  have hcl : ∃ c ∈ tg, ∃ c' ∈ tg'', c / 2 = c' / 2 :=
    ⟨i.1 / L.block, hmem_i, g / L.block, hmemo, by rw [hCi]⟩
  rcases hreq i s tg i' s'' tg'' r hi hi'' hcl hres' hr with rfl | hii'
  · exact hnhb hbk
  · exact hnhb (Relation.TransGen.trans hii' hbk)

/-- The failure branch of `ClcUnsafe` is excluded, from the protocol's query facts. -/
theorem failed_query_safe (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hobs : IssueBeforeObservers L X) (hreq : RequestsBeforeFailure L X)
    (hquery : ReaderValues L X) :
    ¬ ∃ i s targets q pc r, X.ClcIssue i s targets ∧
      X.get q = some ⟨pc, .clcQuery .isCanceled r⟩ ∧ r.firstCta = none ∧
      SameCta L i.1 q.1 ∧ ¬ baseCausality L X i q :=
  failed_query_of_observed hpre hX ht hobs hreq (queryInRole ht) hquery

end PTX.Kernels.Fp16Gemm8192.Proof.Safety
end

section
/-! # Event kinds the kernel never issues

An event at a followed state fires the template of its site's instruction, which is of the site's
kind or the allocation's request or address store (`event_tmpl`). No such template fires an atomic
read-modify-write (`no_rmw`), a bulk prefetch (`no_bulkPrefetch`), a `tcgen05.shift`
(`no_shift`), a `cp.async.mbarrier.arrive` (`no_asyncArrive`), a thread fence
(`no_threadFence`) or a warp-level matrix instruction (`no_matrix`); no event is a linear copy
(`RingEvent.copy`, `no_copy`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety

open PTX PTX.V5

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- An event at a followed state fires a template of its state's kind, the allocation's request or
address store, or undefined behaviour. -/
theorem event_tmpl (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {g k : Nat}
    {e : Event} {d : ThreadD} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some d)) :
    ∃ pc m o, Fires pc m e o ∧ ((∃ f, m = .ub f) ∨ KindTmpl L g (nextKind d) m ∨
      (∃ grp dst n t, m = .tc (.resource grp (some dst) (.alloc n)) t) ∨
      ∃ dst t, m = .tcAllocStore dst t) := by
  obtain ⟨t, ins, o, -, -, hc, hf⟩ := Frame.fired_site ht.sound hX he hσ (.inl rfl)
  refine ⟨_, _, o, hf, ?_⟩
  rcases V5.Domain.eventTmpl_opTmpl (A := Prod) (L := L) (g := g) (t := t) ins.op with hub | hev
  · exact .inl hub
  by_cases ha : ∃ grp b o nc, ins.op = .tcAlloc grp b o nc
  · obtain ⟨grp, b, o, nc, hop⟩ := ha
    rw [hop] at hev ⊢
    rcases hev with ⟨grp', dst, n, t, h⟩ | ⟨dst, t, h⟩
    · exact .inr (.inr (.inl ⟨grp', dst, n, t, h⟩))
    · exact .inr (.inr (.inr ⟨dst, t, h⟩))
  · exact .inr (.inl (kindTmpl_of (site_kindOp d hc) hev
      fun grp b o nc hop => absurd ⟨grp, b, o, nc, hop⟩ ha))

/-- The kernel issues no atomic read-modify-write. -/
theorem no_rmw (hX : Consistent L kernel Prod mem0 X) (_ht : ThreadFacts L X) {e : EvId} {pc : Nat}
    {a : Acc} {o : List (Option Byte)} {n : Option (List Byte)} :
    X.get e ≠ some ⟨pc, .rmw a o n⟩ :=
  fun he => V5.Cert.noAtomicEvent_of_scan hX (by decide +kernel) he

/-- The kernel issues no `cp.async.bulk.prefetch`. -/
theorem no_bulkPrefetch (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {e : EvId}
    {a : Acc} : ¬ X.BulkPrefetch e a := by
  rintro ⟨pc, he⟩
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he (by simp)
  obtain ⟨pc', m, o', hf, h⟩ := event_tmpl hX ht he hσ
  cases m <;> simp only [Fires, Event.mk.injEq, reduceCtorEq, and_false, false_and,
    exists_false] at hf
  rcases h with ⟨f, h⟩ | h | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ <;> try cases h
  cases hn : nextKind d <;> rw [hn] at h <;> simp [KindTmpl] at h

/-- The kernel issues no `tcgen05.shift`. -/
theorem no_shift (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {e : EvId}
    {s : TcShift.Spec} : ¬ X.ShiftIssue e s := by
  rintro ⟨pc, he⟩
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he (by simp)
  obtain ⟨pc', m, o', hf, h⟩ := event_tmpl hX ht he hσ
  cases m <;> simp only [Fires, Event.mk.injEq, reduceCtorEq, and_false, false_and,
    exists_false, Kind.tc.injEq] at hf
  obtain ⟨⟨-, hk⟩, -⟩ := hf
  cases hk
  rcases h with ⟨f, h⟩ | h | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ <;> try cases h
  cases hn : nextKind d <;> rw [hn] at h <;> simp [KindTmpl] at h

/-- The kernel issues no `cp.async.mbarrier.arrive`. -/
theorem no_asyncArrive (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {e : EvId}
    {m : Loc} {noinc : Bool} : ¬ X.AsyncArrive e m noinc := by
  rintro ⟨pc, he⟩
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he (by simp)
  obtain ⟨pc', m', o', hf, h⟩ := event_tmpl hX ht he hσ
  cases m' <;> simp only [Fires, Event.mk.injEq, reduceCtorEq, and_false, false_and,
    exists_false] at hf
  rcases h with ⟨f, h⟩ | h | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ <;> try cases h
  cases hn : nextKind d <;> rw [hn] at h <;> simp [KindTmpl] at h

/-- The kernel issues no thread fence (`fence.sc`, `fence.acq_rel`). -/
theorem no_threadFence (hX : Consistent L kernel Prod mem0 X) (_ht : ThreadFacts L X) {e : EvId}
    {sem : FenceSem} {sc : MbarScope} : ¬ X.ThreadFence e sem sc :=
  V5.Cert.noThreadFence_of_scan hX (by decide +kernel)

/-- The kernel issues no warp-level matrix instruction (`ldmatrix`, `stmatrix`, `movmatrix`,
`mma.sync`). -/
theorem no_matrix (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {e : EvId}
    {ev : Event} (he : X.get e = some ev) : isMatrix ev = false := by
  obtain ⟨pc, k⟩ := ev
  cases k <;> try rfl
  rename_i op own recv
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he (by simp)
  obtain ⟨pc', m', o', hf, h⟩ := event_tmpl hX ht he hσ
  cases m' <;> simp only [Fires, Event.mk.injEq, reduceCtorEq, and_false, false_and,
    exists_false] at hf
  rcases h with ⟨f, h⟩ | h | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ <;> try cases h
  cases hn : nextKind d <;> rw [hn] at h <;> simp [KindTmpl] at h

/-- The kernel issues no linear copy (`RingEvent.copy`). -/
theorem no_copy (hX : Consistent L kernel Prod mem0 X) (_ht : ThreadFacts L X) {i : EvId}
    {s : AsyncCopy.Spec} : ¬ X.Copy i s :=
  V5.Cert.noCopy_of_scan hX (by decide +kernel)

end PTX.Kernels.Fp16Gemm8192.Proof.Safety
end

section
/-! # The `barrier.cluster` clauses of `AlignedMismatch`, from the thread facts

The cluster barrier operations of a thread are its state's (`ThreadFacts.cl_ops`): the `n`-th
one is `clEvent n`, whichever thread it is. Two lanes' operations at equal ordinals are therefore
the same event, with the same source line and qualifiers. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety

open PTX PTX.V5

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A cluster barrier event is not undefined behaviour. -/
theorem cluster_not_ub {e : Event} (h : isCluster e = true) : ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  rintro pc f rfl
  simp [isCluster] at h

/-- A state at a cluster barrier operation has made fewer than four of them. -/
theorem clOps_lt_of_atCluster {d : ThreadD} (h : d.AtCluster) : d.clOps < 4 := by
  rcases d with p | r
  · rcases h with h | h <;> simp [ThreadD.clOps, h]
  · rcases r with l | m | s | c <;> rcases h with h | h <;> simp [ThreadD.clOps, h]

/-- Lanes at equal ordinals of the cluster barrier operations perform the same operation. -/
theorem no_cluster_mismatch (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) :
    ¬ AlignedClass.cluster.Divergent L kernel X ∧ ¬ AlignedClass.cluster.Exited L kernel X := by
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  swap
  · obtain ⟨⟨g, i⟩, ⟨h, j⟩, k, pc, op, -, he, -, hk, ⟨⟨pcx, hx⟩, hle⟩⟩ :=
      (AlignedClass.exited_cluster_iff L).mp hd
    -- no thread exits short of a cluster barrier operation: each exits after all four
    have hg := Frame.lt_of_get hX he
    have hce : isCluster ⟨pc, .cluster op⟩ = true := rfl
    obtain ⟨d, hd⟩ := Frame.event_state ht.sound hX ht.tracked he (cluster_not_ub hce)
    obtain ⟨hn, hev⟩ := ht.cl_ops hg hd
    obtain ⟨-, hat⟩ := (hev _ he).1 hce
    have hlt : d.clOps < 4 := clOps_lt_of_atCluster hat
    have hk' : k = d.clOps := by rw [← hn]; exact hk.symm
    have hh := Frame.lt_of_get hX hx
    obtain ⟨d', hd'⟩ := Frame.event_state ht.sound hX ht.tracked hx nofun
    obtain ⟨hn', hev'⟩ := ht.cl_ops hh hd'
    have h4 := (hev' _ hx).2 rfl
    have : clOps ((X.tr h).take j) ≤ (X.tr h).countP isCluster :=
      (List.take_sublist _ _).countP_le
    dsimp only at hle
    omega
  obtain ⟨g, h, i, j, pc, pc', op, op', -, he, hf, hcount, -, hne⟩ :=
    (AlignedClass.divergent_cluster_iff L).mp hd
  have hg := Frame.lt_of_get hX he
  have hh := Frame.lt_of_get hX hf
  have hce : isCluster ⟨pc, .cluster op⟩ = true := rfl
  have hcf : isCluster ⟨pc', .cluster op'⟩ = true := rfl
  obtain ⟨d, hd⟩ := Frame.event_state ht.sound hX ht.tracked he (cluster_not_ub hce)
  obtain ⟨d', hd'⟩ := Frame.event_state ht.sound hX ht.tracked hf (cluster_not_ub hcf)
  obtain ⟨hn, hev⟩ := ht.cl_ops hg hd
  obtain ⟨hn', hev'⟩ := ht.cl_ops hh hd'
  obtain ⟨hceq, -⟩ := (hev _ he).1 hce
  obtain ⟨hceq', -⟩ := (hev' _ hf).1 hcf
  have hops : d.clOps = d'.clOps := by rw [← hn, ← hn']; exact hcount
  rw [hops] at hceq
  have hev2 : (⟨pc, .cluster op⟩ : Event) = ⟨pc', .cluster op'⟩ := hceq.trans hceq'.symm
  cases hev2
  exact hne.elim (fun h => h rfl) (fun h => h rfl)

end PTX.Kernels.Fp16Gemm8192.Proof.Safety
end

section
/-! # `BarMismatch` and the barrier clauses of `AlignedMismatch`, from the thread facts

Only consumers arrive on named barriers, at three kinds of site: the group's CLC barrier
(`clcBar`) and the group's output barrier before and after a slice's stores (`barA`, `barB`).
Along a consumer's run its arrivals on the CLC barrier and on the output barrier count its tiles
(`ThreadFacts.cons_bar_phase`), so the ordinal of an arrival among all of a thread's barrier
arrivals, modulo seventeen, tells the site (`ordinal_of_site`). Two lanes of a warp at the same
ordinal are at the same site, hence at the same source line, barrier and count
(`warp_agrees`). Arrivals of different warps are not compared by site (EXT-BAR-PARTICIPANTS). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety

open PTX PTX.V5

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A named barrier arrival is a consumer's, at one of its barrier sites. -/
theorem bar_info (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {g i pc id : Nat}
    {cnt : Option Nat} (he : X.IsBarrier (g, i) id cnt pc) :
    g < L.threads ∧ ∃ c : Consumer.D, Frame.stateAt (code L) X g i = some (some (.inr (.cons c))) ∧
      pc = c.site.pc ∧ cnt = some 128 ∧ Consumer.tidOf L g / 32 < 8 ∧
      ((c.site = .clcBar ∧ id = Consumer.tidOf L g / 32 / 4 + 1) ∨
        (∃ s, (c.site = .barA s ∨ c.site = .barB s) ∧ id = Consumer.outId L g)) := by
  have he' : X.get (g, i) = some ⟨pc, .bar id cnt⟩ := he
  have hg := Frame.lt_of_get hX he'
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he' nofun
  obtain ⟨c, rfl⟩ := ht.bar_role hg he' hσ rfl
  have hrw := ht.role_warp hg (len_of_get he').le hσ
  simp only [roleWarp] at hrw
  have hpc : pc = c.site.pc := Frame.event_pc ht.sound hX he' hσ (.inl rfl)
  refine ⟨hg, c, hσ, hpc, ?_, by simp only [Consumer.tidOf]; omega, ?_⟩
  · rcases (ht.cons_out hg he' hσ).2.2.2.2.1 id cnt rfl with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> exact h
  · rcases (ht.cons_out hg he' hσ).2.2.2.2.1 id cnt rfl with ⟨hs, hid, -⟩ | ⟨hs, hid, -⟩
    · exact .inl ⟨hs, hid⟩
    · exact .inr ⟨hs.choose, hs.choose_spec, hid⟩


/-- The barrier arrivals of a thread before its `i`-th event are those on its group's CLC barrier
and on its output barrier. -/
theorem bar_ordinal (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {g i : Nat}
    (hi : i ≤ (X.tr g).length) :
    ((X.tr g).take i).countP Execution.isBar =
      ((X.tr g).take i).countP (Execution.isBarId (Consumer.tidOf L g / 32 / 4 + 1)) +
        Consumer.outBars L g ((X.tr g).take i) := by
  rw [Consumer.outBars_eq]
  apply NamedBar.countP_bar_split (by simp only [Consumer.outId]; omega)
  intro e he hbar
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
  have hjk : j < i := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take] at this
    omega
  have hget : X.get (g, j) = some e := by
    rw [List.getElem?_take_of_lt hjk] at hj
    exact hj
  obtain ⟨pc, kind⟩ := e
  cases kind <;> simp only [Execution.isBar, Bool.false_eq_true] at hbar
  case bar id cnt mode =>
    cases mode
    case arrive => exact (hX.noBarArrive Fact.out _ _ _ _ hget).elim
    obtain ⟨-, c, -, -, -, -, hs⟩ := bar_info hX ht (show X.IsBarrier (g, j) id cnt pc from hget)
    rcases hs with ⟨-, hid⟩ | ⟨s, -, hid⟩
    · exact .inl (by simp [Execution.isBarId, hid])
    · exact .inr (by simp [Execution.isBarId, hid])


/-- **The site of a barrier arrival from its ordinal.** With `q` the thread's tiles, the arrival is
at the CLC barrier site when `17 q` barrier arrivals precede it, and at a slice's first or second
output barrier site when `17 q + 2 k - 16` or `17 q + 2 k - 15` do. -/
theorem ordinal_of_site (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    {g i pc id : Nat}
    {cnt : Option Nat} (he : X.IsBarrier (g, i) id cnt pc) :
    ∃ (q : Nat) (c : Consumer.D), Frame.stateAt (code L) X g i = some (some (.inr (.cons c))) ∧
      pc = c.site.pc ∧ cnt = some 128 ∧ Consumer.tidOf L g / 32 < 8 ∧
      ((c.site = .clcBar ∧ id = Consumer.tidOf L g / 32 / 4 + 1 ∧
          ((X.tr g).take i).countP Execution.isBar = 17 * q) ∨
        (∃ s : Fin 8, c.site = .barA s ∧ id = Consumer.outId L g ∧
          ((X.tr g).take i).countP Execution.isBar + 16 = 17 * q + 2 * s.val) ∨
        (∃ s : Fin 8, c.site = .barB s ∧ id = Consumer.outId L g ∧
          ((X.tr g).take i).countP Execution.isBar + 16 = 17 * q + 2 * s.val + 1)) := by
  obtain ⟨hg, c, hσ, hpc, hcnt, hw8, hs⟩ := bar_info hX ht he
  obtain ⟨q, h1, h2⟩ := ht.cons_bar_phase hg hσ
  have hn := bar_ordinal hX ht (g := g) (i := i) (len_of_get (show X.get (g, i) = _ from he)).le
  refine ⟨q, c, hσ, hpc, hcnt, hw8, ?_⟩
  rcases hs with ⟨hs, hid⟩ | ⟨s, hs | hs, hid⟩
  · simp only [Consumer.D.clcHold, Consumer.tileOpen, Consumer.D.inEpi, Consumer.D.outPhase,
      hs] at h1 h2
    exact .inl ⟨hs, hid, by omega⟩
  · simp only [Consumer.D.clcHold, Consumer.tileOpen, Consumer.D.inEpi, Consumer.D.outPhase,
      hs] at h1 h2
    exact .inr (.inl ⟨s, hs, hid, by omega⟩)
  · simp only [Consumer.D.clcHold, Consumer.tileOpen, Consumer.D.inEpi, Consumer.D.outPhase,
      hs] at h1 h2
    exact .inr (.inr ⟨s, hs, hid, by omega⟩)


/-- **Two lanes of a warp at equal barrier ordinals agree** on the barrier, the count and the source
line. -/
theorem warp_agrees (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    {g h i j id id' pc pc' : Nat} {cnt cnt' : Option Nat} (hw : SameWarp L g h)
    (he : X.IsBarrier (g, i) id cnt pc) (hf : X.IsBarrier (h, j) id' cnt' pc')
    (hn : ((X.tr g).take i).countP Execution.isBar = ((X.tr h).take j).countP Execution.isBar) :
    id = id' ∧ cnt = cnt' ∧ pc = pc' := by
  obtain ⟨q, c, hσ, hpc, hcnt, hw8, hord⟩ := ordinal_of_site hX ht he
  obtain ⟨q', c', hσ', hpc', hcnt', hw8', hord'⟩ := ordinal_of_site hX ht hf
  have hwarp : g % L.block / 32 = h % L.block / 32 := hw.2
  refine ⟨?_, hcnt.trans hcnt'.symm, ?_⟩ <;>
  simp only [Consumer.tidOf, Consumer.outId] at hord hord' hw8 hw8' ⊢ <;>
  rcases hord with ⟨hs, hid, h1⟩ | ⟨s, hs, hid, h1⟩ | ⟨s, hs, hid, h1⟩ <;>
  rcases hord' with ⟨hs', hid', h1'⟩ | ⟨s', hs', hid', h1'⟩ | ⟨s', hs', hid', h1'⟩ <;>
  first
  | (exfalso; have := s.isLt; have := s'.isLt; omega)
  | (exfalso; have := s'.isLt; omega)
  | (exfalso; have := s.isLt; omega)
  | omega
  | (obtain rfl : s = s' := Fin.ext (by have := s.isLt; have := s'.isLt; omega)
     rw [hpc, hpc', hs, hs'])
  | (rw [hpc, hpc', hs, hs'])

/-- **No named barrier mismatch.** -/
theorem no_barMismatch (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : ¬ BarMismatch L X := by
  rintro (⟨g, h, i, j, id, id', count, count', pc, pc', hw, he, hf, hn, hbad⟩ | h)
  · obtain ⟨hid, hcount, -⟩ := warp_agrees hX ht hw he hf hn
    exact hbad.elim (fun h => h hid) (fun h => h hcount)
  · exact hX.not_barArriveMismatch Fact.out h

/-- **Two lanes of a warp at one barrier ordinal are at one source instruction.** -/
theorem no_barDivergent (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) :
    ¬ AlignedClass.bar.Divergent L kernel X := by
  rw [AlignedClass.divergent_bar_iff]
  rintro ⟨g, h, i, j, id, id', count, count', mode, mode', pc, pc', hw, he, hf, hn, -, hne⟩
  cases mode
  case arrive => exact hX.noBarArrive Fact.out _ _ _ _ he
  cases mode'
  case arrive => exact hX.noBarArrive Fact.out _ _ _ _ hf
  exact hne (warp_agrees hX ht hw (show X.IsBarrier (g, i) id count pc from he)
    (show X.IsBarrier (h, j) id' count' pc' from hf) hn).2.2

/-- **No thread exits before an aligned barrier of its CTA**: the kernel's barriers name a thread
count, so none is an aligned CTA-wide barrier. -/
theorem no_barExited (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) :
    ¬ AlignedClass.bar.Exited L kernel X := by
  rw [AlignedClass.exited_bar_iff]
  rintro ⟨e, f, k, -, ⟨ev, he, hev⟩, -, -⟩
  obtain ⟨pc, id, mode, rfl, -⟩ := Kernel.isAlignedCtaBar_iff hev
  cases mode
  case arrive => exact (hX.noBarArrive Fact.out _ _ _ _ he).elim
  obtain ⟨-, c, -, -, h, -⟩ := bar_info hX ht (show X.IsBarrier e id none pc from he)
  cases h

end PTX.Kernels.Fp16Gemm8192.Proof.Safety
end
